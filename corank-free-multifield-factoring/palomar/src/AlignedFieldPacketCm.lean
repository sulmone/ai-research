module

public import MultiFieldAlignmentCm
public import MultiFieldFoldCm
import all LedgerSelectedRowsCm

public section

/-! A fixed field view of the aligned rows is selected by the physical
binary answer. Decode its selected coefficients and prepend one complete
field packet to the reconstruction itinerary. -/
namespace AlignedFieldPacketCm

open BitTape BitTape.Order
open BitTape.Order.Stream (words)
open MultiFieldAlignmentCm (coefficientRows)

inductive Extra where
  | coefficients | prefix | itinerary
  deriving DecidableEq

@[expose] instance : Fintype Extra := ⟨{.coefficients, .prefix, .itinerary}, by intro i; cases i <;> simp⟩

abbrev Tape := Option Pick.Stack ⊕ Extra

@[expose] def bank (selection : Store (Option Pick.Stack) Cell) (coeff header itinerary : List Cell) : Store Tape Cell
  | .inl i => selection i
  | .inr .coefficients => coeff
  | .inr .prefix => header
  | .inr .itinerary => itinerary

private def selectLink : Link (Option Pick.Stack) Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

private def decodeLink : Link MaterializedLedgerDecode.Tape Tape where
  toSlot | .source => some (.inl none) | .output => some (.inr .coefficients) | _ => none
  fromSlot | .inl none => some .source | .inr .coefficients => some .output | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_|j)|j) i h
    · cases h; rfl
    · cases h
    · cases j <;> cases h; rfl

private def turnLink (header : Bool) : Link Add.Port Tape where
  toSlot
    | .x => some (.inr (if header then .prefix else .coefficients))
    | .y => some (.inr .itinerary)
    | .out => none
  fromSlot
    | .inr .itinerary => some .y
    | .inr .prefix => if header then some .x else none
    | .inr .coefficients => if header then none else some .x
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> cases header <;> rfl
  backward := by
    rintro (j|j) i h
    · cases h
    · cases j <;> cases header <;> cases h <;> rfl

private def turn (header : Bool) := (turnLink header).subcall (Stream.Shift.action (.turn false))

def block : Block Tape := (((selectLink.subcall LedgerSelectedRowsCm.block).seq
  (decodeLink.call MaterializedLedgerDecode.rule .start .done MaterializedLedgerDecode.stopped)).seq
  (turn false)).seq (turn true)

@[expose] def consumed (s : Store (Option Pick.Stack) Cell) : Store (Option Pick.Stack) Cell
  | none => []
  | some i => s (some i)

/-- The itinerary grows by exactly one packet. Its coefficient group is
assembled from the rows chosen on the solver's validated reply tape. -/
theorem exec {N : ℕ} (w field : ℕ) (rows : List MultiFieldAlignmentCm.Row) (reply : Pick.Answer)
    (p : MultiFieldFoldCm.Packet N) (tail : List Cell)
    (serialized : ((Pick.chosen rows (reply.getD [])).map (fun row => row.coefficients field)).flatMap id = words p.factors) :
    let view := coefficientRows rows field
    let records := (LedgerSelectedRowsCm.chosen view reply).map fun cs => (0, cs)
    let ready := LedgerSelectedRowsCm.output view reply
    block.Exec
      (bank (LedgerSelectedRowsCm.input w view reply) [] p.prefix.reverse (.mark::tail))
      (bank (consumed ready) [] [] (p.entry ++ tail))
      (LedgerSelectedRowsCm.selectionPrice w view reply + 1 + MaterializedLedgerDecode.steps 0 records +
        1 + ((words p.factors).length + 1) + 1 + (p.prefix.length + 1)) := by
  intro view records ready
  have exactWords : records.flatMap Prod.snd = words p.factors := by
    change ((LedgerSelectedRowsCm.chosen view reply).map fun cs => (0, cs)).flatMap Prod.snd = _
    rw [List.flatMap_map, show (fun cs : List Cell => ((0 : ℕ), cs).2) = id from rfl]
    rw [MultiFieldAlignmentCm.chosen_coefficients]
    exact serialized
  have selection := selectLink.subrun (LedgerSelectedRowsCm.exec w view reply)
    (m := bank (LedgerSelectedRowsCm.input w view reply) [] p.prefix.reverse (.mark::tail))
    (s := bank ready [] p.prefix.reverse (.mark::tail))
    (by intro i; rfl) (by intro i; rfl) (by
      rintro (i|i) h
      · cases h
      · cases i <;> rfl)
  have decoded := decodeLink.invoke MaterializedLedgerDecode.stopped (MaterializedLedgerDecode.run 0 records)
    (m := bank ready [] p.prefix.reverse (.mark::tail))
    (s := bank (consumed ready) (words p.factors) p.prefix.reverse (.mark::tail))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> first | rfl | exact exactWords)
    (by
      rintro ((_|i)|i) h
      · cases h
      · rfl
      · cases i <;> first | rfl | cases h)
  have group := (turnLink false).subrun (Stream.Shift.turn_exec (words p.factors) (.mark::tail) [])
    (m := bank (consumed ready) (words p.factors) p.prefix.reverse (.mark::tail))
    (s := bank (consumed ready) [] p.prefix.reverse (CoefficientPrefixCm.encode p.factors ++ tail))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> first | rfl | simp [CoefficientPrefixCm.encode, bank, Link.get, turnLink, Add.bank])
    (by rintro (i|i) h <;> first | rfl | cases i <;> first | rfl | cases h)
  have entry := Stream.Shift.turn_exec p.prefix.reverse (CoefficientPrefixCm.encode p.factors ++ tail) []
  rw [List.reverse_reverse, List.length_reverse] at entry
  have packed := (turnLink true).subrun entry
    (m := bank (consumed ready) [] p.prefix.reverse (CoefficientPrefixCm.encode p.factors ++ tail))
    (s := bank (consumed ready) [] [] (p.entry ++ tail))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> first | rfl | simp [MultiFieldFoldCm.Packet.entry, bank, Link.get, turnLink, Add.bank])
    (by rintro (i|i) h <;> first | rfl | cases i <;> first | rfl | cases h)
  exact ((selection.seq decoded).seq group).seq packed

end AlignedFieldPacketCm

#print axioms AlignedFieldPacketCm.exec
