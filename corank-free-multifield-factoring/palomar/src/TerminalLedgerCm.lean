module

public import TerminalAuxiliaryCm
public import MaterializedLedgerDecode

public section

/-! Frame a returned Brown auxiliary word on the resident ledger tape. -/
noncomputable section
namespace TerminalLedgerCm

open BitTape
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open BitTape.Private.Source (outTree)

set_option autoImplicit false

private inductive Tape where
  | reply | address | reverse | ledger
  deriving DecidableEq

private instance : Fintype Tape :=
  ⟨{.reply, .address, .reverse, .ledger}, by intro i; cases i <;> simp⟩

private inductive PC where
  | first | tag | tagLeft | tagRight | restoreTwo | restoreOne
  | header | payload | secondBit (b : Bool) | thirdBit (b : Bool) | flush | done
  deriving Fintype, DecidableEq

private def bank {A : Type} (reply address reverse ledger : A) : Tape → A
  | .reply => reply
  | .address => address
  | .reverse => reverse
  | .ledger => ledger

private def rule : Rule Tape Cell PC
  | .first, v =>
    if v .reply = some (.bit false) then (.tag, bank .pop .stay .stay .stay)
    else (.done, fun _ => .stay)
  | .tag, v =>
    if v .reply = some (.bit false) then (.tagLeft, bank .pop .stay .stay .stay)
    else (.restoreOne, fun _ => .stay)
  | .tagLeft, v =>
    if v .reply = some (.bit true) then (.tagRight, bank .pop .stay .stay .stay)
    else (.restoreTwo, fun _ => .stay)
  | .tagRight, v =>
    if v .reply = some (.bit true) then (.header, bank .pop .stay .stay .stay)
    else (.restoreTwo, bank (.push (.bit true)) .stay .stay .stay)
  | .restoreTwo, _ => (.restoreOne, bank (.push (.bit false)) .stay .stay .stay)
  | .restoreOne, _ => (.done, bank (.push (.bit false)) .stay .stay .stay)
  | .header, v =>
    match v .address with
    | some c => (.header, bank .stay .pop (.push c) .stay)
    | none => (.payload, fun _ => .stay)
  | .payload, v =>
    match v .reply with
    | some (.bit b) => (.secondBit b, bank .pop .stay (.push (.bit false)) .stay)
    | none => (.flush, bank .stay .stay (.push .last) .stay)
    | _ => (.done, fun _ => .stay)
  | .secondBit b, _ => (.thirdBit b, bank .stay .stay (.push (.bit false)) .stay)
  | .thirdBit b, _ => (.payload, bank .stay .stay (.push (.bit b)) .stay)
  | .flush, v =>
    match v .reverse with
    | some c => (.flush, bank .stay .stay .pop (.push c))
    | none => (.done, fun _ => .stay)
  | .done, _ => (.done, fun _ => .stay)

private theorem stopped : Stopped rule .done := fun _ => rfl

private theorem copyHeader (reply address rev ledger : List Cell) :
    Runs rule .header (bank reply address rev ledger) .payload
      (bank reply [] (address.reverse ++ rev) ledger) (address.length + 1) := by
  induction address generalizing rev with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c rest ih =>
    have tick : Runs rule .header (bank reply (c :: rest) rev ledger) .header
        (bank reply rest (c :: rev) ledger) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_assoc] using
      tick.trans (ih (c :: rev))

private theorem encode (bs : List Bool) (rev ledger : List Cell) :
    Runs rule .payload (bank (BitTape.bits bs) [] rev ledger) .flush
      (bank [] [] (.last :: (BitTape.bits
        (MaterializedLedgerDecode.encodePayload (BitTape.bits bs))).reverse ++ rev) ledger)
      (3 * bs.length + 1) := by
  induction bs generalizing rev with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons b bs ih =>
    let reply := BitTape.bits bs
    have first : Runs rule .payload (bank (.bit b :: reply) [] rev ledger) (.secondBit b)
        (bank reply [] (.bit false :: rev) ledger) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have second : Runs rule (.secondBit b) (bank reply [] (.bit false :: rev) ledger) (.thirdBit b)
        (bank reply [] (.bit false :: .bit false :: rev) ledger) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have third : Runs rule (.thirdBit b) (bank reply [] (.bit false :: .bit false :: rev) ledger) .payload
        (bank reply [] (.bit b :: .bit false :: .bit false :: rev) ledger) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have next := ((first.trans second).trans third).trans
      (ih (.bit b :: .bit false :: .bit false :: rev))
    have cell : MaterializedLedgerDecode.encodeCell (.bit b) = [false, false, b] := by
      cases b <;> rfl
    simpa [reply, BitTape.bits, MaterializedLedgerDecode.encodePayload, cell,
      List.reverse_append, List.append_assoc, Nat.mul_succ, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using next

private theorem flush (rev ledger : List Cell) :
    Runs rule .flush (bank [] [] rev ledger) .done
      (bank [] [] [] (rev.reverse ++ ledger)) (rev.length + 1) := by
  induction rev generalizing ledger with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c rest ih =>
    have tick : Runs rule .flush (bank [] [] (c :: rest) ledger) .flush
        (bank [] [] rest (c :: ledger)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_assoc] using
      tick.trans (ih (c :: ledger))

@[expose] def address (w p : ℕ) : List Cell := BitTape.bits (low p w) ++ [.mark, .sep]

@[expose] def resultTapes {N : ℕ} (w p : ℕ) (o : Outcome N Word) (history : List Cell) :
    List Cell × List Cell × List Cell :=
  match o with
  | .row word =>
      ([], [], MaterializedLedgerDecode.frame w
        [(p, TreeIO.tape (BitTape.Private.Log.wordTree word))] ++ history)
  | _ => (TreeIO.tape (outTree o), address w p, history)

@[expose] def frameCost (w outputWidth : ℕ) : ℕ := 2 * (w + 2) + 6 * outputWidth + 8

private theorem addressLen (w p : ℕ) : (address w p).length = w + 2 := by
  simp [address, BitTape.bits, low]

private theorem encodeLen (bs : List Bool) :
    (BitTape.bits (MaterializedLedgerDecode.encodePayload (BitTape.bits bs))).length =
      3 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have size : (MaterializedLedgerDecode.encodeCell (.bit b)).length = 3 := by
      cases b <;> rfl
    simp only [BitTape.bits, List.map_cons, MaterializedLedgerDecode.encodePayload,
      List.flatMap_cons, List.length_map, List.length_append, List.length_cons,
      size, Nat.mul_succ] at ih ⊢
    omega

private theorem frameEq (w p : ℕ) (cells : List Cell) :
    MaterializedLedgerDecode.frame w [(p, cells)] =
      address w p ++ BitTape.bits (MaterializedLedgerDecode.encodePayload cells) ++ [.last] := by
  simp [MaterializedLedgerDecode.frame, input, BitTape.block, stage, pack, low, high, digits,
    address, BitTape.bits, List.append_assoc]

/-- A previously framed ledger remains a well-formed input to the existing decoder. -/
theorem row_ledger_frame {N : ℕ} (w p : ℕ) (word : Word)
    (prior : List (ℕ × List Cell)) :
    (resultTapes w p (.row word : Outcome N Word) (MaterializedLedgerDecode.frame w prior)).2.2 =
      MaterializedLedgerDecode.frame w ((p, TreeIO.tape (BitTape.Private.Log.wordTree word)) :: prior) := by
  simp [resultTapes, MaterializedLedgerDecode.frame, input, BitTape.block]

private theorem format {N : ℕ} (w p : ℕ) (o : Outcome N Word) (history : List Cell) :
    Runs rule .first (bank (TreeIO.tape (outTree o)) (address w p) [] history) .done
      (bank (resultTapes w p o history).1 (resultTapes w p o history).2.1 []
        (resultTapes w p o history).2.2)
      (frameCost w (TreeIO.width (outTree o))) := by
  cases o with
  | failed =>
    let hd := address w p
    have a : Runs rule .first (bank [.bit false, .bit true, .bit true] hd [] history) .tag
        (bank [.bit true, .bit true] hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have b : Runs rule .tag (bank [.bit true, .bit true] hd [] history) .restoreOne
        (bank [.bit true, .bit true] hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have c : Runs rule .restoreOne (bank [.bit true, .bit true] hd [] history) .done
        (bank [.bit false, .bit true, .bit true] hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact ((a.trans b).trans c).mono (by unfold frameCost; omega)
  | factor d proper =>
    let hd := address w p
    let rest := (.bit false :: .bit true :: .bit true :: TreeIO.tape (BitXCode.num d))
    let y := .bit false :: .bit false :: .bit true :: rest
    have a : Runs rule .first (bank y hd [] history) .tag
        (bank (.bit false :: .bit true :: rest) hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have b : Runs rule .tag (bank (.bit false :: .bit true :: rest) hd [] history) .tagLeft
        (bank (.bit true :: rest) hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have c : Runs rule .tagLeft (bank (.bit true :: rest) hd [] history) .tagRight
        (bank rest hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have e : Runs rule .tagRight (bank rest hd [] history) .restoreTwo
        (bank (.bit true :: rest) hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have g : Runs rule .restoreTwo (bank (.bit true :: rest) hd [] history) .restoreOne
        (bank (.bit false :: .bit true :: rest) hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have h : Runs rule .restoreOne (bank (.bit false :: .bit true :: rest) hd [] history) .done
        (bank y hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    exact (((((a.trans b).trans c).trans e).trans g).trans h).mono (by unfold frameCost; omega)
  | row word =>
    let tree := BitTape.Private.Log.wordTree word
    let hd := address w p
    let rest := TreeIO.tape tree
    let y : List Cell := .bit false :: .bit false :: .bit true :: .bit true :: rest
    have a : Runs rule .first (bank y hd [] history) .tag
        (bank (.bit false :: .bit true :: .bit true :: rest) hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have b : Runs rule .tag (bank (.bit false :: .bit true :: .bit true :: rest) hd [] history) .tagLeft
        (bank (.bit true :: .bit true :: rest) hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have c : Runs rule .tagLeft (bank (.bit true :: .bit true :: rest) hd [] history) .tagRight
        (bank (.bit true :: rest) hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have d : Runs rule .tagRight (bank (.bit true :: rest) hd [] history) .header
        (bank rest hd [] history) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    have hdr := copyHeader rest hd [] history
    rw [List.append_nil] at hdr
    let payload := BitTape.bits (MaterializedLedgerDecode.encodePayload rest)
    have content := encode (TreeIO.word tree) hd.reverse history
    have finish := flush ((.last :: payload.reverse) ++ hd.reverse) history
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse,
      List.length_append, List.length_cons, List.length_reverse] at finish
    have count : payload.length = 3 * (TreeIO.word tree).length := encodeLen _
    have width : TreeIO.width (outTree (.row word : Outcome N Word)) =
        (TreeIO.word tree).length + 4 := by
      rw [show outTree (.row word : Outcome N Word) = .pair (.tag 1) tree from rfl,
        TreeIO.pair_width]
      change 3 + (TreeIO.word tree).length + 1 = _
      omega
    have all := ((((((a.trans b).trans c).trans d).trans hdr).trans content).trans finish)
    change Runs rule .first (bank y hd [] history) .done
      (bank [] [] [] (MaterializedLedgerDecode.frame w [(p, rest)] ++ history)) _
    rw [frameEq, List.append_assoc hd payload [.last]]
    exact all.mono (by
      rw [count, width, show hd.length = w + 2 from addressLen _ _]
      unfold frameCost
      omega)

abbrev Port := Pair.Port ⊕ Bool

@[expose] def store (source : Store Pair.Port Cell) (address ledger : List Cell) : Store Port Cell
  | .inl i => source i
  | .inr false => address
  | .inr true => ledger

private def frameLink : Link Tape Port where
  toSlot
    | .reply => some (.inl .x)
    | .address => some (.inr false)
    | .reverse => none
    | .ledger => some (.inr true)
  fromSlot
    | .inl .x => some .reply
    | .inl _ => none
    | .inr false => some .address
    | .inr true => some .ledger
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i | b) j h
    · cases i <;> cases h
      rfl
    · cases b <;> cases h <;> rfl

private def sourceLink : Link Pair.Port Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (i | b) j h
    · cases h
      rfl
    · cases h

@[expose] def finalSource {N : ℕ} (w p : ℕ) (o : Outcome N Word) (history : List Cell) :
    Store Pair.Port Cell
  | .x => (resultTapes w p o history).1
  | i => TreeIO.state (outTree o) false i

def block : Draw.Block Port :=
  (sourceLink.drawSub BitTape.Sharp.auxiliary).seq
    (frameLink.call rule .first .done stopped).draw

/-- Execute the descent and commit a raw word to the ledger only for a row result.
A rejection or proper divisor leaves the ledger untouched and preserves the reply. -/
theorem run {N W : ℕ} {f : BitTape.Public.Field N} (ready : TerminalAuxiliaryCm.Ready f W)
    (algCost : ℕ) (reportBound : ∀ R, f.Active R →
      TerminalAuxiliaryCm.reportUnit N W * LateInternalGatePrices.genus R.child ≤ algCost)
    (w p : ℕ) (primeSize : p.size ≤ W) (history : List Cell)
    {bits tail : List Bool} {o : Outcome N Word} (hit : f.top p bits = some (o, tail)) :
    ∃ used, bits = used ++ tail ∧
      block.Exec (store (TreeIO.state (f.root p) true) (address w p) history)
        (store (finalSource w p o history) (resultTapes w p o history).2.1
          (resultTapes w p o history).2.2)
        used (TerminalAuxiliaryCm.price f W algCost + 1 +
          frameCost w (TerminalAuxiliaryCm.area N W (TerminalAuxiliaryCm.depth f))) := by
  obtain ⟨used, split, width, source⟩ := TerminalAuxiliaryCm.run ready algCost reportBound p primeSize hit
  let state := TreeIO.state (outTree o) false
  let before := store state (address w p) history
  let after := store (finalSource w p o history) (resultTapes w p o history).2.1
    (resultTapes w p o history).2.2
  have search := sourceLink.drawRun source
    (m := store (TreeIO.state (f.root p) true) (address w p) history) (s := before)
    (by intro i; rfl) (by intro i; rfl)
    (by
      rintro (i | b) h
      · cases h
      · cases b <;> rfl)
  have appendRow := frameLink.invoke stopped (format w p o history) (m := before) (s := after)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (i | b) h
      · cases i <;> first | rfl | cases h
      · cases b <;> cases h)
  have joined := search.seq appendRow.draw
  rw [List.append_nil] at joined
  refine ⟨used, split, joined.mono ?_⟩
  unfold frameCost
  omega

end TerminalLedgerCm

#print axioms TerminalLedgerCm.run
#print axioms TerminalLedgerCm.row_ledger_frame
