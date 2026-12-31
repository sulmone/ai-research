/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetainedScalarViewCm
public import PrivateMixedSparsePortCm
import all LedgerSelectedRowsCm
import all PrivateRadixCompletionCm
import all MainTerminalSurveyFormatCm
import all PhysicalSignedPeelingCm
import all PrivateRadixQueriesCm
import all CappedPrivateFirstBandCm

public section

/-! Build the private CRT picker tape from the original private rows
retained by the same ledger walk. The solver tape remains resident. -/
noncomputable section
namespace PrivateMixedScalarRecoveryCm

open BitTape BitXCode BitTape.Packing
open InitialMainSignedLedgerCm (ReachedRow)
open TreeIO (tape width)
open scoped Classical

set_option maxRecDepth 33000
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 100000

abbrev Live := PrivateMixedSparsePortCm.Port
abbrev Tape := Live ⊕ (Once.Port ⊕ Unit)

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def retainedAt : Live := .inl (.inl (.inl QualifiedRetainedMainCm.outputPort))
@[expose] def viewAt : Tape := .inr (.inl .out)
private def scratch : Tape := .inr (.inr ())

@[expose] def bank (live : Store Live Cell) (archive : Store Once.Port Cell) (extra : List Cell) : Store Tape Cell :=
  Sum.elim live (Sum.elim archive (fun _=>extra))

private def orient : Link Bool Tape where
  toSlot | false => some scratch | true => some viewAt
  fromSlot | .inr (.inr ()) => some false | .inr (.inl .out) => some true | _ => none
  forward := by rintro (_|_) i h <;> cases h <;> rfl
  backward := by rintro (_|(p|u)) i h; cases h; cases p <;> cases h; rfl; cases u; cases h; rfl

private def once : Link Once.Port Tape where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by
    rintro (_|(p|_)) i h
    · cases h
    · change some p = some i at h
      cases h
      rfl
    · cases h

private def copyRows := Block.copy (.inl retainedAt : Tape) scratch (by nofun)

def viewBlock := (copyRows.seq (orient.subcall PrivateRowChronologyCm.flush)).seq
  (once.subcall RetainedScalarViewCm.program)

theorem view_mounted {N : ℕ} (live : Store Live Cell)
    (field lo hi limit : ℕ) (pos : 0<N) (rs : List (ReachedRow N))
    (resident : live retainedAt = (batch (ReachedRow.output field lo hi) rs).reverse)
    (room : N.size+2 ≤ limit) (ctx : width (BitXCode.num N.size) ≤ limit)
    (fits : ∀ r ∈ rs, width (r.output field lo hi) ≤ limit ∧
      (RetainedScalarViewCm.emitted ⟨N,pos,field,lo,hi,r⟩).length ≤ limit) :
    ∃ spent, viewBlock.Exec (bank live (Once.bank (tape (BitXCode.num N.size)) []) [])
      (bank live (Once.bank (tape (BitXCode.num N.size))
        (LedgerSelectedRowsCm.source (rs.map (fun r => Tickets.plain N.size [r.row.original.scalar.val])))) [])
      spent := by
  let raw := batch (ReachedRow.output field lo hi) rs
  let ctxCode := tape (BitXCode.num N.size)
  let encoded := LedgerSelectedRowsCm.source (rs.map (fun r => Tickets.plain N.size [r.row.original.scalar.val]))
  let s (x y : List Cell) := bank live (Once.bank ctxCode x) y
  have copied := Block.copy_exec (.inl retainedAt : Tape) scratch (by nofun)
    (m:=s [] []) (s:=s [] raw.reverse) resident rfl rfl (by
      rintro (_|(_|u)) h
      · rfl
      · rfl
      · cases u; exact (h rfl).elim)
  have load := orient.subrun (PrivateRowChronologyCm.flush_exec raw [])
    (m:=s [] raw.reverse) (s:=s raw [])
    (by intro b; cases b <;> rfl)
    (by intro b; cases b; rfl; exact List.append_nil _)
    (by
      rintro (_|(p|u)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · cases u; cases h)
  have viewRun := RetainedScalarViewCm.reached N field lo hi limit pos rs room ctx fits
  have viewed := once.subrun viewRun (m:=s raw []) (s:=s encoded [])
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|u)) h
      · rfl
      · cases h
      · cases u; rfl)
  exact ⟨_,(copied.seq load).seq viewed⟩

abbrev Fold := SelectedRationalRootsCm.Tape Pick.Fold.Stack
abbrev Finish := Tape ⊕ Fold

local instance : DecidableEq Finish := Classical.decEq _

@[expose] def privateAt : Finish := .inr (.inr .acc)
private def answerAt : Finish := .inr (.inl (some .answer))
private def statusAt : Finish := .inr (.inl (some .status))

@[expose] def finishBank (previous : Store Tape Cell) (fold : Store Fold Cell) : Store Finish Cell :=
  Sum.elim previous fold

private def foldView : Fold := .inl (some .data)

private def foldWire : Link Fold Finish where
  toSlot
    | .inl (some .data) => some (.inl viewAt)
    | p => some (.inr p)
  fromSlot
    | .inl (.inr (.inl .out)) => some foldView
    | .inl _ | .inr (.inl (some .data)) => none
    | .inr p => some p
  forward := by
    rintro ((_|p)|_) i h
    · cases h; rfl
    · cases p <;> cases h <;> rfl
    · cases h; rfl
  backward := by
    rintro (p|((_|i)|_)) j h
    · rcases p with (_|(i|u))
      · cases h
      · cases i <;> cases h; rfl
      · cases u; cases h
    · cases h; rfl
    · cases i <;> cases h <;> rfl
    · cases h; rfl

private def copyAnswer := Block.copy (.inl (.inl PrivateMixedSparsePortCm.answerPort) : Finish) answerAt (by nofun)
private def copyStatus := Block.copy (.inl (.inl PrivateMixedSparsePortCm.statusPort) : Finish) statusAt (by nofun)
def foldBlock := (copyAnswer.seq copyStatus).seq (foldWire.subcall SelectedRationalRootsCm.privateBlock)

private def picking (answer status : List Cell) : Store (Option Pick.Stack) Cell
  | some .answer => answer
  | some .status => status
  | _ => []

def waiting {N : ℕ} (previous : Store Tape Cell) (start : ZMod N) : Store Finish Cell :=
  finishBank previous (SelectedRationalRootsCm.bank (picking [] []) (Pick.Fold.bank
    (Pick.Scalar.num N.size start.val) (Pick.Scalar.num N.size N) [] []))

theorem folded {N : ℕ} [NeZero N] (big : 1<N) (previous : Store Tape Cell)
    (start : ZMod N) (rows : List (Option (ZMod N))) (w : ℕ) (reply : Pick.Answer)
    (view : previous viewAt = LedgerSelectedRowsCm.source (SelectedRationalRootsCm.scalarView rows))
    (answer : previous (.inl PrivateMixedSparsePortCm.answerPort) = Validate.binary w reply)
    (status : previous (.inl PrivateMixedSparsePortCm.statusPort) = [.bit reply.isSome]) :
    ∃ (endState : Store Finish Cell) (spent : ℕ), foldBlock.Exec (waiting previous start) endState spent ∧
      endState privateAt = Pick.Scalar.num N.size (SelectedRationalRootsCm.privateRoot start rows reply).val ∧
      (∀ i, endState (.inl i) = previous i) := by
  let a := Validate.binary w reply
  let flag := [Cell.bit reply.isSome]
  let words := SelectedRationalRootsCm.scalarView rows
  let accumulator := Pick.Fold.bank (Pick.Scalar.num N.size start.val) (Pick.Scalar.num N.size N) [] []
  let base (x y : List Cell) := finishBank previous (SelectedRationalRootsCm.bank (picking x y) accumulator)
  have saved := Block.copy_exec (.inl (.inl PrivateMixedSparsePortCm.answerPort) : Finish) answerAt (by nofun)
    (m:=waiting previous start) (s:=base a []) answer rfl rfl (by
      rintro (_|((_|i)|_)) h
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  have clipped := Block.copy_exec (.inl (.inl PrivateMixedSparsePortCm.statusPort) : Finish) statusAt (by nofun)
    (m:=base a []) (s:=base a flag) status rfl rfl (by
      rintro (_|((_|i)|_)) h
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  let result := SelectedRationalRootsCm.bank
    (SelectedRationalRootsCm.drained (LedgerSelectedRowsCm.output words reply))
    (Pick.Fold.bank (Pick.Scalar.num N.size start.val) (Pick.Scalar.num N.size N) []
      (Pick.Scalar.num N.size (SelectedRationalRootsCm.privateRoot start rows reply).val))
  let out := finishBank previous (fun p => if p = foldView then [] else result p)
  have used := foldWire.subrun (SelectedRationalRootsCm.private_exec big w start rows reply)
    (m:=base a flag) (s:=out)
    (by
      rintro ((_|i)|p)
      · rfl
      · cases i <;> first | rfl | exact view.symm
      · cases p <;> rfl)
    (by
      rintro ((_|i)|p)
      · rfl
      · cases i <;> first | rfl | exact view.symm
      · cases p <;> rfl)
    (by
      rintro (_|((_|i)|_)) no
      · rfl
      · cases no
      · cases i <;> first | rfl | cases no
      · cases no)
  exact ⟨out,_,(saved.seq clipped).seq used,rfl,fun _=>rfl⟩

private def tapeLink : Link Tape Finish where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (i|_) j h; cases h; rfl; cases h

def block := (tapeLink.subcall viewBlock).seq foldBlock

theorem reached {N : ℕ} [NeZero N] (big : 1<N) (live : Store Live Cell)
    (start : ZMod N) (field lo hi limit w : ℕ) (rs : List (ReachedRow N)) (reply : Pick.Answer)
    (resident : live retainedAt = (batch (ReachedRow.output field lo hi) rs).reverse)
    (answer : live PrivateMixedSparsePortCm.answerPort = Validate.binary w reply)
    (status : live PrivateMixedSparsePortCm.statusPort = [.bit reply.isSome])
    (room : N.size+2 ≤ limit) (ctx : width (BitXCode.num N.size) ≤ limit)
    (fits : ∀ r ∈ rs, width (r.output field lo hi) ≤ limit ∧
      (RetainedScalarViewCm.emitted ⟨N,Nat.zero_lt_of_lt big,field,lo,hi,r⟩).length ≤ limit) :
    let previous := bank live (Once.bank (tape (BitXCode.num N.size)) []) []
    let choices := rs.map (fun r => some r.row.original.scalar)
    ∃ out cost, block.Exec (waiting previous start) out cost ∧
      out privateAt = Pick.Scalar.num N.size (SelectedRationalRootsCm.privateRoot start choices reply).val ∧
      ∀ i, out (.inl (.inl i)) = live i := by
  intro previous choices
  let after := bank live (Once.bank (tape (BitXCode.num N.size))
    (LedgerSelectedRowsCm.source (rs.map (fun r => Tickets.plain N.size [r.row.original.scalar.val])))) []
  obtain ⟨spent, views⟩ := view_mounted live field lo hi limit (Nat.zero_lt_of_lt big) rs resident room ctx fits
  have made := tapeLink.subrun views (m:=waiting previous start) (s:=waiting after start)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h; cases h; rfl)
  have view : after viewAt = LedgerSelectedRowsCm.source (SelectedRationalRootsCm.scalarView choices) := by
    simp only [after,viewAt,bank,SelectedRationalRootsCm.scalarView,choices,List.map_map]
    rfl
  obtain ⟨out,fee,ran,exactRoot,stable⟩ := folded big after start choices w reply view answer status
  exact ⟨out,spent+1+fee,made.seq ran,exactRoot,fun i => stable (.inl i)⟩

end PrivateMixedScalarRecoveryCm

#print axioms PrivateMixedScalarRecoveryCm.view_mounted

#print axioms PrivateMixedScalarRecoveryCm.folded

#print axioms PrivateMixedScalarRecoveryCm.reached
