/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetainedMainPeelCm
public import MixedExpandedFlagsCm
public import TreeTapePairCm
import all MixedExpandedFlagsCm
import all ExpandedSignedParityCm

public section

/-! Build one expanded private frame from the actually peeled signed
row, its original ordinal, and the installed mixed probe context. -/
noncomputable section
namespace MixedPeeledFrameCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width state)
open PhysicalSignedPeelingCm (Row StampedAtom atomTree)
open ExpandedLedgerSurveyCm (Record frame)
open InitialMainSignedLedgerCm (ReachedRow)

set_option maxRecDepth 33000
set_option maxHeartbeats 5100000

abbrev Base := RetainedMainPeelCm.Port
abbrev Port := Base ⊕ (Pair.Port ⊕ Bool)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (base : Store Base Cell) (work : Store Pair.Port Cell) (resident temporary : List Cell) : Store Port Cell
  | .inl p => base p
  | .inr (.inl p) => work p
  | .inr (.inr false) => resident
  | .inr (.inr true) => temporary

@[expose] def residentPort : Port := .inr (.inr false)
@[expose] def framePort : Port := .inr (.inl .x)
private def temp : Port := .inr (.inr true)
private def yesPort : Port := .inr (.inl .second)

private def pairLink : Link Pair.Port Port where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def joinLink : Link Once.Port Port where
  toSlot | .x => some temp | .out => some framePort
  fromSlot | .inr (.inr true) => some .x | .inr (.inl .x) => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (_|(p|b)) i h; cases h; cases p <;> cases h; rfl; cases b <;> cases h; rfl

private def copyOriginal := Block.copy (.inl RetainedMainPeelCm.original : Port) framePort (by nofun)
private def copyRow := Block.copy (.inl RetainedMainPeelCm.signed : Port) framePort (by nofun)
private def copyResident := Block.copy residentPort temp (by nofun)
private def save := Block.move framePort temp (by nofun)
private def armRule (_ : View Port Cell) : Port → Cmd Cell
  | .inr (.inl .second) => .push (.bit true)
  | _ => .stay
private def arm := Order.Control.one armRule
def marker : T := .pair (((T.literal (.bit true)).mk T.arg.fst).mk (.literal (.bit false))) .nil
private def mark := pairLink.subcall (TreeIO.body marker)
private def split := pairLink.subcall ExpandedSignedSplitCm.block
private def pair := joinLink.subcall TreeTapePairCm.block
private def flags := pairLink.subcall MixedExpandedFlagsCm.block
private def render := pairLink.subcall ExpandedSignedParityCm.block

def block := ((((((((copyOriginal.seq mark).seq save).seq copyRow).seq arm).seq split).seq pair).seq
  copyResident).seq pair).seq (flags.seq render)

private theorem marker_call (original signed : T) :
    Call marker (.pair original signed) (.pair (.pair (.bit true) original) (.bit false)) 7 :=
  Call.body ((Within.literal.mk Within.arg.left).mk Within.literal)

theorem run {N : ℕ} (base : Store Base Cell) (r : ReachedRow N) (before after : Row StampedAtom)
    (c : MixedExpandedFlagsCm.Resident) {es : List (SparseParityRuns.Entry Wave3GCRTParityLabels.Column)} {work : ℕ}
    (original : base RetainedMainPeelCm.original = tape (RetainedMainSignedJobCm.job r before))
    (peeled : base RetainedMainPeelCm.signed = tape (after.tree atomTree))
    (reached : MixedExpandedFlagsCm.Trace c (ExpandedSignedSplitCm.atomPart after.entries) es work)
    (bound : ℕ) (fits : ∀ e ∈ (ExpandedSignedParityCm.expanded after (RetainedMainSignedJobCm.identity r) true
      (MainExpandedFlagsCm.terms es) (fun _ h=>MainExpandedFlagsCm.terms_positive _ h)).terms, e.1.size≤bound) :
    let oid := RetainedMainSignedJobCm.identity r
    let identity := T.pair (.bit true) oid
    let ready := MixedExpandedFlagsCm.input c after oid true
    let terms := ExpandedSignedParityCm.frameInput after oid true (MainExpandedFlagsCm.terms es)
    let result : Record := ⟨ExpandedSignedParityCm.expanded after oid true (MainExpandedFlagsCm.terms es)
      (fun _ h=>MainExpandedFlagsCm.terms_positive _ h),bound,fits⟩
    block.Exec (bank base (Pair.setup [] [] [] [.bit true]) (tape c.tree) [])
      (bank base (state (frame result) true) (tape c.tree) [])
      (3*width (RetainedMainSignedJobCm.job r before)+4+1+
        TreeIO.bill marker (RetainedMainSignedJobCm.job r before) identity false 7+1+
        (4*width identity+7)+1+(3*width (after.tree atomTree)+4)+1+1+1+
        ExpandedSignedSplitCm.price after+1+TreeTapePairCm.fee identity+1+(3*width c.tree+4)+1+
        TreeTapePairCm.fee c.tree+1+
        (TreeIO.bill MixedExpandedFlagsCm.program ready terms true (work+30)+1+
          TreeIO.bill ExpandedSignedParityCm.program terms (frame result) true (ExpandedSignedParityCm.fee after))) := by
  intro oid identity ready terms result
  let early := RetainedMainSignedJobCm.job r before
  let raw := after.tree atomTree
  let splitRow := ExpandedSignedSplitCm.output after
  let data := tape c.tree
  let stage (q : Store Pair.Port Cell) (s : List Cell) := bank base q data s
  let zero := Pair.setup [] [] [] [.bit true]
  let loaded := stage (state early true) []
  let marked := stage (state identity false) []
  let moved := stage (Pair.setup [] [] [] []) (tape identity)
  let row := stage (state raw false) (tape identity)
  let armed := stage (state raw true) (tape identity)
  let separated := stage (state splitRow true) (tape identity)
  let labelled := stage (state (.pair identity splitRow) true) []
  let loadedContext := stage (state (.pair identity splitRow) true) data
  let prepared := stage (state ready true) []
  let flagged := stage (state terms true) []
  let done := stage (state (frame result) true) []
  have a := Block.copy_exec (.inl RetainedMainPeelCm.original : Port) framePort (by nofun)
    (m:=stage zero []) (s:=loaded) original rfl rfl (by
      
      rintro (_|(p|b)) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases b <;> rfl)
  have b := pairLink.subrun (TreeIO.one (marker_call oid (before.tree atomTree))) (m:=loaded) (s:=marked)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|b)) h; rfl; cases h; cases b <;> rfl)
  have d := Block.move_exec framePort temp (by nofun) (m:=marked) (s:=moved) (a:=tape identity)
    rfl rfl rfl rfl (by 
      rintro (_|(p|b)) h g
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases b <;> first | rfl | exact (g rfl).elim)
  have e := Block.copy_exec (.inl RetainedMainPeelCm.signed : Port) framePort (by nofun)
    (m:=moved) (s:=row) peeled rfl rfl (by
      
      rintro (_|(p|b)) h
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · cases b <;> rfl)
  have f : arm.Exec row armed 1 := by
    apply Order.Control.exec
    rintro (_|(p|b))
    · rfl
    · cases p <;> rfl
    · cases b <;> rfl
  have g := pairLink.subrun (ExpandedSignedSplitCm.physical after) (m:=armed) (s:=separated)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|b)) h; rfl; cases h; cases b <;> rfl)
  have h := joinLink.subrun (TreeTapePairCm.exec identity splitRow) (m:=separated) (s:=labelled)
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
    (by 
      rintro (_|(p|b)) no
      · rfl
      · cases p <;> first | rfl | cases no
      · cases b <;> first | rfl | cases no)
  have j := Block.copy_exec residentPort temp (by nofun) (m:=labelled) (s:=loadedContext) (a:=data)
    rfl rfl rfl (by rintro (_|(_|b)) no; rfl; rfl; cases b <;> first | rfl | exact (no rfl).elim)
  have k := joinLink.subrun (TreeTapePairCm.exec c.tree (.pair identity splitRow)) (m:=loadedContext) (s:=prepared)
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
    (by 
      rintro (_|(p|b)) no
      · rfl
      · cases p <;> first | rfl | cases no
      · cases b <;> first | rfl | cases no)
  have m := pairLink.subrun (TreeIO.one (MixedExpandedFlagsCm.counted c after oid true reached))
    (m:=prepared) (s:=flagged) (fun _=>rfl) (fun _=>rfl)
    (by rintro (_|(_|b)) no; rfl; cases no; cases b <;> rfl)
  have n := pairLink.subrun (TreeIO.one (ExpandedSignedParityCm.counted after oid true (MainExpandedFlagsCm.terms es)
    (fun _ h=>MainExpandedFlagsCm.terms_positive _ h)))
    (m:=flagged) (s:=done) (fun _=>rfl) (fun _=>rfl)
    (by rintro (_|(_|b)) no; rfl; cases no; cases b <;> rfl)
  simpa only [block, copyOriginal, mark, save, copyRow, arm, split, pair, copyResident, flags, render,
    TreeIO.tape_len, data, early, raw, stage, zero, done, ready, terms, result, identity,
    MixedExpandedFlagsCm.block, ExpandedSignedParityCm.block, RetainedMainSignedJobCm.job,
    ExpandedLedgerSurveyCm.frame, Nat.add_assoc] using ((((((((a.seq b).seq d).seq e).seq f).seq g).seq h).seq j).seq k).seq (m.seq n)

end MixedPeeledFrameCm

#print axioms MixedPeeledFrameCm.run
