/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideSetupCm
public import GroupedAuxAfterMainCm
public import CofinalAuxAndWideCm
public import Batteries.Tactic.OpenPrivate
import all CofinalAuxAndWideCm
public import FreshAuxAfterMainCm
import all FreshAuxAfterMainCm

public section

/-! Preserve the reached Main and narrow archives while drawing the
wide field from the next independent suffix and the same saved plan. -/
noncomputable section
namespace CofinalGroupedAndWideCm

open BitTape
open ExpandedRadixRecoveryCm (injection drawSub overlay overlay_at)
open BitYBaseCalls (Coefficients)
open CofinalWideNumericCm (level height probeWidth fuel)
open CofinalFreshAuxCm (Setup)
open private entry_inj from FreshAuxAfterMainCm
open private extend from CofinalAuxAndWideCm

set_option maxRecDepth 33000
set_option maxHeartbeats 5300000

abbrev Before := GroupedAuxAfterMainCm.Tape
abbrev Wide := CofinalFreshAuxCm.Tape
abbrev Tape := Before ⊕ Wide

@[expose] def bank (previous : Store Before Cell) : Store Tape Cell :=
  Sum.elim previous (fun _ => [])

@[expose] def oldLink := injection (J:=Tape) Sum.inl (fun _ _ h => Sum.inl.inj h)

private def extendGrouped : FreshAuxAfterMainCm.Tape → Tape
  | .inl m => .inl (.inl (.inl m))
  | .inr w => .inr w

private theorem extend_inj : Function.Injective extendGrouped := by
  rintro (i|i) (j|j) h <;> cases h <;> rfl

def widePort (i : Wide) : Tape := extendGrouped (FreshAuxAfterMainCm.entryPort i)

def wide := injection widePort (extend_inj.comp entry_inj)

@[expose] def admitted (store : View Tape Cell) : Bool :=
  GroupedAuxAfterMainCm.admitted (fun p => store (.inl p))

private def stopped := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

def block (setup : Draw.Block PrivateThenSetupCm.Setup) :=
  (oldLink.drawSub (GroupedAuxAfterMainCm.block setup)).seq
    (Draw.Block.choose admitted (wide.drawSub CofinalWideSetupCm.block) stopped)

theorem same_start (q : ProbePlanNumbersCm.Query) (j f : ℕ) (p : Store Before Cell)
    (read : p (.inl (.inl FreshAuxAfterMainCm.saved)) = TreeIO.tape (CofinalWideNumericCm.input q))
    (x : p (.inl (.inl (FreshAuxAfterMainCm.original .x))) = Compact.bin q.N)
    (index : p (.inl (.inl (FreshAuxAfterMainCm.original .j))) = Compact.bin j)
    (cutoff : p (.inl (.inl (FreshAuxAfterMainCm.original .f))) = Compact.bin f) :
    ∀ i, CofinalWideSetupCm.initial q j f i = bank p (widePort i) := by
  intro i
  have h := CofinalAuxAndWideCm.same_start q j f (fun k=>p (.inl k)) read x index cutoff i
  change CofinalWideSetupCm.initial q j f i =
    bank p (extendGrouped (FreshAuxAfterMainCm.entryPort i))
  cases hport : FreshAuxAfterMainCm.entryPort i <;>
    simpa only [CofinalAuxAndWideCm.widePort,hport,extend,extendGrouped,CofinalAuxAndWideCm.bank,bank,Sum.elim_inl,Sum.elim_inr] using h

set_option linter.constructorNameAsVariable false in
theorem reached (setup : Draw.Block PrivateThenSetupCm.Setup)
    (q : ProbePlanNumbersCm.Query) (j f : ℕ) (w : Stream)
    {start previous : Store Before Cell} {before : List Bool} {opening : ℕ}
    (first : (GroupedAuxAfterMainCm.block setup).Exec start previous before opening)
    (cover : Draw.Covers w 0 before)
    (ready : admitted (peek (bank previous)) = true)
    (read : previous (.inl (.inl FreshAuxAfterMainCm.saved)) = TreeIO.tape (CofinalWideNumericCm.input q))
    (x : previous (.inl (.inl (FreshAuxAfterMainCm.original .x))) = Compact.bin q.N)
    (index : previous (.inl (.inl (FreshAuxAfterMainCm.original .j))) = Compact.bin j)
    (cutoff : previous (.inl (.inl (FreshAuxAfterMainCm.original .f))) = Compact.bin f)
    (openField : ∀ built, Coefficients q.N (level q) built → ∃ s bits price,
      FreshAuxProbeMountCm.block.Exec
        (FreshAuxProbeMountCm.start
          (SetupFromGeometryCm.readyBank q.N (level q) (height q) 1 (probeWidth q) (fuel q) built))
        s bits price ∧ Draw.Covers (Fair.drop before.length w) 0 bits) :
    ∃ (out : Store Tape Cell) (s : Store FreshAuxProbeMountCm.Tape Cell) (rest : List Bool) (cost : ℕ),
      (block setup).Exec (bank start) out (before++rest) (opening+1+(cost+2)) ∧
      Draw.Covers w 0 (before++rest) ∧
      ∀ i, out (widePort (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))) = s i := by
  obtain ⟨localOut,s,rest,cost,next,covers,seen⟩ :=
    CofinalWideSetupCm.reached q j f (Fair.drop before.length w) openField
  have front := oldLink.drawRun first (m:=bank start) (s:=bank previous)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) none
      · have impossible := none.symm.trans (oldLink.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  have mounted := drawSub wide widePort (fun _=>rfl) next (same_start q j f previous read x index cutoff)
  have continued := Draw.Block.choose_yes (D:=stopped) (cond:=admitted) ready mounted
  have onward : Draw.Covers w (0+before.length) rest := by
    simpa only [Nat.zero_add, Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp covers)
  refine ⟨_,s,rest,cost,front.seq continued,Draw.covers_append.mpr ⟨cover,onward⟩,?_⟩
  intro i
  exact (overlay_at wide (bank previous) localOut
    (i:=CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) rfl).trans (seen i)

end CofinalGroupedAndWideCm

#print axioms CofinalGroupedAndWideCm.reached
