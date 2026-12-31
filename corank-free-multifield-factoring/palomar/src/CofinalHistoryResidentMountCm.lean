/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalHistoryJobsMountCm
public import RuntimeSetupPortsCm
public import InstalledSetupCopyCm
public import Batteries.Tactic.OpenPrivate
import all RuntimeSetupPortsCm
public import CofinalGroupedAuxCm
import all CofinalGroupedAuxCm
public import GroupedAuxAfterMainCm
import all GroupedAuxAfterMainCm
public import CofinalDriverLayoutCm
import all CofinalDriverLayoutCm

public section

/-! The two history queue views receive the actual settled grouped
auxiliary field bank. The original sampler archive remains live. -/
noncomputable section
namespace CofinalHistoryResidentMountCm

open BitTape
open ExpandedRadixRecoveryCm (injection injection_off overlay overlay_at overlay_off)
open CofinalHistoryJobsMountCm (Tape Runtime runtimeAt runtime_injective)
open private inTarget from RuntimeSetupPortsCm
open private openPort_inj from CofinalGroupedAuxCm
open private entry_injective from GroupedAuxAfterMainCm
open private main shared from CofinalDriverLayoutCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 166000

abbrev Setup := FreshSetupEntryCm.Tape

@[expose] def source (i : Setup) : Tape := CofinalDriverLayoutCm.mainPort
  (CofinalMainSignedSchedulerCm.preludePort (.inl (GroupedAuxAfterMainCm.entryPort
    (CofinalGroupedAuxCm.openPort (.inl i)))))

def targetRuntime (prior : Bool) (i : Setup) : Runtime :=
  if prior then .inl (.inl (inTarget i)) else .inl (.inr (.inl (.inr (.inl (inTarget i)))))

def target (prior : Bool) (i : Setup) : Tape := runtimeAt (targetRuntime prior i)

theorem active_history (i : Setup) :
    target false i=CofinalHistoryJobsMountCm.historyAt (NarrowHistoryDensePortsCm.historySetup i) := by rfl

private theorem source_injective : Function.Injective source := by
  intro i j h
  let a := CofinalMainSignedSchedulerCm.preludePort (.inl (GroupedAuxAfterMainCm.entryPort
    (CofinalGroupedAuxCm.openPort (.inl i))))
  let b := CofinalMainSignedSchedulerCm.preludePort (.inl (GroupedAuxAfterMainCm.entryPort
    (CofinalGroupedAuxCm.openPort (.inl j))))
  have eq : a=b := Option.some.inj
    ((main.forward a (CofinalDriverLayoutCm.mainPort b) (congrArg some h)).symm.trans
      (main.forward b (CofinalDriverLayoutCm.mainPort b) rfl))
  have same : GroupedAuxAfterMainCm.entryPort (CofinalGroupedAuxCm.openPort (.inl i))=
      GroupedAuxAfterMainCm.entryPort (CofinalGroupedAuxCm.openPort (.inl j)) :=
    Sum.inl.inj (Sum.inl.inj (Sum.inl.inj eq))
  exact Sum.inl.inj (openPort_inj (entry_injective same))

private theorem target_inj (prior : Bool) : Function.Injective (target prior) := by
  intro i j same
  have h := runtime_injective same
  have inner : inTarget i=inTarget j := by
    cases prior
    · exact Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h))))
    · exact Sum.inl.inj (Sum.inl.inj h)
  exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj inner)))

private theorem distinct (b : Bool) (i j : Setup) : source i≠target b j := by
  unfold source CofinalDriverLayoutCm.mainPort shared target runtimeAt CofinalHistoryJobsMountCm.historyAt
  split <;> intro h <;> cases h

private theorem targets_apart (i j : Setup) : target false i≠target true j := by
  intro same
  have incompatible := Sum.inl.inj (runtime_injective same)
  cases incompatible

private def port (prior : Bool) : InstalledSetupCopyCm.Port→Tape
  | .inl i=>source i
  | .inr i=>target prior i

private def link (prior : Bool) := injection (port prior) (by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (source_injective h)
  · exact (distinct _ _ _ h).elim
  · exact (distinct _ _ _ h.symm).elim
  · exact congrArg Sum.inr (target_inj _ h))

private def dest (prior : Bool) := injection (target prior) (target_inj prior)

@[expose] def view (m : Store Tape Cell) : Store Setup Cell := fun i=>m (source i)
def installed (m : Store Tape Cell) (prior : Bool) := overlay (dest prior) m (view m)

def copy (prior : Bool) := (link prior).subcall InstalledSetupCopyCm.block
def block : Block Tape := (copy false).seq (copy true)

theorem saved (m : Store Tape Cell) (prior : Bool) (i : Setup) : installed m prior (source i)=m (source i) := by
  have off : (dest prior).fromSlot (source i)=none :=
    injection_off _ _ (fun j h=>distinct prior i j h.symm)
  exact overlay_off _ _ _ off

theorem placed (m : Store Tape Cell) (prior : Bool) (i : Setup) :
    installed m prior (target prior i)=m (source i) := overlay_at (dest prior) m (view m) (i:=i) rfl

theorem same_view (m : Store Tape Cell) (prior : Bool) : view (installed m prior)=view m := by
  funext i
  exact saved m prior i

theorem aside (m : Store Tape Cell) (prior : Bool) {p : Tape} (off : ∀ i,target prior i≠p) :
    installed m prior p=m p := overlay_off _ _ _ (injection_off _ _ off)

theorem copied (m : Store Tape Cell) (prior : Bool) (empty : ∀ i,m (target prior i)=[]) :
    (copy prior).Exec m (installed m prior) (InstalledSetupCopyCm.fee (view m)) := by
  apply (link prior).subrun (InstalledSetupCopyCm.run (view m))
  · rintro (i|i)
    · rfl
    · exact (empty i).symm
  · rintro (i|i)
    · exact (saved m prior i).symm
    · exact (placed m prior i).symm
  · intro p off
    apply Eq.symm
    apply aside
    intro i same
    have hit := (link prior).forward (.inr i) p (congrArg some same)
    cases (off.symm.trans hit)

theorem reached (m : Store Tape Cell) (first : ∀ i,m (target false i)=[])
    (emptyPrior : ∀ i,m (target true i)=[]) :
    let out := installed (installed m false) true
    block.Exec m out (InstalledSetupCopyCm.fee (view m)+1+InstalledSetupCopyCm.fee (view m)) ∧
      (∀ b i,out (target b i)=m (source i)) := by
  intro out
  have empty : ∀ i,installed m false (target true i)=[] := fun i=>
    (aside m false (fun j=>targets_apart j i)).trans (emptyPrior i)
  have a := copied m false first
  have b := copied (installed m false) true empty
  rw [same_view] at b
  refine ⟨a.seq b,?_⟩
  rintro (_|_) i
  · exact (aside (installed m false) true (fun j h=>targets_apart i j h.symm)).trans (placed m false i)
  · exact (placed (installed m false) true i).trans (saved m false i)

end CofinalHistoryResidentMountCm

#print axioms CofinalHistoryResidentMountCm.active_history
#print axioms CofinalHistoryResidentMountCm.reached
