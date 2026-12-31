/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateMixedRecoveryTailCm
public import FieldConfigReplayCm
public import Batteries.Tactic.OpenPrivate
import all PrivateMixedRecoveryTailCm

public section

/-! Install the existing branch carrier mirrors from the reached live
solver state. The live state itself never changes. -/
noncomputable section
namespace PrivateMixedLiveEchoCm

open BitTape BitXCode BitTape.Packing
open PrivateMixedRecoveryTailCm (Live Tape Local bank)
open ExpandedRadixRecoveryCm (injection)
open private rationalAt scalarAt recipeAt from PrivateMixedRecoveryTailCm

set_option maxRecDepth 35500
set_option maxHeartbeats 5200000
set_option synthInstance.maxSize 100000

@[expose] def slots : List Live := Finset.univ.toList
private def blank : Store Live Cell := fun _=>[]

def recipeState {N k : ℕ} {F : NativeMixedLedger.Family N k} {f : T}
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) (echo : Store Live Cell) :
    Store ResidentRecipeRecoveryMountCm.Port Cell :=
  ResidentRecipeRecoveryMountCm.bank (Walk.place (batch ResidentRecipeQueueCm.message slots)
    (ResidentRecipeQueueCm.context N f) []) (Sum.elim echo (PrivateRecipeQueueBootCm.blank []))

def localState {N k : ℕ} {F : NativeMixedLedger.Family N k} {f : T}
    (p : PrivateMixedRationalTailCm.Caps) (c : ReachedRecoverStageCm.Scratch) (seed : ZMod N)
    (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (r s j : Store Live Cell) : Local :=
  let raw := PrivateMixedRecoveryTailCm.initial (k:=k) p f s c seed (recipeState slots j)
  {raw with rational:=PrivateMixedRationalTailCm.start N k p f r}

def waiting {N k : ℕ} {F : NativeMixedLedger.Family N k} {f : T}
    (p : PrivateMixedRationalTailCm.Caps) (c : ReachedRecoverStageCm.Scratch) (seed : ZMod N)
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) : Local :=
  localState p c seed slots blank blank blank

private def rationalEcho (i : Live) := rationalAt (PrivateMixedRationalTailCm.livePort i)
private def scalarEcho (i : Live) := scalarAt (.inl (.inl i))
private def recipeEcho (i : Live) := recipeAt (.inr (.inl i))

private def copyPort (echo : Live→Tape) : FieldConfigReplayCm.Tape Live→Tape
  | .inl i=>.inl i
  | .inr i=>echo i

private def rationalCopy := injection (copyPort rationalEcho) (by
  rintro (_|_) (_|_) h <;> cases h <;> rfl)
private def scalarCopy := injection (copyPort scalarEcho) (by
  rintro (_|_) (_|_) h <;> cases h <;> rfl)
private def recipeCopy := injection (copyPort recipeEcho) (by
  rintro (_|_) (_|_) h <;> cases h <;> rfl)

def block := ((rationalCopy.subcall (FieldConfigReplayCm.block slots)).seq
  (scalarCopy.subcall (FieldConfigReplayCm.block slots))).seq
    (recipeCopy.subcall (FieldConfigReplayCm.block slots))

@[expose] def price (live : Store Live Cell) := 3*FieldConfigReplayCm.price live slots+2

private theorem copied (live : Store Live Cell) :
    (FieldConfigReplayCm.block slots).Exec (FieldConfigReplayCm.bank live blank)
      (FieldConfigReplayCm.bank live live) (FieldConfigReplayCm.price live slots) := by
  have all : FieldConfigReplayCm.result live blank slots=live := by
    funext i
    simp [FieldConfigReplayCm.result,slots]
  have ran := FieldConfigReplayCm.exec live blank slots (Finset.nodup_toList _) (fun _ _=>rfl)
  rw [all] at ran
  exact ran

private theorem excluded (l : Link (FieldConfigReplayCm.Tape Live) Tape) (i : Live) (j : Tape)
    (h : l.fromSlot j=none) (hit : l.toSlot (.inr i)=some j) : False := by
  rw [l.forward (.inr i) j hit] at h
  cases h

theorem mounted {N k : ℕ} {F : NativeMixedLedger.Family N k} {f : T}
    (p : PrivateMixedRationalTailCm.Caps) (c : ReachedRecoverStageCm.Scratch) (seed : ZMod N)
    (slots : List (ResidentRecipeQueueCm.Source N k F f)) (live : Store Live Cell) :
    block.Exec (bank live (waiting p c seed slots))
      (bank live (localState p c seed slots live live live)) (price live) := by
  let s (r q j : Store Live Cell) := bank live (localState p c seed slots r q j)
  have a := rationalCopy.subrun (copied live) (m:=s blank blank blank) (s:=s live blank blank)
    (by rintro (_|_); rfl; rfl) (by rintro (_|_); rfl; rfl) (by
      rintro (_|(_|(i|g))) h
      · rfl
      · rfl
      · rcases i with ((i|q)|r)|u
        · exact (excluded rationalCopy i _ h rfl).elim
        · rfl
        · rfl
        · cases u; rfl
      · rcases g with _|(_|_) <;> rfl)
  have b := scalarCopy.subrun (copied live) (m:=s live blank blank) (s:=s live live blank)
    (by rintro (_|_); rfl; rfl) (by rintro (_|_); rfl; rfl) (by
      rintro (_|(_|(_|(i|g)))) h
      · rfl
      · rfl
      · rfl
      · rcases i with (i|q)|r
        · exact (excluded scalarCopy i _ h rfl).elim
        · rfl
        · rfl
      · cases g <;> rfl)
  have d := recipeCopy.subrun (copied live) (m:=s live live blank) (s:=s live live live)
    (by rintro (_|_); rfl; rfl) (by rintro (_|_); rfl; rfl) (by
      rintro (_|(_|(_|(_|(i|_))))) h
      · rfl
      · rfl
      · rfl
      · rfl
      · rcases i with _|(i|q)
        · rfl
        · exact (excluded recipeCopy i _ h rfl).elim
        · rfl
      · rfl)
  exact ((a.seq b).seq d).mono (by unfold price; omega)

end PrivateMixedLiveEchoCm

#print axioms PrivateMixedLiveEchoCm.mounted
