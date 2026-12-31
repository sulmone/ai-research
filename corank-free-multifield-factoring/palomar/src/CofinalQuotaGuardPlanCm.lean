/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedPrivatePlanAgreement
public import MainPrivateQuotaRun
import all ReachedPrivatePlanAgreement
import all MainPrivateQuotaRun

@[expose] public section

/-! The ideal visitation ceilings guard the credited Boolean plan
while the physical sampler uses the same accepted prefix. -/
noncomputable section
namespace CofinalQuotaGuardPlanCm

open AdaptiveClassDraw (Plan)
open FairCursorLaw
open ReachedPrivatePlanAgreement (fixed)
open MainPrivateCounterReserve (debit)
open MainPrivateQuotaRun (count count_succ)
open scoped Classical

set_option maxRecDepth 31000
set_option maxHeartbeats 6200000

variable {E K : Type}

def charge (mark : K→E→Prop) (used : K→ℕ) (picked : E) : K→ℕ :=
  fun i=>used i+debit (mark i picked)

def guarded (mark : K→E→Prop) (cap : K→ℕ) : {n : ℕ}→Plan E n→(K→ℕ)→Plan E n
  | _,.stop winner,_=>.stop winner
  | _,.flip l r,used=>.flip (guarded mark cap l used) (guarded mark cap r used)
  | _,.ask next,used=>.ask fun e=>
    if ∀ i,charge mark used e i≤cap i then guarded mark cap (next e) (charge mark used e) else .stop false

inductive Path (p : Cursor (Option E)) :
    {n : ℕ}→Plan E n→List Bool→List E→List Bool→Prop
  | stop (n : ℕ) (tail : List Bool) : Path p (.stop (n:=n) true) tail [] tail
  | left {n : ℕ} {l r : Plan E n} {bits tail : List Bool} {asked : List E}
      (next : Path p l bits asked tail) : Path p (.flip l r) (false::bits) asked tail
  | right {n : ℕ} {l r : Plan E n} {bits tail : List Bool} {asked : List E}
      (next : Path p r bits asked tail) : Path p (.flip l r) (true::bits) asked tail
  | ask {n : ℕ} {next : E→Plan E n} {bits rest tail : List Bool} {e : E} {asked : List E}
      (picked : p bits=(some e,rest)) (later : Path p (next e) rest asked tail) :
    Path p (.ask next) bits (e::asked) tail

theorem Path.execute {p : Cursor (Option E)} {n : ℕ} {tree : Plan E n}
    {bits tail : List Bool} {asked : List E} (path : Path p tree bits asked tail) :
    AdaptiveClassTape.execute p tree bits=(true,tail) := by
  induction path with
  | stop => rfl
  | left _ ih => exact ih
  | right _ ih => exact ih
  | ask picked _ ih =>
    simpa only [AdaptiveClassTape.execute,FairCursorLaw.chain,picked,Option.elim_some] using ih

theorem extract (p : Cursor (Option E)) (mark : K→E→Prop) (cap : K→ℕ)
    {n : ℕ} (tree : Plan E n) (used : K→ℕ) (start : ∀ i,used i≤cap i)
    {bits tail : List Bool} (accepted : AdaptiveClassTape.execute p (guarded mark cap tree used) bits=(true,tail)) :
    ∃ asked,Path p tree bits asked tail ∧
      ∀ i,used i+(asked.map (fun e=>debit (mark i e))).sum≤cap i := by
  induction tree generalizing used bits with
  | stop b =>
    change (b,bits)=(true,tail) at accepted
    obtain ⟨flag,same⟩ := Prod.mk.inj accepted
    subst b
    subst bits
    exact ⟨[],.stop _ _,fun i=>by simpa only [List.map_nil,List.sum_nil,Nat.add_zero] using start i⟩
  | flip l r left right =>
    cases bits with
    | nil => cases accepted
    | cons b rest =>
      cases b
      · obtain ⟨asked,path,fee⟩ := left used start accepted
        exact ⟨asked,.left path,fee⟩
      · obtain ⟨asked,path,fee⟩ := right used start accepted
        exact ⟨asked,.right path,fee⟩
  | ask next ih =>
    rcases picked : p bits with ⟨val,rest⟩
    cases val with
    | none => simp [guarded,AdaptiveClassTape.execute,chain,picked,pureValue] at accepted
    | some e =>
      by_cases within : ∀ i,charge mark used e i≤cap i
      · have won : AdaptiveClassTape.execute p (guarded mark cap (next e) (charge mark used e)) rest=
          (true,tail) := by
          simpa only [guarded,AdaptiveClassTape.execute,chain,picked,Option.elim_some,ite_eq_left within] using accepted
        obtain ⟨asked,path,fee⟩ := ih e (charge mark used e) within won
        exact ⟨e::asked,.ask picked path,fun i=>by
          simpa only [charge,List.map_cons,List.sum_cons,Nat.add_assoc] using fee i⟩
      · simp [guarded,AdaptiveClassTape.execute,chain,picked,within,pureValue] at accepted

theorem fixed_eq (mark : K→E→Prop) (cap : K→ℕ) {n : ℕ} (tree : Plan E n)
    (used : K→ℕ) (data : Fin n→E) (fits : ∀ i,used i+count (mark i) data≤cap i) :
    fixed (guarded mark cap tree used) data=fixed tree data := by
  induction tree generalizing used with
  | stop => rfl
  | flip _ _ l r =>
    simp only [guarded,fixed,l used data fits,r used data fits]
  | ask next ih =>
    have room (i : K) : charge mark used (data 0) i+count (mark i) (fun j=>data j.succ)≤cap i := by
      have total := fits i
      rw [count_succ (mark i) data] at total
      simpa only [charge,Nat.add_assoc] using total
    have first : ∀ i,charge mark used (data 0) i≤cap i :=
      fun i=> (Nat.le_add_right _ _).trans (room i)
    simp only [guarded,fixed,ite_eq_left first,
      ih (data 0) (charge mark used (data 0)) (fun j=>data j.succ) room]

end CofinalQuotaGuardPlanCm

#print axioms CofinalQuotaGuardPlanCm.extract
#print axioms CofinalQuotaGuardPlanCm.fixed_eq
