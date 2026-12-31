/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowBulkCensusCoverageCm

public section

/-! Remove one copy of the marked parent from a complete ordinary
report. The remaining entries certify the exact divided cofactor. -/
noncomputable section
namespace BulkReportPeelCm

open BitTape BitXCode BitYCost
open BitYPrivate (factorsTree)
open FifthPrintedGateWiring (Report accepts)
open scoped Classical

set_option maxRecDepth 28000
set_option maxHeartbeats 5100000

@[expose] def remove (p : ℕ) : SmallPart.Factors → SmallPart.Factors
  | [] => []
  | (q,e)::rest =>
    if p=q then if e=1 then rest else (q,e-1)::rest
    else (q,e)::remove p rest

@[expose] def report (p : ℕ) (whole : Report) : Report := ⟨remove p whole.factors,none⟩

private theorem value {p : ℕ} (xs : SmallPart.Factors)
    (positive : ∀ x∈xs, 0<x.2) (present : ∃ e, (p,e)∈xs) :
    SmallPart.value xs = p*SmallPart.value (remove p xs) := by
  induction xs with
  | nil => obtain ⟨_,seen⟩ := present; cases seen
  | cons a rest ih =>
    obtain ⟨q,e⟩ := a
    by_cases same : p=q
    · subst q
      have ep := positive (p,e) List.mem_cons_self
      by_cases unit : e=1
      · subst e
        simp [remove,SmallPart.value]
      · have successor : e-1+1=e := by omega
        simp only [remove,ite_true,ite_eq_right unit,SmallPart.value]
        rw [←mul_assoc, mul_comm p _, ←pow_succ, successor]
    · have later : ∃ e, (p,e)∈rest := by
        obtain ⟨power,old⟩ := present
        refine ⟨power,(List.mem_cons.mp old).resolve_left ?_⟩
        intro hx
        exact same (congrArg Prod.fst hx)
      have restPositive := fun a h => positive a (List.mem_cons_of_mem _ h)
      simp only [remove,ite_eq_right same,SmallPart.value]
      rw [←mul_assoc,mul_comm p _,mul_assoc,←ih restPositive later]

private theorem legal {p : ℕ} (xs : SmallPart.Factors)
    (valid : ∀ x∈xs, x.1.Prime ∧ 0<x.2) :
    ∀ x ∈ remove p xs, x.1.Prime ∧ 0<x.2 := by
  induction xs with
  | nil => intro x h; cases h
  | cons a rest ih =>
    obtain ⟨q,e⟩ := a
    have head := valid (q,e) List.mem_cons_self
    have tail := fun x h => valid x (List.mem_cons_of_mem _ h)
    by_cases same : p=q
    · by_cases unit : e=1
      · simpa only [remove,ite_eq_left same,ite_eq_left unit] using tail
      · simp only [remove,ite_eq_left same,ite_eq_right unit]
        intro x seen
        rcases List.mem_cons.mp seen with rfl | later
        · exact ⟨head.1,by have pos := head.2; omega⟩
        · exact tail x later
    · intro x seen
      rw [remove,ite_eq_right same] at seen
      rcases List.mem_cons.mp seen with rfl | later
      · exact head
      · exact ih tail x later

private theorem divides {xs : SmallPart.Factors} (x : ℕ×ℕ) (seen : x ∈ xs) :
    x.1^x.2 ∣ SmallPart.value xs := by
  induction xs with
  | nil => cases seen
  | cons a rest ih =>
    change x.1^x.2 ∣ a.1^a.2*SmallPart.value rest
    rcases List.mem_cons.mp seen with rfl | later
    · exact Nat.dvd_mul_right _ _
    · exact (ih later).trans (Nat.dvd_mul_left _ _)

theorem complete {lo hi p n : ℕ} (prime : p.Prime) (whole : Report)
    (haveFull : accepts hi n whole.factors) (marked : ScalarPopulations.hit lo p n) :
    accepts lo (n/p) (report p whole).factors := by
  obtain ⟨pos,valid,all⟩ := haveFull
  have full : accepts hi n whole.factors := ⟨pos,valid,all⟩
  have seen : ∃ e, (p,e)∈whole.factors := by
    obtain ⟨e,present,_⟩ := NarrowBulkCensusCoverageCm.marked_from_full marked prime full
    exact ⟨e,present⟩
  have divided := value whole.factors (fun x h=> (valid x h).2.2) seen
  have quotient : SmallPart.value (report p whole).factors=n/p := by
    unfold report
    rw [←all,divided,Nat.mul_div_cancel_left _ prime.pos]
  refine ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers marked.2),?_,quotient⟩
  intro x mem
  obtain ⟨primeX,posX⟩ := legal whole.factors (fun z h=>⟨(valid z h).1,(valid z h).2.2⟩) x mem
  have power := divides x mem
  have pDiv : x.1 ∣ n/p := by
    rw [←quotient]
    exact (dvd_pow_self _ posX.ne').trans power
  exact ⟨primeX,Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp marked.2 _ primeX pDiv),posX⟩


private def samePrime : T := T.app (T.app eqCode T.arg.snd) T.arg.fst.fst.fst
private def onePower : T := T.app (T.app eqCode T.arg.fst.fst.snd) (.literal (num 1))

private def body : T :=
  let row := T.arg.fst
  let below := row.snd
  let prime := row.fst.fst
  let exponent := row.fst.snd
  let onMatch := T.branch onePower (((prime.mk (T.app predCode exponent)).mk below)) below
  .branch row (.literal .nil) (.branch samePrime (row.fst.mk (T.app .self (below.mk T.arg.snd))) onMatch)

def program : T := T.pair body .nil

@[expose] def fee (p : ℕ) : SmallPart.Factors → ℕ
  | [] => 8
  | (q,e)::rest => fee p rest+300*(p.size+q.size+e.size+1)

private theorem computed (p : ℕ) (xs : SmallPart.Factors) (ctx : T) :
    Within body (TreeIO.frame body (.pair (factorsTree xs) (num p)) ctx)
      (factorsTree (remove p xs)) (fee p xs) := by
  induction xs with
  | nil => exact (Within.arg.left.no Within.literal).mono (by simp [fee])
  | cons x xs ih =>
    obtain ⟨q,e⟩ := x
    let ρ := TreeIO.frame body (.pair (factorsTree ((q,e)::xs)) (num p)) ctx
    have z : Within .arg ρ (.pair (factorsTree ((q,e)::xs)) (num p)) 2 := Within.arg
    have key : Within T.arg.fst.fst.fst ρ (num q) 5 := z.left.left.left
    have power : Within T.arg.fst.fst.snd ρ (num e) 5 := z.left.left.right
    have equal := BitYPre.eq_apply z.right key
    have slim := min_le_left p.size q.size
    by_cases same : p=q
    · rw [decide_eq_true same] at equal
      have one := BitYPre.eq_apply power (Within.literal (y:=num 1))
      have pw := min_le_left e.size (Nat.size 1)
      by_cases unit : e=1
      · rw [decide_eq_true unit] at one
        have out : Within body ρ (factorsTree xs) _ := z.left.yes (equal.yes (one.yes z.left.right))
        rw [remove,ite_eq_left same,ite_eq_left unit]
        exact out.mono (by change _ ≤ fee p xs+300*(p.size+q.size+e.size+1); omega)
      · rw [decide_eq_false unit] at one
        have decreased := BitYPre.pred_visit power
        have out : Within body ρ (factorsTree ((q,e-1)::xs)) _ :=
          z.left.yes (equal.yes (one.no ((key.mk decreased).mk z.left.right)))
        rw [remove,ite_eq_left same,ite_eq_right unit]
        exact out.mono (by change _ ≤ fee p xs+300*(p.size+q.size+e.size+1); omega)
    · rw [decide_eq_false same] at equal
      have rest := Within.app Within.self (z.left.right.mk z.right) ih
      have out : Within body ρ (factorsTree ((q,e)::remove p xs)) _ := z.left.yes (equal.no (z.left.left.mk rest))
      rw [remove,ite_eq_right same]
      exact out.mono (by change _ ≤ fee p xs+300*(p.size+q.size+e.size+1); omega)

theorem counted (p : ℕ) (xs : SmallPart.Factors) :
    Call program (.pair (factorsTree xs) (num p)) (factorsTree (remove p xs)) (fee p xs) :=
  Call.body (computed p xs .nil)

end BulkReportPeelCm

#print axioms BulkReportPeelCm.complete

#print axioms BulkReportPeelCm.counted
