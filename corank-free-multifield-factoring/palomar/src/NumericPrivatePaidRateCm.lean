/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NumericPrivatePaidTraceCm
public import TenScreenArrayRateCm

@[expose] public section

/-! Apply the existing paid-window rate to the actual collector bill.
The only additional work envelope is for the non-screen operations. -/
noncomputable section
namespace NumericPrivatePaidRateCm

open BitTape Filter Finset Real IntegerInputScales
open KalaiClassLaw (Reduced)
open MainPrivateScreenReports (State initial)
open ScheduledPrivateTraceCm (Visit)
open ConfigurablePrivateScreensCm (Charged)
open NumericPrivatePaidTraceCm (ScreenPaid amount localPrice)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenCenteredVisit (raw rawRate before capVisits)
open scoped Classical BigOperators

set_option maxRecDepth 28000
set_option maxHeartbeats 4500000

def atVisit {N n : ℕ} {I : Reduced N} (bill : List (Visit I × ℕ)) (length : bill.length = n)
    (t : Fin n) : Visit I × ℕ :=
  bill.get (Fin.cast length.symm t)

private theorem sum_index {α : Type} {n : ℕ} (xs : List α) (len : xs.length = n) (fee : α → ℕ) :
    (xs.map fee).sum = ∑ t : Fin n, fee (xs.get (Fin.cast len.symm t)) := by
  subst n
  change (xs.map fee).sum = ∑ t : Fin xs.length, fee (xs.get t)
  have mapped : List.ofFn (fun t : Fin xs.length => fee (xs.get t)) = xs.map fee := by
    simpa only [List.map_ofFn,Function.comp_def] using congrArg (List.map fee) (List.ofFn_get xs)
  rw [← mapped,List.sum_ofFn]

theorem raw_margin {B ζ : ℚ} (base : (19/20 : ℝ) ≤ B) (small : (ζ : ℝ) ≤ 1/4000) :
    (rawRate B ζ : ℝ) + 1/20 ≤ 2*(B : ℝ) - 1/4000 := by
  unfold rawRate
  push_cast
  linarith only [base,small]

theorem screen_rate {B ζ : ℚ} (base : (19/20 : ℝ) ≤ B) (positive : (0 : ℝ) < ζ)
    (small : (ζ : ℝ) ≤ 1/4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {I : Reduced N}
      (bill : List (Visit I × ℕ)) (length : bill.length = raw N B ζ)
      (norm : Fin (raw N B ζ) → Reduced N),
      (∀ t, (atVisit bill length t).1.row.endpoint = .ofAccepted (norm t)) →
      (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) →
      (∀ i : Fin 10, MainPrivateQuotaRun.count (fun z => z ∈ quotaForms N (before i)) norm ≤ capVisits N B ζ i) →
      ((bill.map Prod.snd).sum : ℝ) ≤ exp ((2*(B : ℝ) - 1/4000) * H N) := by
  filter_upwards [TenScreenArrayRateCm.charged_array_rate base positive,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N screened hN
  intro rh grh I bill length norm same paid visits
  let work := fun t : Fin (raw N B ζ) => (atVisit bill length t).2
  have leading (t : Fin (raw N B ζ)) : (atVisit bill length t).1.row.endpoint.a = (norm t).a :=
    congrArg PrivateCanonicalProduct.PairCode.a (same t)
  have fits (t : Fin (raw N B ζ)) : (norm t).a ≤ N := by
    rw [← leading t]
    exact (atVisit bill length t).1.fits
  have runs (t : Fin (raw N B ζ)) :
      ∃ (s : State (norm t).a) (coins : List Bool) (out : Option (State (norm t).a)) (tail : List Bool),
        Charged rh grh N (List.ofFn (TenScreenNumericCm.window N)) s coins out tail (work t) := by
    rw [← leading t]
    have mem : atVisit bill length t ∈ bill := List.get_mem _ _
    obtain ⟨coins,tail,logged⟩ := paid _ mem
    exact ⟨_,coins,_,tail,logged⟩
  have billed := screened rh grh norm fits work runs visits
  have ordered : (bill.map Prod.snd).sum = ∑ t : Fin (raw N B ζ), work t :=
    sum_index bill length Prod.snd
  rw [ordered]
  have actual : (∑ t : Fin (raw N B ζ), work t) ≤ ∑ t : Fin (raw N B ζ), (work t + 1) :=
    sum_le_sum fun _ _ => Nat.le_succ _
  have coeff : (2*(B+ζ/2 : ℚ) : ℝ) - 1/2000 ≤ 2*(B : ℝ) - 1/4000 := by
    push_cast
    linarith only [small]
  have measured : ((∑ t : Fin (raw N B ζ), (work t + 1) : ℕ) : ℝ) ≤
      exp (((2*(B+ζ/2 : ℚ) : ℝ) - 1/2000)*H N) := by
    simpa only [Nat.cast_sum] using billed
  exact (Nat.cast_le.mpr actual).trans (measured.trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right coeff hN)))

private theorem sum_le_length_mul {α : Type} (xs : List α) (fee : α → ℕ) (bound : ℕ)
    (fits : ∀ x ∈ xs,fee x ≤ bound) : (xs.map fee).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := fits x List.mem_cons_self
    have rest := ih (fun y mem => fits y (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem local_rate {B ζ : ℚ} (base : (19/20 : ℝ) ≤ B) (positive : (0 : ℝ) < ζ)
    (small : (ζ : ℝ) ≤ 1/4000) :
    ∀ᶠ N : ℕ in atTop, ∀ {I : Reduced N} (ctx : BitXCode.T) (caps : MainPrivateScreenScan.Caps)
      (bill : List (Visit I × ℕ)) (_length : bill.length = raw N B ζ) (single : ℕ),
      (∀ e ∈ bill,localPrice (raw N B ζ) ctx caps e.1 ≤ single) →
      (single : ℝ) ≤ exp ((1/100 : ℝ)*H N) →
      (((bill.map (fun e => localPrice (raw N B ζ) ctx caps e.1)).sum + 1 : ℕ) : ℝ) ≤
        exp ((2*(B : ℝ) - 1/4000)*H N) := by
  let a : ℝ := rawRate B ζ
  have hp : 0 < a := by
    dsimp [a,rawRate]
    push_cast
    linarith only [base,positive]
  have scale := (LatePrivateCutoffs.units_limit hp).eventually
    (gt_mem_nhds (show a < a + 1/100 by linarith))
  filter_upwards [scale,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (100*log 2)] with N upper Hpos space
  intro I ctx caps bill length single point subexp
  have entries : (raw N B ζ : ℝ) ≤ exp ((a+1/100)*H N) := by
    have pos : 0 < (raw N B ζ : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    exact (log_le_iff_le_exp pos).mp ((div_lt_iff₀ Hpos).mp upper).le
  have sum := sum_le_length_mul bill (fun e => localPrice (raw N B ζ) ctx caps e.1) single point
  rw [length] at sum
  have sumReal : ((bill.map (fun e => localPrice (raw N B ζ) ctx caps e.1)).sum : ℝ) ≤
      (raw N B ζ : ℝ) * (single : ℝ) := by exact_mod_cast sum
  have units : (1 : ℝ) ≤ exp ((a+1/50)*H N) := Real.one_le_exp (by positivity)
  have logroom : log 2 ≤ H N / 100 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
    (by linarith only [space])
  have margin : a+1/50+1/100 ≤ 2*(B : ℝ)-1/4000 := by
    have yes := raw_margin base small
    change a + 1/20 ≤ 2*(B : ℝ)-1/4000 at yes
    linarith only [yes]
  calc
    _ ≤ (raw N B ζ : ℝ) * (single : ℝ) + 1 := by simpa only [Nat.cast_add,Nat.cast_one] using (add_le_add sumReal (le_rfl : (1 : ℝ) ≤ 1))
    _ ≤ exp ((a+1/100)*H N) * exp ((1/100 : ℝ)*H N) + 1 :=
      add_le_add (mul_le_mul entries subexp (by positivity) (exp_pos _).le) (le_rfl : (1 : ℝ) ≤ 1)
    _ = exp ((a+1/50)*H N) + 1 := by
      rw [← exp_add]
      congr 1
      apply congrArg exp
      ring
    _ ≤ 2 * exp ((a+1/50)*H N) := by linarith only [units]
    _ = exp (log 2 + (a+1/50)*H N) := by rw [exp_add,exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := exp_le_exp.mpr (by
      have product := mul_le_mul_of_nonneg_right margin Hpos.le
      linarith only [logroom,product])

theorem collector_rate {B ζ : ℚ} (base : (19/20 : ℝ) ≤ B) (positive : (0 : ℝ) < ζ)
    (small : (ζ : ℝ) ≤ 1/4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {I : Reduced N}
      (ctx : BitXCode.T) (caps : MainPrivateScreenScan.Caps)
      (bill : List (Visit I × ℕ)) (length : bill.length = raw N B ζ)
      (norm : Fin (raw N B ζ) → Reduced N),
      (∀ t, (atVisit bill length t).1.row.endpoint = .ofAccepted (norm t)) →
      (∀ e ∈ bill, ScreenPaid rh grh e.1 e.2) →
      (∀ i : Fin 10, MainPrivateQuotaRun.count (fun z => z ∈ quotaForms N (before i)) norm ≤ capVisits N B ζ i) →
      (((bill.map (fun e => localPrice (raw N B ζ) ctx caps e.1)).sum + 1 : ℕ) : ℝ) ≤
        exp ((2*(B : ℝ) - 1/4000)*H N) →
      ((amount (raw N B ζ) ctx caps bill + 1 : ℕ) : ℝ) ≤
        exp ((2*(B : ℝ) - 1/8000)*H N) := by
  filter_upwards [screen_rate base positive small,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (8000*log 2)] with N screen space
  intro rh grh I ctx caps bill length norm same paid visits overhead
  have priced := screen rh grh bill length norm same paid visits
  have logroom : log 2 ≤ H N / 8000 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 8000)).mpr
    (by linarith only [space])
  calc
    _ = (((bill.map (fun e => localPrice (raw N B ζ) ctx caps e.1)).sum + 1 : ℕ) : ℝ) +
        ((bill.map Prod.snd).sum : ℝ) := by
      rw [NumericPrivatePaidTraceCm.amount_split]
      push_cast
      ring
    _ ≤ 2 * exp ((2*(B : ℝ) - 1/4000)*H N) := by linarith only [overhead,priced]
    _ = exp (log 2 + (2*(B : ℝ) - 1/4000)*H N) := by
      rw [exp_add,exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [logroom])

end NumericPrivatePaidRateCm

#print axioms NumericPrivatePaidRateCm.raw_margin
#print axioms NumericPrivatePaidRateCm.screen_rate
#print axioms NumericPrivatePaidRateCm.collector_rate
#print axioms NumericPrivatePaidRateCm.local_rate
