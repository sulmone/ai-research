import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Replay
open Real

noncomputable def zeta (i : ℕ) : ℝ := 1 / (2 ^ i * 32)

theorem bare (i : ℕ) : 1 / √2 + 3 * zeta i ≤ 13/16 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have r : 1 / √2 ≤ (23/32 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
    nlinarith [Real.sqrt_nonneg 2, sq_nonneg (√2 - 32/23)]
  have p : (1:ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have z : zeta i ≤ 1/32 := by
    unfold zeta
    apply (div_le_iff₀ (by positivity)).2
    linarith
  linarith

private theorem logb_linear {x : ℝ} (hx : 0 < x) : logb 2 x ≤ 2*x := by
  unfold logb
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
  nlinarith [Real.log_le_sub_one_of_pos hx,
    mul_nonneg hx.le (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9])]

theorem charge {t : ℝ} (ht : 2^20 ≤ t) : 10 * logb 2 (2*t) / t ≤ 1/16 := by
  have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hr : 1024 ≤ √t := by
    apply (Real.le_sqrt (by norm_num) hp.le).2
    norm_num at ht ⊢
    exact ht
  have hs := Real.sq_sqrt hp.le
  have hl : logb 2 t = 2 * logb 2 (√t) := by
    calc logb 2 t = logb 2 (√t ^ 2) := congrArg _ hs.symm
         _ = _ := by rw [logb_pow]; norm_num
  rw [logb_mul (by norm_num) hp.ne', logb_self_eq_one (by norm_num), hl]
  apply (div_le_iff₀ hp).2
  nlinarith [logb_linear (Real.sqrt_pos.2 hp),
    mul_nonneg (sub_nonneg.mpr hr) (Real.sqrt_nonneg t)]

theorem halfMargin (i : ℕ) {t : ℝ} (ht : 2^20 ≤ t) :
    10 * logb 2 (2*t) / t < (1 - (1 / √2 + 3*zeta i))/2 :=
  by linarith [charge ht, bare i]

/-- y is the eighth root of log₂ s. D is g^4. The domain bounds come
from the integer schedule and the per-branch volume induction. -/
theorem accumulated (j : ℕ) (Q D : ℕ → ℝ) {A s t y : ℝ}
    (hA : 1 ≤ A) (hs : 0 < s) (hy : 1 ≤ y)
    (hlt : y^8 ≤ t) (htu : t ≤ 2*y^8) (hj : (j:ℝ) ≤ logb 2 (y^8))
    (hQ : ∀ i ∈ Finset.range j, Q i ≤ A*s)
    (hD : ∀ i ∈ Finset.range j, D i * t ≤ s) :
    (∑ i ∈ Finset.range j, (Q i/t + D i) * logb 2 (2*t)) ≤
      (288*(A+1)/y^2) * (s/√(y^8)) := by
  have yp : 0 < y := by linarith
  have y8 : 1 ≤ y^8 := one_le_pow₀ hy
  have tp : 0 < t := by linarith
  have lt0 : 0 ≤ logb 2 (2*t) := (logb_nonneg (by norm_num) (by linarith))
  have jl : (j:ℝ) ≤ 16*y := by
    rw [logb_pow] at hj
    norm_num at hj
    linarith [logb_linear yp]
  have lt18 : logb 2 (2*t) ≤ 18*y := by
    calc logb 2 (2*t) ≤ logb 2 ((2:ℝ)^2*y^8) :=
           logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
         _ ≤ _ := by
           rw [logb_mul (by norm_num) (by positivity : y^8 ≠ 0),
               logb_pow, logb_pow, logb_self_eq_one (by norm_num)]
           norm_num
           linarith [logb_linear yp]
  have cp : 0 ≤ (A+1)*s/y^8 := by positivity
  have term : ∀ i ∈ Finset.range j, Q i / t + D i ≤ (A+1)*s/y^8 := by
    intro i hi
    calc Q i / t + D i ≤ (A+1)*s/t := by
           apply (le_div_iff₀ tp).2
           rw [add_mul, div_mul_cancel₀ _ tp.ne']
           linarith [hQ i hi, hD i hi]
         _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hlt
  have sq : √(y^8) = y^4 := by
    rw [show y^8 = (y^4)^2 by ring, Real.sqrt_sq (by positivity)]
  calc (∑ i ∈ Finset.range j, (Q i/t + D i) * logb 2 (2*t)) ≤
        ∑ _i ∈ Finset.range j, ((A+1)*s/y^8)*(18*y) :=
         Finset.sum_le_sum fun i hi => mul_le_mul (term i hi) lt18 lt0 cp
       _ = (j:ℝ) * (((A+1)*s/y^8)*(18*y)) := by simp
       _ ≤ (16*y) * (((A+1)*s/y^8)*(18*y)) :=
         mul_le_mul_of_nonneg_right jl (by positivity)
       _ = _ := by rw [sq]; field_simp; ring

theorem epsilonThreshold {A ε y : ℝ} (hA : 1 ≤ A) (he : 0 < ε)
    (hy : 1 ≤ y) (h : (576*(A+1)/ε)^4 ≤ y^8) :
    288*(A+1)/y^2 < ε := by
  have hp : 0 < y := by linarith
  rw [show y^8 = (y^2)^4 by ring] at h
  have h' := (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 576*(A+1)/ε)
    (by positivity : 0 ≤ y^2) (by decide : (4:ℕ) ≠ 0)).mp h
  apply (div_lt_iff₀ (by positivity)).2
  have := (div_le_iff₀ he).1 h'
  linarith

theorem volumeStep (i : ℕ) {Q Q' D R A s t : ℝ}
    (hA : 1 ≤ A) (hs : 0 ≤ s) (ht : 2^20 ≤ t)
    (hQ : 0 ≤ Q) (hcap : Q ≤ A*s) (hD : 0 ≤ D)
    (hDt : D*t ≤ s) (hR : R ≤ D)
    (hstep : Q' ≤ (1/√2 + 3*zeta i)*Q + 10*((Q/t+D)*logb 2 (2*t))+R) :
    Q' ≤ A*s := by
  have tp : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hc := charge ht
  have hm := mul_le_mul_of_nonneg_right (bare i) hQ
  have hq := mul_le_mul_of_nonneg_right hc hQ
  have hd := mul_le_mul_of_nonneg_right ((div_le_iff₀ tp).1 hc) hD
  have hd' : D ≤ s/16 := by
    nlinarith [mul_nonneg hD (show 0 ≤ t-16 by linarith)]
  have ha := mul_le_mul_of_nonneg_right hA hs
  have split : 10*((Q/t+D)*logb 2 (2*t)) =
      (10*logb 2 (2*t)/t)*Q + (10*logb 2 (2*t))*D := by ring
  rw [split] at hstep
  linarith

def x : ℕ → ℕ
  | 0 => 18
  | i+1 => 2*x i + 6*i + 36

theorem schedule (i : ℕ) : x i + 6*i + 42 = 60*2^i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [x, pow_succ]; omega

theorem multiplicities (j : ℕ) :
    (∑ i ∈ Finset.range j, 3*(x i + 3*i + 18)) ≤ 3*x j := by
  induction j with
  | zero => simp [x]
  | succ i ih => rw [Finset.sum_range_succ, x]; omega

theorem depth (j : ℕ) {L : ℝ} (hadmit : 100*(x j : ℝ) ≤ L) :
    (j:ℝ) ≤ logb 2 L := by
  have lb (i : ℕ) : 2^i ≤ x i := by
    induction i with
    | zero => decide
    | succ i ih => rw [x, pow_succ]; omega
  have v : (2:ℝ)^j ≤ (x j : ℝ) := by exact_mod_cast lb j
  have u : (2:ℝ)^j ≤ L := by linarith [show 0 ≤ (x j : ℝ) by positivity]
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) u
  simpa [logb_pow, logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using h

noncomputable def chunk (s : ℝ) : ℝ := (⌈logb 2 (s+2)⌉₊ : ℕ)

theorem chunkBounds {s : ℝ} (hs : 2 ≤ s) (hL : 2 ≤ logb 2 s) :
    logb 2 s ≤ chunk s ∧ chunk s ≤ 2 * logb 2 s := by
  have sp : 0 < s := by linarith
  unfold chunk
  constructor
  · exact (logb_le_logb_of_le (by norm_num) sp (by linarith)).trans (Nat.le_ceil _)
  · have h := Nat.ceil_lt_add_one (logb_nonneg (by norm_num : (1:ℝ) < 2)
        (show 1 ≤ s+2 by linarith))
    have h' := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (by linarith : 0 < s+2) (show s+2 ≤ 2*s by linarith)
    rw [logb_mul (by norm_num) sp.ne', logb_self_eq_one (by norm_num)] at h'
    linarith

theorem paddingBudget {s t D : ℝ} (hs : (2:ℝ)^16 ≤ s) (ht : t ≤ 2*logb 2 s)
    (hD : 0 ≤ D) (hcut : D^2 ≤ s) : D*t ≤ s := by
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  let z := √(√s)
  have zpos : 0 < z := Real.sqrt_pos.2 (Real.sqrt_pos.2 sp)
  have z2 : z^2 = √s := Real.sq_sqrt (Real.sqrt_nonneg s)
  have z4 : z^4 = s := by rw [show z^4 = (z^2)^2 by ring, z2, Real.sq_sqrt sp.le]
  have hz : 16 ≤ z := by
    apply (pow_le_pow_iff_left₀ (by norm_num) zpos.le (by decide : (4:ℕ) ≠ 0)).1
    rw [z4]
    norm_num at hs ⊢
    exact hs
  have hl : logb 2 s = 4*logb 2 z := by rw [← z4, logb_pow]; norm_num
  have ts : t ≤ √s := by
    rw [hl] at ht
    nlinarith [logb_linear zpos, mul_nonneg (sub_nonneg.mpr hz) zpos.le]
  calc D*t ≤ D*√s := mul_le_mul_of_nonneg_left ts hD
       _ ≤ √s*√s := mul_le_mul_of_nonneg_right ((Real.le_sqrt hD sp.le).2 hcut)
         (Real.sqrt_nonneg s)
       _ = s := Real.mul_self_sqrt sp.le

/-- All branches satisfying the derived one-level recurrence meet the requested
epsilon bound. V i is the volume on K_i vertices, so F uses V (i+1). -/
theorem replayBranch (j : ℕ) (V D : ℕ → ℝ) {s A ε y : ℝ}
    (hs : (2:ℝ)^16 ≤ s) (hy : 1 ≤ y) (hy8 : y^8 = logb 2 s)
    (hL : 2^20 ≤ logb 2 s) (he : 0 < ε) (hA : 1 ≤ A)
    (hε : (576*(A+1)/ε)^4 ≤ logb 2 s)
    (hadmit : 100*(x j : ℝ) ≤ logb 2 s) (htop : V j ≤ A*s)
    (hv : ∀ i, 0 ≤ V i) (hd : ∀ i, 0 ≤ D i) (hcut : ∀ i < j, D i^2 ≤ s)
    (hrec : ∀ i < j, V i ≤ (1/√2 + 3*zeta i)*V (i+1) +
       10*((V (i+1)/chunk s + D i)*logb 2 (2*chunk s)) + D i) :
    (∑ i ∈ Finset.range j, (V (i+1)/chunk s + D i)*logb 2 (2*chunk s)) <
      ε * (s / √(logb 2 s)) := by
  have sp : 0 < s := lt_of_lt_of_le (by norm_num) hs
  have ⟨tl, tu⟩ := chunkBounds (by linarith : 2 ≤ s)
      (by linarith : 2 ≤ logb 2 s)
  have dt (i) (hi : i < j) := paddingBudget hs tu (hd i) (hcut i hi)
  have bound (i) (hi : i ≤ j) : V i ≤ A*s := by
    apply Nat.decreasingInduction' (P := fun k => V k ≤ A*s) _ hi htop
    intro k hk _ succ
    exact volumeStep k hA sp.le (hL.trans tl) (hv _) succ (hd _) (dt _ hk)
      le_rfl (hrec _ hk)
  rw [← hy8] at tl tu hε ⊢
  have jd := depth j hadmit
  rw [← hy8] at jd
  have sumBd := accumulated j (fun i => V (i+1)) D hA sp hy tl tu jd
    (fun i hi => bound (i+1) (Finset.mem_range.mp hi))
    (fun i hi => dt i (Finset.mem_range.mp hi))
  exact sumBd.trans_lt (mul_lt_mul_of_pos_right (epsilonThreshold hA he hy hε)
    (div_pos sp (Real.sqrt_pos.2 (pow_pos (by linarith) 8))))

#print axioms replayBranch
#print axioms halfMargin
#print axioms volumeStep
#print axioms accumulated
#print axioms epsilonThreshold
#print axioms schedule
#print axioms multiplicities
end Replay
