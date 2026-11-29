import Cover12
import Cover13
namespace ChainExclusion
open Ledger Cover

-- Equation (17) with slacks and the degree constraints relaxed.
inductive Reach (c b : ℝ) : ℝ → Prop
  | one : Reach c b 1
  | step {u v} : Reach c b u → 1 ≤ v →
      v ≤ (9*b*(c-b)^2/2)*(u/(1+u))-(c-b)/b → Reach c b v

def Feasible (c b : ℝ) : Prop :=
  0 < b ∧ 0 ≤ c-b ∧ ∃ u t, Reach c b u ∧ 0 < t ∧
    t^2 ≤ 2*b*(c-b)-(2/3)*Real.sqrt (2*c*(1+1/u)) ∧
    2/(9*t^2)+2*Real.sqrt 2*t/3 ≤ c-b

private theorem reachOne {c b u} (h : Reach c b u) : 1 ≤ u := by
  cases h with
  | one => rfl
  | step _ hv _ => exact hv

private theorem invariant {c b l r U u : ℝ} (hl : 0 < l) (hb : l ≤ b)
    (hr : b ≤ r) (hc : r < c) (hU : 1 ≤ U)
    (step : 9*r*(c-l)^2/2*(U/(1+U))-(c-r)/r ≤ U) (h : Reach c b u) : u ≤ U := by
  induction h with
  | one => exact hU
  | @step u v reach _ hv ih =>
    have hu := reachOne reach
    have posb : 0 < b := lt_of_lt_of_le hl hb
    have posr : 0 < r := lt_of_lt_of_le posb hr
    have j : 0 ≤ c-b := by linarith
    have a : 9*b*(c-b)^2/2 ≤ 9*r*(c-l)^2/2 := by gcongr
    have d : (c-r)/r ≤ (c-b)/b := by
      apply (div_le_div_iff₀ posr posb).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ c by linarith)]
    have ratio : u/(1+u) ≤ U/(1+U) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      linarith
    refine hv.trans (le_trans (sub_le_sub ?_ d) step)
    exact mul_le_mul a ratio (by positivity) (by positivity)

private theorem tangent_le (a p t : ℝ) (ha : 0 < a) (ht : 0 < t) (hp : p ≤ Real.sqrt 2) :
    2/(9*a^2)+2*p*a/3+(2*p/3-4/(9*a^3))*(t-a) ≤ 2/(9*t^2)+2*Real.sqrt 2*t/3 := by
  have identity : 2/(9*t^2) - (2/(9*a^2)-4*(t-a)/(9*a^3)) =
      2*(a-t)^2*(a+2*t)/(9*a^3*t^2) := by field_simp; ring
  have surplus : 0 ≤ 2*(a-t)^2*(a+2*t)/(9*a^3*t^2) := by positivity
  have lin := mul_le_mul_of_nonneg_right hp ht.le
  calc
    _ = (2/(9*a^2)-4*(t-a)/(9*a^3)) + 2*p*t/3 := by ring
    _ ≤ _ := by linarith only [identity, surplus, lin]

private theorem cell_reject {c l r : Q} {w : ChainRoots} {b : ℝ} (hlb : l ≤ b)
    (hbr : b ≤ r) (cert : chainTest c l r w = true) : ¬ Feasible c b := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp cert).2
  change closedStep c l r w at h
  let U := cutoff c l r w
  rcases h with ⟨lpos, _, rc, uone, step, wnon, wbound, bad⟩
  have ls : 0 < (l:ℝ) := by exact_mod_cast lpos
  have rc' : (r:ℝ) < c := by exact_mod_cast rc
  have uone' : 1 ≤ (U:ℝ) := by exact_mod_cast uone
  have step' : 9*(r:ℝ)*((c:ℝ)-l)^2/2*((U:ℝ)/(1+U))-((c:ℝ)-r)/r ≤ U := by exact_mod_cast step
  rintro ⟨_, j, u, t, reach, ht, height, privateCost⟩
  have hu := reachOne reach
  have bound := invariant ls hlb hbr rc' uone' step' reach
  have ratio : 1/(U:ℝ) ≤ 1/u := one_div_le_one_div_of_le (by linarith) bound
  have wb : (w.radLo:ℝ)^2 ≤ 2*(c:ℝ)*(1+1/U) := by exact_mod_cast wbound
  have rad : (w.radLo:ℝ) ≤ Real.sqrt (2*c*(1+1/u)) := by
    apply Real.le_sqrt_of_sq_le
    refine wb.trans ?_
    gcongr; linarith
  have prod : b*((c:ℝ)-b) ≤ r*((c:ℝ)-l) := by gcongr; linarith
  have hceil : t^2 ≤ 2*(r:ℝ)*(c-l)-2*w.radLo/3 := by linarith
  rcases bad with neg | ⟨pos, width, tangentHigh⟩
  · have : 2*(r:ℝ)*(c-l)-2*w.radLo/3 ≤ 0 := by exact_mod_cast neg
    nlinarith [sq_pos_of_pos ht]
  · have wx : 0 ≤ (w.widthHi:ℝ) := by exact_mod_cast pos
    have wupper : 2*(r:ℝ)*(c-l)-2*w.radLo/3 ≤ (w.widthHi:ℝ)^2 := by exact_mod_cast width
    have upper : t ≤ (w.widthHi:ℝ) := by nlinarith [sq_nonneg (t-w.widthHi)]
    have pr : (price:ℝ) ≤ Real.sqrt 2 := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast tangentGuards.2.1
    have sl : 2*(price:ℝ)/3-4/(9*(anchor:ℝ)^3) < 0 := by exact_mod_cast tangentGuards.2.2.2
    have tl := tangent_le (anchor:ℝ) price t (by norm_num [anchor]) ht pr
    have monotone := mul_le_mul_of_nonpos_left (sub_le_sub_right upper (anchor:ℝ)) sl.le
    have gc : (c:ℝ)-l < 2/(9*(anchor:ℝ)^2)+2*price*anchor/3+
        (2*(price:ℝ)/3-4/(9*(anchor:ℝ)^3))*(w.widthHi-anchor) := by
      unfold tangent slope at tangentHigh
      exact_mod_cast tangentHigh
    linarith

theorem reject_cover {c l r : Q} (hc : Covered (chainTest c) l r) {b : ℝ}
    (h₁ : l ≤ b) (h₂ : b ≤ r) : ¬ Feasible c b := by
  obtain ⟨_, _, _, ha, hb, hg⟩ := hc b h₁ h₂
  exact cell_reject ha hb hg

private theorem outside {c : Q} (guard : 0 < c ∧ (c/2)^2 < 8*c/9) {b : ℝ}
    (hf : Feasible c b) : 1/4 ≤ b ∧ b ≤ (c:ℝ)-1 := by
  obtain ⟨bp, j, u,t,reach,ht,height,priv⟩ := hf
  have hu := reachOne reach
  have cp : 0 < (c:ℝ) := by exact_mod_cast guard.1
  have p : (7/5:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have tan := tangent_le (4/5) (7/5) t (by norm_num) ht p
  norm_num at tan
  constructor
  · by_contra! small
    have cc : ((c:ℝ)/2)^2 < 8*c/9 := by exact_mod_cast guard.2
    have radical := Real.sq_sqrt (show 0 ≤ 2*(c:ℝ)*(1+1/u) by positivity)
    have rad := Real.sqrt_nonneg (2*(c:ℝ)*(1+1/u))
    have sufficient : (c:ℝ)/2 < (2/3)*Real.sqrt (2*c*(1+1/u)) := by
      nlinarith [show 0 ≤ (c:ℝ)*(1/u) by positivity, sq_nonneg ((c:ℝ)/2-(2/3)*Real.sqrt (2*c*(1+1/u)))]
    nlinarith [mul_pos (sub_pos.mpr small) cp, sq_nonneg b, sq_nonneg t]
  · linarith

theorem round12Exclusion (b : ℝ) : ¬ Feasible ((201789/100000 : Q) : ℝ) b := by
  intro h
  obtain ⟨l,r⟩ := outside (c:=201789/100000) (by decide +kernel) h
  exact reject_cover (b:=b) Cover12.finiteCover1 (by push_cast at *; linarith) (by push_cast at *; linarith) h

theorem round13Exterior (b : ℝ) (h : Feasible ((20179/10000 : Q) : ℝ) b) : 825/1000 < b ∧ b < 833/1000 := by
  obtain ⟨l,r⟩ := outside (c:=20179/10000) (by decide +kernel) h
  constructor
  · by_contra! bad
    exact reject_cover (b:=b) Cover13.finiteCover1 (by push_cast at *; linarith) (by push_cast at *; linarith) h
  · by_contra! bad
    exact reject_cover (b:=b) Cover13.finiteCover2 (by push_cast at *; linarith) (by push_cast at *; linarith) h

#print axioms reachOne
#print axioms invariant
#print axioms tangent_le
#print axioms cell_reject
#print axioms reject_cover
#print axioms outside
#print axioms round12Exclusion
#print axioms round13Exterior
end ChainExclusion
