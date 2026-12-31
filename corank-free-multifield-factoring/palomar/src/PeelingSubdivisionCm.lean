/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RationalPeelingPlanCm

@[expose] public section

namespace PeelingSubdivisionCm

open Coppersmith CoppersmithUnaryPeeling RationalPeelingPlanCm
noncomputable section

theorem restrict_band {B margin lo hi a u v : ℝ}
    (mp : 0 < margin) (top : hi ≤ 103/100)
    (old : PeelingStepValidAt B kappa_u eta_copp margin ⟨lo, hi, a⟩)
    (left : lo ≤ u) (width : u < v) (right : v ≤ hi) :
    PeelingStepValidAt B kappa_u eta_copp margin ⟨u, v, a⟩ := by
  obtain ⟨lp, _, base, al, ah, kp, kc, _, bulk, source, room, slope⟩ := old
  dsimp only at lp al ah bulk source slope
  have up : 0 < u := lp.trans_le left
  have ap : 0 < a := by linarith only [base, al, mp]
  have reciprocal := one_div_le_one_div_of_le
    (show 0 < 3*kappa_u*lo by positivity)
    (mul_le_mul_of_nonneg_left left (by positivity : 0 ≤ 3*kappa_u))
  have eta : eta_copp ≤ (1251:ℝ)/10000 := by
    unfold eta_copp
    linarith only [b_copp_bounds.2, a_copp_bounds.1]
  have denominator : 3*kappa_u*u ≤ (434:ℝ)/100 := by
    have first := mul_le_mul_of_nonneg_left (width.le.trans (right.trans top)) kp.le
    have second := mul_le_mul_of_nonneg_right kappa_u_bounds.2.le (by norm_num : (0:ℝ) ≤ 103/100)
    linarith only [first,second]
  have pay := one_div_le_one_div_of_le (show 0 < 3*kappa_u*u by positivity) denominator
  have source_mono : (1/kappa_u+kappa_u*(v+B)/2)/(3*a)+margin ≤
      (1/kappa_u+kappa_u*(hi+B)/2)/(3*a)+margin := by
    apply add_le_add_left
    refine div_le_div_of_nonneg_right ?_ (by positivity : 0 ≤ 3*a)
    have := mul_le_mul_of_nonneg_left (add_le_add_left right B) kp.le
    linarith only [this]
  refine mk_peelingStepValidAt up width base al ah kp kc ?_ ?_ ?_ room ?_
  · have paid : eta_copp+1/10 ≤ 1/(434/100:ℝ) := by linarith only [eta]
    linarith only [paid.trans pay]
  · linarith only [bulk,reciprocal]
  · linarith only [source_mono,source,reciprocal]
  · simp only [div_eq_mul_inv, one_mul] at reciprocal slope ⊢
    linarith only [slope,reciprocal]

private theorem concatenate {B m u v w : ℝ} {xs ys : List PeelingStepR}
    (x : PeelingChainValidAt B kappa_u eta_copp m xs u v)
    (y : PeelingChainValidAt B kappa_u eta_copp m ys v w) :
    PeelingChainValidAt B kappa_u eta_copp m (xs ++ ys) u w := by
  induction xs generalizing u with
  | nil =>
    change u = v at x
    subst u
    exact y
  | cons s xs ih =>
    exact ⟨x.1, x.2.1, ih x.2.2⟩

private theorem grid {B m : ℝ} (s : Step) (mp : 0 < m) (top : (s.upper:ℝ) ≤ 103/100)
    (old : PeelingStepValidAt B kappa_u eta_copp m s.real)
    (stride : ℚ) (pos : 0 < (stride:ℝ)) :
    ∀ (n : ℕ) (u : ℚ), (s.lower:ℝ) ≤ u → (u:ℝ) + n*stride ≤ s.upper →
      ∃ xs : List Step, PeelingChainValidAt B kappa_u eta_copp m
          (xs.map Step.real) u ((u:ℝ)+n*stride) ∧
        ∀ t ∈ xs, (t.upper:ℝ)-t.lower = stride ∧ t.anchor = s.anchor := by
  intro n
  induction n with
  | zero =>
    intro u _ _
    exact ⟨[], by simp [PeelingChainValidAt], by simp⟩
  | succ n ih =>
    intro u lower upper
    let v : ℚ := u + stride
    have hv : (v:ℝ) = (u:ℝ) + stride := by simp [v]
    have endpoint : (v:ℝ)+n*stride = (u:ℝ)+(n+1:ℕ)*stride := by
      rw [hv, Nat.cast_succ]
      ring
    have mid : (v:ℝ) ≤ (s.upper:ℝ) := by
      have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) pos.le
      linarith only [h,endpoint,upper]
    have uv : (u:ℝ)<v := by linarith only [hv,pos]
    obtain ⟨xs, chain, edges⟩ := ih v (lower.trans uv.le) (endpoint.trans_le upper)
    refine ⟨⟨u,v,s.anchor⟩::xs, ?_, ?_⟩
    · rw [←endpoint]
      exact ⟨rfl, restrict_band mp top old lower uv mid, chain⟩
    · intro t mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨by linarith only [hv], rfl⟩
      · exact edges t rest

theorem subdivide {B m : ℝ} (s : Step) (mp : 0 < m) (mc : m ≤ 1)
    (top : (s.upper:ℝ) ≤ 103/100) (old : PeelingStepValidAt B kappa_u eta_copp m s.real) :
    ∃ xs : List Step, PeelingChainValidAt B kappa_u eta_copp m (xs.map Step.real) s.lower s.upper ∧
      ∀ t ∈ xs, (t.upper:ℝ)-t.lower ≤ m/8 ∧
        (t.upper:ℝ)-t.lower+eta_copp ≤ 3/10 ∧ t.anchor = s.anchor := by
  have positive : (s.lower:ℝ) < s.upper := old.2.1
  obtain ⟨n, big⟩ := exists_nat_gt (((s.upper:ℝ)-s.lower)/(m/8))
  let count := n+1
  let stride := (s.upper-s.lower)/(count:ℚ)
  have cp : 0 < (count:ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have cast : (stride:ℝ) = ((s.upper:ℝ)-s.lower)/count := by simp [stride]
  have sp : 0 < (stride:ℝ) := by rw [cast]; exact div_pos (sub_pos.mpr positive) cp
  have small : (stride:ℝ) ≤ m/8 := by
    rw [cast, div_le_iff₀ cp]
    have bought := (div_lt_iff₀ (show 0 < m/8 by positivity)).mp big
    dsimp only [count]
    push_cast
    nlinarith only [bought,mp]
  have endpoint : (s.lower:ℝ)+count*stride = (s.upper:ℝ) := by
    rw [cast]
    field_simp [cp.ne']
    ring
  obtain ⟨xs, chain, edges⟩ := grid s mp top old stride sp count s.lower le_rfl endpoint.le
  refine ⟨xs, endpoint ▸ chain, ?_⟩
  intro t mem
  obtain ⟨hw, anchor⟩ := edges t mem
  have eta : eta_copp ≤ (1251:ℝ)/10000 := by
    unfold eta_copp
    linarith only [b_copp_bounds.2,a_copp_bounds.1]
  exact ⟨hw.trans_le small, by linarith only [hw,small,mc,eta], anchor⟩

theorem refine_chain {B m u v : ℝ} {xs : List Step} (mp : 0 < m) (mc : m ≤ 1)
    (tops : ∀ t ∈ xs, (t.upper:ℝ) ≤ 103/100)
    (chain : PeelingChainValidAt B kappa_u eta_copp m (xs.map Step.real) u v) :
    ∃ ys : List Step, PeelingChainValidAt B kappa_u eta_copp m (ys.map Step.real) u v ∧
      ∀ t ∈ ys, (t.upper:ℝ)-t.lower ≤ m/8 ∧ (t.upper:ℝ)-t.lower+eta_copp ≤ 3/10 := by
  induction xs generalizing u with
  | nil => exact ⟨[],chain,by simp⟩
  | cons s xs ih =>
    obtain ⟨start,valid,tail⟩ := chain
    obtain ⟨first, firstChain, firstEdges⟩ := subdivide s mp mc (tops s (by simp)) valid
    obtain ⟨rest, restChain, restEdges⟩ := ih (fun t ht => tops t (by simp [ht])) tail
    refine ⟨first++rest, ?_, ?_⟩
    · rw [List.map_append, ←start]
      exact concatenate firstChain restChain
    · intro t mem
      exact (List.mem_append.mp mem).elim
        (fun h => ⟨(firstEdges t h).1,(firstEdges t h).2.1⟩) (restEdges t)

end
end PeelingSubdivisionCm

#print axioms PeelingSubdivisionCm.restrict_band
#print axioms PeelingSubdivisionCm.subdivide
#print axioms PeelingSubdivisionCm.refine_chain
