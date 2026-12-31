/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkZeroTally
public import Wave3GProxyMoment

@[expose] public section

noncomputable section
namespace Wave3GBulkEnergy

open Finset Real FiniteExpectation StrongConcentration
open scoped Classical
set_option maxHeartbeats 2300000

theorem proxy_square {Ω : Type*} (p : Law Ω) (u : Ω→ℝ) {c b : ℝ}
    (cp : 0<c) (b0 : 0≤b) (b1 : b≤1) {k : ℕ} (kp : 0<k)
    (moment : p.mean (fun ω => |u ω/c-1|^(2*k))≤b^(2*k)) :
    p.mean (fun ω => (u ω)^2)≤4*c^2 := by
  let v := fun i => u i/c-1
  have second : p.mean (fun i => (v i)^2)≤b^2 := by
    apply (pow_le_pow_iff_left₀ (p.mean_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _) kp.ne').mp
    apply (p.jensen k (fun i => (v i)^2) (fun _ _ => sq_nonneg _)).trans
    simpa only [pow_mul,sq_abs,v] using moment
  have sq (i : Ω) : (u i)^2≤(2*c^2)*((v i)^2+1) := by
    have eq : u i=c*(v i+1) := by dsimp only [v];field_simp [cp.ne'];ring
    rw [eq,mul_pow]
    have a : (v i+1)^2≤2*((v i)^2+1) := by nlinarith only [sq_nonneg (v i-1)]
    exact (mul_le_mul_of_nonneg_left a (sq_nonneg c)).trans_eq (by ring)
  have top := p.mono (fun i _ => sq i)
  rw [p.mean_scale,p.mean_add,p.mean_const] at top
  have s := second.trans (by exact pow_le_one₀ b0 b1)
  nlinarith only [top,mul_le_mul_of_nonneg_left s (show 0≤2*c^2 by positivity)]

theorem residual_pair {Ω : Type*} (p : Law Ω) (f g u v : Ω→ℝ) {c d : ℝ}
    (c0 : 0≤c) (d0 : 0≤d)
    (f0 : ∀i∈p.support,0≤f i) (g0 : ∀i∈p.support,0≤g i)
    (u0 : ∀i∈p.support,0≤u i) (v0 : ∀i∈p.support,0≤v i)
    (su : p.mean (fun i => (u i)^2)≤4*c^2) (sv : p.mean (fun i => (v i)^2)≤4*d^2) :
    p.mean (fun i => (f i-u i)*(g i-v i))≤p.mean (fun i => f i*g i)+4*(c*d) := by
  have top := p.mono (f:=fun i => (f i-u i)*(g i-v i)) (g:=fun i => f i*g i+u i*v i) (by
    intro i hi
    nlinarith only [mul_nonneg (f0 i hi) (v0 i hi),mul_nonneg (g0 i hi) (u0 i hi)])
  rw [p.mean_add] at top
  have cs := (p.cs u v).trans (mul_le_mul (sqrt_le_sqrt su) (sqrt_le_sqrt sv) (sqrt_nonneg _) (sqrt_nonneg _))
  rw [sqrt_mul (by norm_num : (0:ℝ)≤4),sqrt_mul (by norm_num : (0:ℝ)≤4),
    sqrt_sq c0,sqrt_sq d0] at cs
  norm_num at cs
  linarith only [top,cs,show (2*c)*(2*d)=4*(c*d) by ring]

/-- Collect the near-pair positive smooth-score terms once before the
energy estimate. The near angles need no uniform constant. -/
theorem aggregate {α Ω : Type*} [DecidableEq α] (p : Law Ω) (P : Finset α)
    (thin : α→Finset α) (c : α→ℝ) (f u : α→Ω→ℝ) (A C Γ E ξ : ℝ)
    (E0 : 0≤E) (ξ0 : 0≤ξ)
    (reference : ∀i∈P,0≤c i ∧ c i≤C)
    (fUnit : ∀i∈P,∀ω∈p.support,0≤f i ω ∧ f i ω≤1)
    (u0 : ∀i∈P,∀ω∈p.support,0≤u i ω)
    (diag : ∀i∈P,p.mean (f i)≤A*c i)
    (proxy : ∀i∈P,p.mean (fun ω => (u i ω)^2)≤4*(c i)^2)
    (nearBudget : ∑ i∈P,∑ j∈P.filter (fun j => j≠i ∧ j∈thin i),
      p.mean (fun ω => f i ω*f j ω)≤Γ)
    (far : ∀i∈P,∀j∈P,i≠j → j∉thin i →
      p.mean (fun ω => (f i ω-u i ω)*(f j ω-u j ω))≤E*(c i*c j)+ξ) :
    p.mean (fun ω => (total P (fun i a => f i a-u i a) ω)^2)≤
      (A+4*C)*(∑i∈P,c i)+Γ+4*C^2*thinCount P thin+E*(∑i∈P,c i)^2+ξ*(P.card:ℝ)^2 := by
  let M := (A+4*C)*(∑i∈P,c i)
  let mass (i j : α) := p.mean (fun ω => f i ω*f j ω)
  let diagTerm (i j : α) := if j=i then (A+4*C)*c i else 0
  let nearTerm (i j : α) := if j≠i ∧ j∈thin i then mass i j else 0
  let proxyTerm (i j : α) := if j∈thin i then 4*C^2 else 0
  have v (i j : α) (hi : i∈P) (hj : j∈P) :
      p.mean (fun ω => (f i ω-u i ω)*(f j ω-u j ω))≤
        diagTerm i j+nearTerm i j+proxyTerm i j+E*(c i*c j)+ξ := by
    have E0' := mul_nonneg E0 (mul_nonneg (reference i hi).1 (reference j hj).1)
    have residual := residual_pair p (f i) (f j) (u i) (u j) (reference i hi).1 (reference j hj).1
      (fun ω hω => (fUnit i hi ω hω).1) (fun ω hω => (fUnit j hj ω hω).1)
      (u0 i hi) (u0 j hj) (proxy i hi) (proxy j hj)
    by_cases he : j=i
    · subst j
      have sm : mass i i≤p.mean (f i) := p.mono (fun ω hω =>
        mul_le_of_le_one_right (fUnit i hi ω hω).1 (fUnit i hi ω hω).2)
      have v := mul_le_mul_of_nonneg_right (reference i hi).2 (reference i hi).1
      have extra : 0≤proxyTerm i i := by unfold proxyTerm;split <;> positivity
      simp only [diagTerm,nearTerm,ite_true,ne_eq,not_true_eq_false,false_and,ite_false,add_zero]
      nlinarith only [residual,sm,diag i hi,v,extra,E0',ξ0]
    · by_cases near : j∈thin i
      · have v : c i*c j≤C^2 := by
          rw [pow_two]
          exact mul_le_mul (reference i hi).2 (reference j hj).2 (reference j hj).1
            ((reference i hi).1.trans (reference i hi).2)
        simp [diagTerm,nearTerm,proxyTerm,he,near]
        linarith only [residual,v,E0',ξ0]
      · simp only [diagTerm,nearTerm,proxyTerm,he,near,and_false,ite_false,zero_add,add_zero]
        exact far i hi j hj (Ne.symm he) near
  have sums := sum_le_sum (fun i hi => sum_le_sum (fun j hj => v i j hi hj))
  have dEq : ∑i∈P,∑j∈P,diagTerm i j=M := by
    calc
      _ = ∑i∈P,(A+4*C)*c i := sum_congr rfl (fun i hi => by simp [diagTerm,hi])
      _ = _ := by unfold M;rw [mul_sum]
  have nEq : ∑i∈P,∑j∈P,nearTerm i j=
      ∑i∈P,∑j∈P.filter (fun j => j≠i ∧ j∈thin i),mass i j :=
    sum_congr rfl (fun i _ => (sum_filter _ _).symm)
  have pEq : ∑i∈P,∑j∈P,proxyTerm i j=4*C^2*thinCount P thin := by
    have each (i : α) : (∑j∈P,proxyTerm i j)=4*C^2*((P.filter (·∈thin i)).card:ℝ) := by
      unfold proxyTerm
      rw [←sum_filter]
      simp only [sum_const,nsmul_eq_mul,mul_comm (4*C^2)]
    simp_rw [each,←mul_sum,thinCount,Nat.cast_sum]
  have farEq : ∑i∈P,∑j∈P,E*(c i*c j)=E*(∑i∈P,c i)^2 := by
    let m := ∑i∈P,c i
    have next (i) : ∑j∈P,E*(c i*c j)=(E*c i)*m := by
      dsimp only [m]
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp_rw [next]
    rw [←sum_mul,←mul_sum]
    change E*m*m=E*m^2
    ring
  have ξEq : ∑_∈P,∑_∈P,ξ=ξ*(P.card:ℝ)^2 := by
    simp only [sum_const,nsmul_eq_mul]
    ring
  have energy : p.mean (fun ω => (total P (fun i a => f i a-u i a) ω)^2)=
      ∑i∈P,∑j∈P,p.mean (fun ω => (f i ω-u i ω)*(f j ω-u j ω)) := by
    unfold total
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [p.mean_sum]
    exact sum_congr rfl (fun i _ => p.mean_sum _ _)
  rw [energy]
  simp_rw [sum_add_distrib] at sums
  rw [dEq,nEq,pEq,farEq,ξEq] at sums
  linarith only [sums,nearBudget]

/-- Full finite-law bulk aggregation at the printed input scale. The
only remaining premises are the actual site bounds and the explicit
positive, near and far budgets on their common ancestor fibre. -/
theorem at_input : ∀ᶠ N : ℕ in Filter.atTop,
    ∀ {α Ω : Type} [DecidableEq α] (p : Law Ω) (P : Finset α) (thin : α→Finset α)
    (b : ℕ), 0<b → (b:ℝ)≤IntegerInputScales.B N →
    ∀ (c : α→ℝ) (f u : α→Ω→ℝ) (bad : α→Ω→Prop) (A C Γ E ξ : ℝ),
    let d := IntegerInputScales.D N
    let m := ∑i∈P,c i
    0≤E → 0≤ξ → 0<m → (∀i∈P,0<c i ∧ c i≤C) →
    (∀i∈P,∀ω∈p.support,0≤f i ω ∧ f i ω≤1) →
    (∀i∈P,∀ω∈p.support,0≤u i ω ∧ u i ω≤exp (9000*IntegerInputScales.L N)*c i) →
    (∀i∈P,∀ω∈p.support,¬bad i ω → |u i ω-c i|≤(OriginalMainProxyConcentration.error N/4)*c i) →
    (∀i∈P,p.prob (bad i)≤53*exp (-OriginalMainScalarBad.rate N)) →
    (∀i∈P,p.mean (f i)≤A*c i) →
    (∑ i∈P,∑ j∈P.filter (fun j => j≠i ∧ j∈thin i),p.mean (fun ω => f i ω*f j ω)≤Γ) →
    (∀i∈P,∀j∈P,i≠j → j∉thin i →
      p.mean (fun ω => (f i ω-u i ω)*(f j ω-u j ω))≤E*(c i*c j)+ξ) →
    (A+4*C)*m+Γ+4*C^2*thinCount P thin+E*m^2+ξ*(P.card:ℝ)^2≤m^2/d^(7*b) →
    p.prob (fun ω => ∀i∈P,f i ω=0)≤1/d^(6*b) := by
  filter_upwards [Wave3GProxyMoment.centered,IntegerInputScales.Dtop.eventually_ge_atTop ((8:ℝ)^8)]
    with N moment d8
  intro α Ω eq p P thin b bp bN c f u bad A C Γ E ξ d m E0 ξ0 mp ref fUnit uBound near badMass diag
    nearBudget far budget
  let q := d^(1/8:ℝ)
  have dp : 0<d := (by norm_num : (0:ℝ)<8^8).trans_le d8
  have q8 : 8≤q := by
    have h := rpow_le_rpow (by positivity : (0:ℝ)≤8^8) d8 (by norm_num : (0:ℝ)≤1/8)
    rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤8),show (8:ℕ)*(1/8:ℝ)=1 by norm_num,rpow_one] at h
    exact h
  have qPow : q^8=d := by
    dsimp only [q]
    rw [←rpow_natCast,←rpow_mul dp.le,show (1/8:ℝ)*(8:ℕ)=1 by norm_num,rpow_one]
  have order : 1000*b≤OriginalMainProxyConcentration.order N := by
    have h := Nat.ceil_mono (mul_le_mul_of_nonneg_left bN (by norm_num : (0:ℝ)≤1000))
    have cast : (1000:ℝ)*b=((1000*b:ℕ):ℝ) := by push_cast; rfl
    rwa [cast,Nat.ceil_natCast] at h
  have one (i : α) (hi : i∈P) :
      p.mean (fun ω => |u i ω/c i-1|^(1000*b))≤(1/q^2)^(1000*b) := by
    rw [←Wave3GProxyMoment.scale dp]
    have cp := (ref i hi).1
    apply moment p (bad i) (fun ω => u i ω/c i) (1000*b) (by positivity) order _ _ (badMass i hi)
    · intro ω hω h
      rw [show u i ω/c i-1=(u i ω-c i)/c i by field_simp [cp.ne'],abs_div,abs_of_pos cp]
      exact (div_le_iff₀ cp).mpr (near i hi ω hω h)
    · intro ω hω
      exact ⟨div_nonneg (uBound i hi ω hω).1 cp.le,(div_le_iff₀ cp).mpr (uBound i hi ω hω).2⟩
  have proxy (i : α) (hi : i∈P) : p.mean (fun ω => (u i ω)^2)≤4*(c i)^2 := by
    have qa : 0<q := by linarith only [q8]
    have q1 : 1≤q^2 := one_le_pow₀ (by linarith only [q8])
    have err : 1/q^2≤1 := (div_le_iff₀ (sq_pos_of_pos qa)).mpr (by simpa only [one_mul] using q1)
    apply proxy_square p (u i) (ref i hi).1 (one_div_nonneg.mpr (sq_nonneg _)) err
      (show 0<500*b by positivity)
    simpa only [show 2*(500*b)=1000*b by omega] using one i hi
  have full := aggregate p P thin c f u A C Γ E ξ E0 ξ0
    (fun i hi => ⟨(ref i hi).1.le,(ref i hi).2⟩) fUnit (fun i hi ω hω => (uBound i hi ω hω).1)
    diag proxy nearBudget far
  rw [←qPow] at budget
  rw [←pow_mul,show 8*(7*b)=56*b by omega] at budget
  have zero := Wave3GBulkZeroTally.zero p P c f u q q8 b bp (fun i hi => (ref i hi).1)
    mp one (full.trans budget)
  rwa [qPow] at zero

end Wave3GBulkEnergy

#print axioms Wave3GBulkEnergy.proxy_square
#print axioms Wave3GBulkEnergy.aggregate
#print axioms Wave3GBulkEnergy.at_input
