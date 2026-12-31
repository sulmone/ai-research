/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GRationalNearGuard
public import Wave3GNearDebit

@[expose] public section

noncomputable section
namespace Wave3GGuardedBulk

open Real Finset Filter IntegerInputScales FiniteExpectation StrongConcentration
open FifthChildRationalGrid FifthIncoming
open scoped Classical Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000

/-- The actual retained candidates pay the signed energy with their
smooth-rational grid guard. The coefficient law is the single finite
law on that anchor's exact marked fibre. -/
theorem zero (Cgrid Cref Cdiag Cnear Cfar ε : ℝ)
    (g0 : 0≤Cgrid) (a0 : 0≤Cdiag) (n0 : 0≤Cnear) (f0 : 0≤Cfar) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀{Ω : Type} (p : Law Ω) (q y M V Q r : ℕ) [Fact q.Prime]
      (_ : 0<V) (_ : Q∈fieldPrimes M) (_ : r∈offsets M) (s : ZMod q) (_ : admissible q Q r s)
      (b : ℕ),0<b → (b:ℝ)≤B N →
      ∀ (P : Finset (ℕ×ℕ)) (d : ℕ×ℕ→ℝ) (f u : (ℕ×ℕ)→Ω→ℝ) (bad : (ℕ×ℕ)→Ω→Prop)
        (C : ℝ) (mR : ℝ),
      let j := ShortDescent.angleBins N
      let D' := D N
      let m := ∑i∈P,d i
      let ξ := exp (-(100*H N))
      P⊆childBox q y M V Q r s → 0≤mR → mR≤4*(P.card:ℝ) →
      (∀i∈range j,∀k∈range j,
        cellReference q y j M V Q i k+cellAllowance C q j M V Q i
          (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤Cgrid*mR/(j:ℝ)^2) →
      sumErrors C q y j M V Q r s≤mR^2/(j:ℝ)^4 →
      exp (ε*H N)≤m →
      (∀i∈P,exp (-H N)≤d i ∧ d i≤1) →
      (∀i∈P,∀k∈P,d i≤D'^Cref*d k) →
      (∀i∈P,∀ω∈p.support,0≤f i ω ∧ f i ω≤1) →
      (∀i∈P,∀ω∈p.support,0≤u i ω ∧ u i ω≤exp (9000*L N)*d i) →
      (∀i∈P,∀ω∈p.support,¬bad i ω → |u i ω-d i|≤(OriginalMainProxyConcentration.error N/4)*d i) →
      (∀i∈P,p.prob (bad i)≤53*exp (-OriginalMainScalarBad.rate N)) →
      (∀i∈P,p.mean (f i)≤D'^Cdiag*d i) →
      (∀i∈P,∀k∈P,i≠k → FifthChildSlopeGrid.close j i k →
        p.mean (fun ω => f i ω*f k ω)≤D'^Cnear*(d i*d k)+ξ) →
      (∀i∈P,∀k∈P,i≠k → ¬FifthChildSlopeGrid.close j i k →
        p.mean (fun ω => (f i ω-u i ω)*(f k ω-u k ω))≤D'^(-8*B N+Cfar)*(d i*d k)+ξ) →
      p.prob (fun ω => ∀i∈P,f i ω=0)≤1/D'^(6*b) := by
  let T := 208*(Cgrid+1)^2
  let Cmax := max Cdiag (Cnear+2*Cref)
  let K := 10+5*T
  have T0 : 0≤T := by dsimp only [T];positivity
  have K0 : 0≤K := by dsimp only [K];positivity
  have C0 : 0≤Cmax := a0.trans (le_max_left _ _)
  filter_upwards [Wave3GBulkBudget.numerical K Cmax Cfar ε K0 C0 f0 ep,
    Wave3GBulkEnergy.at_input,geometry,
    OriginalWeightedExcess.meshPrices 8 0 ε (by norm_num) le_rfl ep] with
    N numeric tally geo mesh
  intro Ω p q y M V Q r prime vp hQ hr s hs b bp bN P d f u bad C mR j D' m ξ
    sub mR0 mRP cell gridGood mL ref uniform fUnit uBound uNear badMass diag near far
  let thin (i : ℕ×ℕ) := P.filter (FifthChildSlopeGrid.close j i)
  let J := (j:ℝ)
  let n := (P.card:ℝ)
  let R := D'^Cref
  let A := D'^Cnear
  let F := D'^(-8*B N+Cfar)
  have D1 : 1≤D' := geo.1
  have Dp := zero_lt_one.trans_le D1
  have Hp : 0<H N := mul_pos (rpow_pos_of_pos Dp _) (zero_lt_one.trans_le geo.2.1)
  have mP : 0<m := (exp_pos _).trans_le mL
  have dP (i : ℕ×ℕ) (hi : i∈P) : 0<d i := (exp_pos _).trans_le (ref i hi).1
  have ne : P.Nonempty := by
    by_contra! z
    dsimp only [m] at mP
    rw [z,sum_empty] at mP
    exact (lt_irrefl _ mP)
  have jp : 0<j := mesh.1
  have JP : 0<J := Nat.cast_pos.mpr jp
  have nP : 0<n := Nat.cast_pos.mpr ne.card_pos
  have nM : n*exp (-H N)≤m := by
    simpa only [m,n,sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=P) (f:=fun _ => exp (-H N)) (g:=d) (fun i hi => (ref i hi).1))
  have Mn : m≤n := by
    simpa only [m,n,sum_const,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=P) (f:=d) (g:=fun _ => (1:ℝ)) (fun i hi => (ref i hi).2))
  have nTop : n≤exp (H N)*m := by
    have q := mul_le_mul_of_nonneg_left nM (exp_pos (H N)).le
    rwa [←mul_assoc,show exp (H N)*n*exp (-H N)=n by
      rw [mul_comm (exp (H N)) n,mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]] at q
  have invN : 1/n≤exp (-ε*H N) := by
    rw [show -ε*H N=-(ε*H N) by ring,exp_neg,←one_div]
    exact one_div_le_one_div_of_le (exp_pos _) (mL.trans Mn)
  have mCost : m≤exp (-ε*H N)*m^2 := by
    have h := mul_le_mul_of_nonneg_right mL mP.le
    have h' := mul_le_mul_of_nonneg_left h (exp_pos (-(ε*H N))).le
    rw [←mul_assoc,←exp_add,neg_add_cancel,exp_zero,one_mul] at h'
    simpa only [neg_mul,pow_two,mul_assoc] using h'
  have ξ0 : 0≤ξ := (exp_pos _).le
  have ξCost : ξ*n^2≤m^2*exp (-(98*H N)) := by
    have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nP.le nTop 2) ξ0
    apply u.trans_eq
    dsimp only [ξ]
    rw [mul_pow,←exp_nat_mul]
    have eq : exp (-(100*H N))*exp ((2:ℕ)*H N)=exp (-(98*H N)) := by
      rw [←exp_add]
      congr 1
      push_cast
      ring
    calc
      _ = (exp (-(100*H N))*exp ((2:ℕ)*H N))*m^2 := by ring
      _ = _ := by rw [eq,mul_comm]
  obtain ⟨cap,cap0,capAll,capProd⟩ := Wave3GNearDebit.reference_cap P d R ne (fun i hi => (dP i hi).le) uniform
  let U := min cap 1
  have U0 : 0≤U := le_min cap0 zero_le_one
  have U1 : U≤1 := min_le_right _ _
  have dU (i : ℕ×ℕ) (hi : i∈P) : d i≤U := le_min (capAll i hi) (ref i hi).2
  have UCap : U*n≤R*m :=
    (mul_le_mul_of_nonneg_right (min_le_left cap (1:ℝ)) nP.le).trans capProd
  let Γ := ∑i∈P,∑k∈P.filter (fun k => k≠i ∧ k∈thin i),p.mean (fun ω => f i ω*f k ω)
  have cnt := Wave3GRationalNearGuard.near jp vp hQ hr s hs P sub C Cgrid mR mR0 cell gridGood
  have tCap : (thinCount P thin:ℝ)≤T*(n^2/J+n) := by
    have scales := div_le_div_of_nonneg_right (pow_le_pow_left₀ mR0 mRP 2) JP.le
    have h := mul_le_mul_of_nonneg_left scales (show 0≤13*(Cgrid+1)^2 by positivity)
    have t : (thinCount P thin:ℝ)≤T*(n^2/J) := by
      apply cnt.trans
      calc
        _ = 13*(Cgrid+1)^2*(mR^2/J) := by dsimp only [J];ring
        _ ≤ _ := h
        _ = _ := by dsimp only [T,n];ring
    exact t.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right nP.le) T0)
  have nCharge := Wave3GNearDebit.aggregate p P thin d f J R U T A ξ JP U0 T0
    (rpow_nonneg Dp.le _) ξ0 ne (fun i hi => ⟨(dP i hi).le,dU i hi⟩) UCap tCap
    (fun i hi k hk ne nearK => near i hi k hk ne (mem_filter.mp nearK).2)
  change Γ+4*U^2*thinCount P thin≤_ at nCharge
  have A1 : 1≤A := one_le_rpow D1 n0
  have diag1 : 1≤D'^Cdiag := one_le_rpow D1 a0
  have dPow : D'^Cdiag≤D'^Cmax := rpow_le_rpow_of_exponent_le D1 (le_max_left _ _)
  have dPow' : A*R^2≤D'^Cmax := by
    dsimp only [A,R]
    rw [←rpow_natCast,←rpow_mul Dp.le,←rpow_add Dp]
    apply rpow_le_rpow_of_exponent_le D1
    have a : Cnear+2*Cref≤Cmax := le_max_right _ _
    push_cast
    linarith only [a]
  have diagBound : (D'^Cdiag+4*U)*m≤5*D'^Cmax*m^2*exp (-ε*H N) := by
    have cap : D'^Cdiag+4*U≤5*D'^Cmax := by linarith only [U1,dPow,diag1]
    calc
      _ ≤ (5*D'^Cmax)*m := mul_le_mul_of_nonneg_right cap mP.le
      _ ≤ (5*D'^Cmax)*(exp (-ε*H N)*m^2) :=
        mul_le_mul_of_nonneg_left mCost (by positivity)
      _ = _ := by ring
  have nearBound : Γ+4*U^2*thinCount P thin≤
      5*T*D'^Cmax*m^2*(1/J+exp (-ε*H N))+m^2*exp (-(98*H N)) := by
    have a : (A+4)*T*R^2≤5*T*D'^Cmax := by
      have cap := mul_le_mul_of_nonneg_right (show A+4≤5*A by linarith only [A1])
        (mul_nonneg T0 (sq_nonneg R))
      have w := mul_le_mul_of_nonneg_left dPow' (show 0≤5*T by positivity)
      simpa only [mul_assoc,mul_left_comm,mul_comm] using cap.trans
        ((by ring : 5*A*(T*R^2)=(5*T)*(A*R^2)).le.trans w)
    have mB := mul_le_mul_of_nonneg_right a (sq_nonneg m)
    have small : 1/J+1/n≤1/J+exp (-ε*H N) := add_le_add le_rfl invN
    have mC := mul_le_mul mB small (by positivity) (by positivity)
    exact nCharge.trans (add_le_add mC ξCost)
  have error : (D'^Cdiag+4*U)*m+Γ+4*U^2*thinCount P thin+F*m^2+ξ*n^2≤m^2/D'^(7*b) := by
    have target :
        m^2*(K*(D'^Cmax/J+D'^Cmax*exp (-ε*H N)+F+exp (-(98*H N))))≤m^2/D'^(7*b) := by
      have q := mul_le_mul_of_nonneg_left numeric (sq_nonneg m)
      apply q.trans
      have h : D'^(-7*B N)≤1/D'^(7*b) := by
        rw [←rpow_natCast,one_div,←rpow_neg Dp.le]
        apply rpow_le_rpow_of_exponent_le D1
        push_cast
        linarith only [bN]
      exact (mul_le_mul_of_nonneg_left h (sq_nonneg m)).trans_eq (by ring)
    apply le_trans _ target
    have gg : 0≤m^2*(D'^Cmax/J) := by positivity
    have hh : 0≤m^2*(D'^Cmax*exp (-ε*H N)) := by positivity
    have ii : 0≤m^2*F := by positivity
    have jj : 0≤m^2*exp (-(98*H N)) := by positivity
    have one := mul_le_mul_of_nonneg_right (show 5*T≤K by dsimp only [K];linarith only [T0]) gg
    have two := mul_le_mul_of_nonneg_right (show 5+5*T≤K by dsimp only [K];linarith only [T0]) hh
    have three := mul_le_mul_of_nonneg_right (show 1≤K by dsimp only [K];linarith only [T0]) ii
    have four := mul_le_mul_of_nonneg_right (show 2≤K by dsimp only [K];linarith only [T0]) jj
    calc
      _ ≤ 5*D'^Cmax*m^2*exp (-ε*H N)+
          (5*T*D'^Cmax*m^2*(1/J+exp (-ε*H N))+m^2*exp (-(98*H N)))+
          F*m^2+m^2*exp (-(98*H N)) := by linarith only [diagBound,nearBound,ξCost]
      _ = 5*T*(m^2*(D'^Cmax/J))+(5+5*T)*(m^2*(D'^Cmax*exp (-ε*H N)))+
          1*(m^2*F)+2*(m^2*exp (-(98*H N))) := by ring
      _ ≤ K*(m^2*(D'^Cmax/J))+K*(m^2*(D'^Cmax*exp (-ε*H N)))+
          K*(m^2*F)+K*(m^2*exp (-(98*H N))) := add_le_add (add_le_add (add_le_add one two) three) four
      _ = _ := by ring
  have F0 : 0≤F := rpow_nonneg Dp.le _
  apply tally p P thin b bp bN d f u bad (D'^Cdiag) U Γ F ξ F0 ξ0 mP
    (fun i hi => ⟨dP i hi,dU i hi⟩) fUnit uBound uNear badMass diag
    le_rfl ?_ error
  intro i hi k hk ne' notThin
  exact far i hi k hk ne' (fun u => notThin (mem_filter.mpr ⟨hk,u⟩))

end Wave3GGuardedBulk

#print axioms Wave3GGuardedBulk.zero
