/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWidePositivePairCm
public import RetimedWideProxyPointCm
public import RetimedWideCompletedDebtCm
public import RetimedWideProxyVarianceCm
public import RetimedWideWeightedSquareCm

@[expose] public section

/-! The completed ordinary-hit sum minus the reached radial proxy.
The close-pair term keeps the actual smooth-reference weights. -/
noncomputable section
namespace RetimedWideResidualBudgetCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest
open AuxiliaryCompletedLaw (expectation observed)
open RetimedWideOrdinaryVarianceCm (rand)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open scoped Classical BigOperators Topology

set_option maxRecDepth 19500
set_option maxHeartbeats 8500000

theorem field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (geom : Window β W Yc)
    (cutDegree : 0<dc) (cut : 0≤K) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y Q r : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      n+2=degree d N → 0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ 2<q) →
      log (q:ℝ)≤K*H N → (∀ l : ℕ, l.Prime → l≤y → ¬l∣N) →
      ∀ F : Polynomial (ZMod 2), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : FifthIncomingPublic.BaseFamily N n M F), Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) →
      let S := AuxiliaryTaggedPoints.points q p y M V Q r s
      let f := base.form Q r
      let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
      let X := fun v : ℕ×ℕ => AuxiliaryPointDensity.radius d N q Q r v
      let density := fun v => ref (.ordinary (e:=e)) ⌊X v⌋₊ (h v)
      let proxy := fun v => observed (fun c => RetimedWideProxyPointCm.proxy d N e (h v) (X v)
        (FifthChildPointCase.value q Q r f v c))
      let refSum := ∑ v∈S,density v
      let close := ∑ p∈FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S,
        density p.1*density p.2
      let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
      let cap := exp (9000*L N)
      let diag := 8*(U*(2*(N.size:ℝ)+3)+2)+1+cap
      let near := 8*(U^2+2)+1+cap^2
      let far := (D N)^(-8*B N+800001)+(D N)^(-8*B N)
      (∀ v∈S, ∃ w∈S, v≠w) →
      expectation (Q:=Q) (r:=r) N f s (fun c =>
        (rand (Q:=Q) (r:=r) p (2^e) y M V f s c - ∑ v∈S,proxy v c)^2) ≤
          diag*refSum+near*close+far*refSum^2 := by
  let δ := degreeRate β
  have dp : 0<δ := by unfold δ degreeRate; positivity
  filter_upwards [RetimedWideProxyPointCm.point rh grh lo hi geom cutDegree cut,
    RetimedWidePositivePairCm.positivePair rh grh lo hi geom cutDegree cut,
    RetimedWideSeparatedResidualCm.far rh grh lo hi geom cutDegree cut,
    RetimedWideCompletedDebtCm.bound dp.le cut,InputDegreeScale.sizeTop.eventually_gt_atTop 0,
    IntegerInputScales.geometry] with N point positive distant missing size geo
  intro n q p y Q r d M V e deg pp tag kind qcap rough F mon irr degreeF base hQ hr s adm
    S f h X density proxy refSum close U cap diag near far companion
  let E := AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s
  let z := fun v c => FifthChildPointCase.value q Q r f v c
  let I := fun v c => (test (.ordinary (e:=e))).read (z v c)
  let A := fun v c => RetimedWideProxyPointCm.proxy δ N e (h v) (X v) (z v c)
  let R := fun v c => RetimedWideSeparatedResidualCm.residual δ N e (h v) (X v) (z v c)
  have qp : 0<q := kind.elim (fun eq => eq ▸ (by decide)) (fun pr => pr.1.pos)
  have mpos := (missing n q Q r deg qcap kind f s adm).1
  have values (v : ℕ×ℕ) (hv : v∈S) (c : Fin (n+2)→ℤ) :
      |R v c|≤1 ∧ 0≤A v c ∧ A v c≤cap*density v :=
    let h := (point n q p y Q r deg qp pp qcap hQ hr s v hv).2.2 (z v c)
    ⟨h.1,h.2.1,h.2.2.1⟩
  have weights (v : ℕ×ℕ) (_ : v∈S) : 0≤density v := refNonneg _ _ _
  have i0 (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : 0≤I v c :=
    ((test (.ordinary (e:=e))).unit (z v c)).1
  have identity (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : R v c=I v c-A v c := by
    unfold I A R RetimedWideProxyPointCm.proxy
    ring
  have law (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (diff : v≠w) :=
    positive n q p y deg pp tag kind qcap rough F mon irr degreeF base Q hQ r hr s adm v hv w hw diff
  have diagPaid (v : ℕ×ℕ) (hv : v∈S) : E (fun c => R v c*R v c)≤diag*density v := by
    obtain ⟨w,hw,diff⟩ := companion v hv
    have single := (le_abs_self (E (I v))).trans (law v hv w hw diff).2
    have per (c : Fin (n+2)→ℤ) : R v c*R v c≤I v c + cap*density v := by
      obtain ⟨unit,nonneg,ub⟩ := values v hv c
      have a := mul_le_mul_of_nonneg_left unit (abs_nonneg (R v c))
      rw [←abs_mul,mul_one] at a
      have b := (le_abs_self _).trans a
      have folded : |R v c|≤I v c+A v c := by
        rw [identity]
        simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (i0 v c),abs_of_nonneg nonneg] using
          abs_sub_le (I v c) 0 (A v c)
      exact b.trans (folded.trans (add_le_add le_rfl ub))
    have cmp := AuxiliarySquareExpansion.mono (Q:=Q) (r:=r) size f s mpos.le per
    rw [AuxiliarySquareExpansion.add] at cmp
    have const := AuxiliarySquareExpansion.constant (Q:=Q) (r:=r) size f s mpos
      (mul_nonneg (exp_pos (9000*L N)).le (weights v hv))
    exact cmp.trans ((add_le_add single const).trans_eq (by dsimp only [diag]; ring))
  have nearPaid (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S)
      (angle : FifthChildSlopeGrid.close (ShortDescent.angleBins N) v w) :
      E (fun c => R v c*R w c)≤near*(density v*density w) := by
    have observed := (le_abs_self (E (fun c => I v c*I w c))).trans (law v hv w hw angle.1).1
    have per (c : Fin (n+2)→ℤ) :
        R v c*R w c≤I v c*I w c + cap^2*(density v*density w) := by
      obtain ⟨_,v0,vU⟩ := values v hv c
      obtain ⟨_,w0,wU⟩ := values w hw c
      have both := mul_le_mul vU wU w0 (mul_nonneg (exp_pos _).le (weights v hv))
      have upper : A v c*A w c≤cap^2*(density v*density w) := both.trans_eq (by ring)
      rw [identity,identity]
      nlinarith only [upper,mul_nonneg (i0 v c) w0,mul_nonneg (i0 w c) v0]
    have cmp := AuxiliarySquareExpansion.mono (Q:=Q) (r:=r) size f s mpos.le per
    rw [AuxiliarySquareExpansion.add] at cmp
    have const := AuxiliarySquareExpansion.constant (Q:=Q) (r:=r) size f s mpos
      (mul_nonneg (sq_nonneg cap) (mul_nonneg (weights v hv) (weights w hw)))
    exact cmp.trans ((add_le_add observed const).trans_eq (by dsimp only [near]; ring))
  have farPaid (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S)
      (diff : v≠w) (angle : 1/(ShortDescent.angleBins N:ℝ)≤|(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      E (fun c => R v c*R w c)≤far*(density v*density w) := by
    have est := (distant n q p y deg pp tag kind qcap rough F mon irr degreeF base Q hQ r hr s adm
      v hv w hw diff angle).2
    exact (le_abs_self _).trans (est.trans_eq (mul_comm _ _))
  have pos : 0≤far := add_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _)
    (rpow_nonneg (zero_le_one.trans geo.1) _)
  have price := RetimedWideWeightedSquareCm.weighted (ShortDescent.angleBins N) E S R density diag near far
    (AuxiliarySquareExpansion.sum N f s) pos weights diagPaid nearPaid farPaid
  have literal (c : Fin (n+2)→ℤ) :
      rand (Q:=Q) (r:=r) p (2^e) y M V f s (some c) - ∑ v∈S,proxy v (some c) = ∑ v∈S,R v c := by
    unfold rand observed RetimedWideOrdinaryCountCm.hits
    change (∑ v∈S,I v c)-(∑ v∈S,A v c)=_
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun v _ => (identity v c).symm)
  have none :
      rand (Q:=Q) (r:=r) p (2^e) y M V f s none - ∑ v∈S,proxy v none = 0 := by
    simp only [rand,observed,proxy,Option.elim, sum_const,nsmul_zero,sub_zero]
  simpa only [expectation,literal,none,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using price

end RetimedWideResidualBudgetCm

#print axioms RetimedWideResidualBudgetCm.field
