/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOctavePositiveCm
public import RetimedWideOctaveProxyCm
public import RetimedWideOctaveFarCm
public import RetimedWideCompletedDebtCm
public import RetimedWideWeightedSquareCm

@[expose] public section

/-! The completed parent-octave count minus its retimed proxy.
The close-pair term retains the actual per-point band references. -/
noncomputable section
namespace RetimedWideOctaveResidualBudgetCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest
open AuxiliaryCompletedLaw (expectation observed)
open OriginalMainCalibration (Mode)
open OriginalUniformSignedScales (levelY)
open RetimedWideGeometryCm (degreeRate)
open RetimedWideOrdinaryGeometryCm (Window)
open scoped Classical BigOperators Topology

set_option maxRecDepth 19500
set_option maxHeartbeats 8500000

theorem field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β W Yc dc K η : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (geom : Window β W Yc)
    (cutDegree : 0<dc) (cut : 0≤K) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ n q p y Q r e₀ P : ℕ,
      let d := degreeRate β
      let M := height d N
      let V := alphabet d W N
      let e := bits dc Yc N
      n+2=degree d N → 0<p → N.Coprime p → (q=1 ∨ q.Prime ∧ 2<q) →
      log (q:ℝ)≤K*H N → (∀ l : ℕ, l.Prime → l≤y → ¬l∣N) →
      (∀ l : ℕ,0<l → l≤2^e₀ → log (l:ℝ)≤K*H N ∧ log (l:ℝ)≤7*levelY e) →
      exp (η*H N)≤(P:ℝ) → ∀ lower : 2^e≤P, ∀ upper : 2*P≤2^e₀,
      ∀ F : Polynomial (ZMod 2), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : FifthIncomingPublic.BaseFamily N n M F), Q∈fieldPrimes M → r∈offsets M →
      ∀ s : ZMod q, (q=1 ∨ admissible q Q r s) →
      let S := AuxiliaryTaggedPoints.points q p y M V Q r s
      let o : Mode e₀ e 1 (by norm_num) := .octave P (fun _=>1) lower upper (fun _ _=>⟨le_rfl,le_rfl⟩)
      let f := base.form Q r
      let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
      let X := fun v : ℕ×ℕ => AuxiliaryPointDensity.radius d N q Q r v
      let density := fun v => ref o.ask ⌊X v⌋₊ (h v)
      let proxy := fun v => observed (fun c => RetimedWideOctaveProxyCm.proxy N n e (h v) (X v) o.ask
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
      let hits := observed (fun c => ∑ v∈S,(test o.ask).read (FifthChildPointCase.value q Q r f v c))
      expectation (Q:=Q) (r:=r) N f s (fun c =>
        (hits c - ∑ v∈S,proxy v c)^2) ≤
          diag*refSum+near*close+far*refSum^2 := by
  let δ := degreeRate β
  have dp : 0<δ := by unfold δ degreeRate; positivity
  filter_upwards [RetimedWideOctaveProxyCm.point rh grh lo hi geom cutDegree cut,
    RetimedWideOctavePositiveCm.positivePair rh grh lo hi geom cutDegree cut ηp,
    RetimedWideOctaveFarCm.far rh grh lo hi geom cutDegree cut ηp,
    RetimedWideCompletedDebtCm.bound dp.le cut,InputDegreeScale.sizeTop.eventually_gt_atTop 0,
    IntegerInputScales.geometry] with N point positive distant missing size geo
  intro n q p y Q r e₀ P d M V e deg pp tag kind qcap rough parents exponent lower upper F mon irr degreeF base hQ hr s adm
    S o f h X density proxy refSum close U cap diag near far companion hits
  let E := AuxiliaryFiniteTransfer.finite (Q:=Q) (r:=r) N f s
  let z := fun v c => FifthChildPointCase.value q Q r f v c
  let I := fun v c => (test o.ask).read (z v c)
  let A := fun v c => RetimedWideOctaveProxyCm.proxy N n e (h v) (X v) o.ask (z v c)
  let R := fun v c => Wave3GMainRetimedFarPair.score N n e (h v) (X v) o.ask (z v c)
  have qp : 0<q := kind.elim (fun eq => eq ▸ (by decide)) (fun pr => pr.1.pos)
  have mpos := (missing n q Q r deg qcap kind f s adm).1
  have values (v : ℕ×ℕ) (hv : v∈S) (c : Fin (n+2)→ℤ) :
      |R v c|≤1 ∧ 0≤A v c ∧ A v c≤cap*density v :=
    let h := (point n q p y Q r e₀ deg qp pp qcap hQ hr parents s v hv o).2 (z v c)
    ⟨h.1,h.2.1,h.2.2.1⟩
  have weights (v : ℕ×ℕ) (_ : v∈S) : 0≤density v := refNonneg _ _ _
  have i0 (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : 0≤I v c :=
    ((test o.ask).unit (z v c)).1
  have identity (v : ℕ×ℕ) (c : Fin (n+2)→ℤ) : R v c=I v c-A v c := by
    unfold I A R RetimedWideOctaveProxyCm.proxy
    ring
  have law (v : ℕ×ℕ) (hv : v∈S) (w : ℕ×ℕ) (hw : w∈S) (diff : v≠w) :=
    positive n q p y e₀ P deg pp tag kind qcap rough parents exponent lower upper F mon irr degreeF base Q hQ r hr s adm v hv w hw diff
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
    have est := (distant n q p y e₀ P deg pp tag kind qcap rough parents exponent lower upper F mon irr degreeF base Q hQ r hr s adm
      v hv w hw diff angle).2
    exact (le_abs_self _).trans (est.trans_eq (mul_comm _ _))
  have pos : 0≤far := add_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _)
    (rpow_nonneg (zero_le_one.trans geo.1) _)
  have price := RetimedWideWeightedSquareCm.weighted (ShortDescent.angleBins N) E S R density diag near far
    (AuxiliarySquareExpansion.sum N f s) pos weights diagPaid nearPaid farPaid
  have literal (c : Fin (n+2)→ℤ) :
      hits (some c) - ∑ v∈S,proxy v (some c) = ∑ v∈S,R v c := by
    change (∑ v∈S,I v c)-(∑ v∈S,A v c)=_
    rw [←sum_sub_distrib]
    exact sum_congr rfl (fun v _ => (identity v c).symm)
  have none :
      hits none - ∑ v∈S,proxy v none = 0 := by
    simp only [hits,observed,proxy,Option.elim, sum_const,nsmul_zero,sub_zero]
  simpa only [expectation,literal,none,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero] using price

end RetimedWideOctaveResidualBudgetCm

#print axioms RetimedWideOctaveResidualBudgetCm.field
