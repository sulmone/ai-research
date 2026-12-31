/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RetimedWideOrdinaryTwoTailCm
public import RetimedWideRationalCertificatesCm

@[expose] public section

/-! Both ordinary-count deviations at the exact reached source and
internal cutoffs, at the weighted child-recurrence seed. -/
noncomputable section
namespace RetimedWideReachedTwoTailCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open AuxiliaryPrintedScales ActualFieldDegree PhysicalPointTest
open AuxiliaryTaggedPopulation (reference)
open AuxiliaryCompletedLaw (expectation)
open RetimedWideOrdinaryVarianceCm (rand)
open OriginalMainProxyConcentration (error)
open RetimedWideGeometryCm
open FifthOwnRationalPopulation (mesh)
open scoped Classical BigOperators Topology

set_option maxRecDepth 23500
set_option maxHeartbeats 8000000

theorem source (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β ε dc : ℝ} (lo : 95/100≤β) (hi : β≤24/25) (eps : 0<ε) (epsHi : ε≤1/10000)
    (cutDegree : 0<dc) :
    ∀ᶠ N : ℕ in atTop, ∀ n p : ℕ,
      let d := degreeRate β
      let W := sourceWidth β ε
      let Yc := sourceChild β ε
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let Y := alphabet dc Yc N
      n+2=degree d N → 0<p → p≤alphabet (83/100) sourceCap N → N.Coprime p →
      (∀ l : ℕ, l.Prime → l≤y → ¬l∣N) →
      ∀ F : Polynomial (ZMod 2), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : FifthIncomingPublic.BaseFamily N n M F), ∀ Q∈fieldPrimes M, ∀ r∈offsets M,
      let s := (0:ZMod 1)
      let S := AuxiliaryTaggedPoints.points 1 p y M V Q r s
      let f := base.form Q r
      reference 1 p y M V/2≤S.card →
      RetimedWideGridProbabilityCm.bad p y (mesh N) M V Q (r,s)=0 →
      let e := bits dc Yc N
      let μ := ∑ v∈S,ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N 1 Q r v⌋₊
        (FifthSourceUnit.step Q r v).natAbs
      exp ((Yc+ε)*H N)≤μ ∧ expectation (Q:=Q) (r:=r) N f s (fun x =>
        RetimedWideOrdinaryTwoTailCm.bad μ (rand (Q:=Q) (r:=r) p Y y M V f s x))≤51*(D N)^(-7*B N) := by
  let W := sourceWidth β ε
  let Yc := sourceChild β ε
  let η := ε/8
  have ηp : 0<η := by unfold η; positivity
  have Gp : 0<Yc+ε := add_pos (bounds lo hi eps.le epsHi).2.2.2.2.2.1 eps
  have geom := RetimedWideOrdinaryGeometryCm.source lo hi eps.le epsHi
  filter_upwards [RetimedWideRationalCertificatesCm.source rh grh lo hi eps epsHi,
    RetimedWideOrdinaryTwoTailCm.field (K:=0) (G:=Yc+ε) rh grh lo hi geom cutDegree le_rfl ηp Gp] with
    N rational tail
  intro n p d W' Yc' M V y Y deg pp top tag rough F mon irr degreeF base Q hQ r hr s S f many grid e μ
  obtain ⟨half,large,_,_⟩ := rational p pp top
  exact tail n 1 p y Q r deg pp tag (Or.inl rfl)
    (by simp) rough F mon irr degreeF base hQ hr s (Or.inl rfl)
    half large many grid

theorem internal (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {β : ℚ} {ε P dc : ℝ} (lo : (95/100:ℝ)≤β) (hi : (β:ℝ)≤24/25)
    (eps : 0<ε) (epsHi : ε≤1/10000) (parent : (β:ℝ)≤P) (cutDegree : 0<dc) :
    ∀ᶠ N : ℕ in atTop, ∀ n q : ℕ, q.Prime →
      LatePrivateCutoffs.units β N<q → q≤alphabet (degreeRate β) P N →
      let d := degreeRate β
      let W := innerWidth β ε P
      let Yc := child β ε P
      let M := height d N
      let V := alphabet d W N
      let y := alphabet d rationalCap N
      let Y := alphabet dc Yc N
      n+2=degree d N → (∀ l : ℕ, l.Prime → l≤y → ¬l∣N) →
      ∀ F : Polynomial (ZMod 2), F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : FifthIncomingPublic.BaseFamily N n M F), ∀ Q∈fieldPrimes M, ∀ r∈offsets M,
      ∀ s : ZMod q, admissible q Q r s →
      let S := AuxiliaryTaggedPoints.points q 1 y M V Q r s
      let f := base.form Q r
      reference q 1 y M V/2≤S.card →
      RetimedWideGridProbabilityCm.bad 1 y (mesh N) M V Q (r,s)=0 →
      let e := bits dc Yc N
      let μ := ∑ v∈S,ref (.ordinary (e:=e)) ⌊AuxiliaryPointDensity.radius d N q Q r v⌋₊
        (FifthSourceUnit.step Q r v).natAbs
      exp (ε*H N)≤μ ∧ expectation (Q:=Q) (r:=r) N f s (fun x =>
        RetimedWideOrdinaryTwoTailCm.bad μ (rand (Q:=Q) (r:=r) 1 Y y M V f s x))≤51*(D N)^(-7*B N) := by
  let W := innerWidth β ε P
  let Yc := child β ε P
  let η := ε/8
  have ηp : 0<η := by unfold η; positivity
  have Pp : 0<P := ((by norm_num : (0:ℝ)<95/100).trans_le lo).trans_le parent
  have cut : 0≤P+η := add_nonneg Pp.le ηp.le
  have geom := RetimedWideOrdinaryGeometryCm.inner lo hi eps.le epsHi parent
  filter_upwards [RetimedWideRationalCertificatesCm.internal rh grh lo hi eps epsHi parent,
    RetimedWideOrdinaryTwoTailCm.field (G:=ε) rh grh lo hi geom cutDegree cut ηp eps] with N rational tail
  intro n q pr above top d W' Yc' M V y Y deg rough F mon irr degreeF base Q hQ r hr s adm S f many grid e μ
  obtain ⟨qLarge,qcap,half,large,_,_⟩ := rational q pr above top
  exact tail n q 1 y Q r deg (by decide) (Nat.coprime_one_right _) (Or.inr ⟨pr,qLarge⟩)
    qcap rough F mon irr degreeF base hQ hr s (Or.inr adm) half large many grid

end RetimedWideReachedTwoTailCm

#print axioms RetimedWideReachedTwoTailCm.source
#print axioms RetimedWideReachedTwoTailCm.internal
