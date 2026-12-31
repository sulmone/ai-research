/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveCalibratedCm
public import MainMarkedOctaveMomentsCm
public import MainMarkedOctaveExcessCm
public import MainMarkedOctaveLoadCm
public import MainMarkedRationalSecondMomentCm
public import Batteries.Tactic.OpenPrivate
import all Wave3GMainRetimedScalarTape

@[expose] public section

/-! The literal same-field octave load has its first moment and
good-address excess at the actual reciprocal parent scale. -/
noncomputable section
namespace MainMarkedOctaveFieldCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (rationalCutoff workScale mesh meshRanges timeTop)
open FifthWindowCase (topBits)
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits)
open Wave3GPrivateTenMainInputs (fieldHeight width degree sigma sigma_pos)
open MainRetimedCutRecurrenceCm (base stop)
open MainRetimedMarkedReserveCm (step)
open MainMarkedOctaveNormalizationCm (weight population)
open OriginalUniformSignedScales PhysicalPointTest OriginalMainCalibration
open FifthIncomingPublic (BaseFamily)
open OriginalSignedRootTape (finiteMean finiteMass)
open MainFibreResidualSquare (powerPrice residualPrice)
open Wave3GMainRetimedSite (radius)
open Wave3GMainRetimedFarPair (score)
open private tape dimension from Wave3GMainRetimedScalarTape
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 10000000

def scale (N q : ℕ) : ℝ := (4*AuxiliaryOuterBand.factor 1)*(D N)^(130:ℝ)/q

def levelCap (N q : ℕ) : ℝ := 3*exp (9000*L N)*scale N q

private theorem onRoot {n j σ : ℕ} (T : Set (Fin n→ℤ)) (jp : 0 < j) (sp : 0<σ)
    (mass : 0 ≤ finiteMass j σ T) (F G : (Fin n→ℤ)→ℝ) (same : ∀ x∈T,F x ≤ G x) :
    finiteMean j σ T F ≤ finiteMean j σ T G := by
  unfold finiteMean
  apply div_le_div_of_nonneg_right _ mass
  apply FifthOwnFieldCount.meanMono sp jp
  intro x
  by_cases h : x∈T
  · simpa only [Set.indicator_of_mem h] using same x h
  · simp only [Set.indicator_of_notMem h,le_refl]

theorem field (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : (9508/10000:ℝ) ≤ B) :
    ∀ᶠ N : ℕ in atTop,∀ {n q Q r : ℕ} [Fact q.Prime],∀ (e P : ℕ) (fast : Bool),
      let e' := step N B e fast
      let Y₀ := E e'
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → base N B ≤ e → stop N < e → e ≤ topBits N → e ≤ levelBits N 1 →
      4 ≤ q → LatePrivateCutoffs.units B N < q → q ≤ 2^e' → q ≤ 2^e →
      (968/1000:ℝ)*H N ≤ Y₀ → Y₀ ≤ workScale N → Y₀ ≤ log (V:ℝ) → E e ≤ workScale N →
      ∀ _lo : 2^e' ≤ P,∀ _hi : 2*P ≤ 2^e,
      V ≤ 3*M/4 → (∀ p : ℕ,p.Prime → p ≤ y → ¬p∣N) →
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (_big : 64 ≤ N.size),
      let f := family.form Q r
      let S := childBox q y M V Q r s
      let T := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let m := population N e B q
      let I := fun x => MainMarkedOctaveLoadCm.load y M V (2^e') P Q r f s
        (VectorCoefficientLaw.listed x) (weight N e e' B)
      finiteMean N.size (sigma N B) T I ≤  (1+(D N)^(300010:ℝ)*(S.card:ℝ)/m)*scale N q ∧
      (¬MainMarkedRationalSecondMomentCm.bad q y M V (mesh N) Q r s →
        finiteMean N.size (sigma N B) T (fun x => (max (I x-levelCap N q) 0)^2) ≤ 
          13*(D N)^(-7*IntegerInputScales.B N)*(scale N q)^2) := by
  have bp : 0 < (B:ℝ) := (by norm_num : (0:ℝ) < 9508/10000).trans_le blo
  filter_upwards [MainMarkedOctaveCalibratedCm.reached rh grh blo,MainMarkedOctaveMomentsCm.moments rh grh bp,
    MainMarkedOctaveProxyPointCm.point rh grh bp,MainMarkedReferenceGrowthCm.rational rh blo,
    MainFibreResidualSquare.payments,dimension,meshRanges,timeTop.eventually_ge_atTop 1000,geometry]
    with N calibrate moments proxy rational payments dim meshInfo time geo
  intro n q Q r prime e P fast e' Y₀ M V y deg elo later top initial q4 above qY qcap Ylow Yhigh YV Ehi
    lo hi wfit rough hQ hr s adm b irr mon bd family big f S T m I
  let o : Mode e e' 1 zero_lt_one := .octave P (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
  let h := fun v => (FifthSourceUnit.step Q r v).natAbs
  let X := fun v => radius B N n q (h v) v
  let F := fun v x => score N n e' (h v) (X v) o.ask (FifthChildPointCase.value q Q r f v x)
  let Y := fun v x => (test o.ask).read (FifthChildPointCase.value q Q r f v x)
  let Z := fun x=>∑v∈S,Y v x
  let P₂ := exp (9000*L N)
  let η := MainFibreResidualSquare.residualPrice N
  have qp := prime.out.pos
  have qtop := qcap.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) top)
  have q2 : 2 < q := (by decide : 2 < 4).trans_le q4
  have jp : 0 < N.size := (by decide : 0 < 64).trans_le big
  have sp := sigma_pos B big
  have mL : exp ((96/100:ℝ)*H N) ≤ m := rational e q elo top prime.out above qcap
  have m0 : 0 < m := (exp_pos _).trans_le mL
  have lower := (tape (B:=B) dim.2 (deg.trans_le dim.1) qtop q2 f s adm (fun _=>0) (by simp)).1
  have mass : 0 < finiteMass N.size (sigma N B) T := (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr qp))).trans_le lower
  obtain ⟨density,c,d0,c0,joint,refCap,weights,scaled⟩ := calibrate e P fast deg elo later top initial q4 prime.out above qY qcap
    Ylow Yhigh YV Ehi lo hi hQ hr s big
  change c*(m*density)=scale N q at scaled
  have literal (x : Fin (n+2)→ℤ) (hx : x∈T) : I x ≤ c*Z x := by
    have root : FieldIncidences.isRoot (MainParentChildIncidences.tapeForm Q r f (VectorCoefficientLaw.listed x)) q s.val := by
      unfold MainParentChildIncidences.tapeForm
      rw [PhysicalFiniteSampler.inverse]
      exact hx
    have h := MainMarkedOctaveLoadCm.envelope (y:=y) (V:=V) f (VectorCoefficientLaw.listed x) s hQ hr root lo hi
      (weight N e e' B) c c0 weights
    change _  ≤  c*MainMarkedOctaveLoadCm.count y M V Q r f s (VectorCoefficientLaw.listed x) o.ask at h
    unfold MainMarkedOctaveLoadCm.count at h
    simp_rw [PhysicalFiniteSampler.inverse] at h
    exact h
  have refCap' (v : ℕ×ℕ) (hv : v∈S) : ref o.ask ⌊X v⌋₊ (h v) ≤ density := refCap v hv
  obtain ⟨meanZ,square⟩ := moments e P fast deg q2 qcap later top Ylow Yhigh YV Ehi lo hi wfit rough hQ hr s adm
    irr mon bd family big density d0.le refCap'
  have envelope := onRoot T jp sp mass.le I (fun x=>c*Z x) literal
  rw [OriginalUniformBandMix.rootMeanScale] at envelope
  have scale0 : 0 ≤ scale N q := by rw [←scaled]; positivity
  have one : (1:ℝ) ≤ m*density := (one_le_exp (by linarith only [time] : (0:ℝ) ≤ (2/1000:ℝ)*H N)).trans joint
  have cLe : c ≤ scale N q := (le_mul_of_one_le_right c0 one).trans_eq scaled
  have meanI : finiteMean N.size (sigma N B) T I ≤ (1+(D N)^(300010:ℝ)*(S.card:ℝ)/m)*scale N q := by
    refine (envelope.trans (mul_le_mul_of_nonneg_left meanZ c0)).trans ?_
    have eq : c*(1+(D N)^(300010:ℝ)*density*S.card) = c+((D N)^(300010:ℝ)*(S.card:ℝ)/m)*(c*(m*density)) := by
      field_simp [m0.ne']
    rw [eq,scaled]
    linarith only [cLe]
  refine ⟨meanI,?_⟩
  intro good
  let R := ((S.card:ℝ))
  let J := ShortDescent.angleBins N
  have pop : m/2 ≤ R := le_of_not_gt (fun low=>good (Or.inl (Or.inl low)))
  have close : ((FifthChildSlopeGrid.pairSet J S).card:ℝ) ≤ m^2/sqrt (J:ℝ) := by
    rw [show J=mesh N from (FifthChildRationalGrid.meshEq N).symm]
    exact le_of_not_gt (fun heavy=>good (Or.inl (Or.inr heavy)))
  have upper : R ≤ 3*m := le_of_not_gt (fun tooBig=>good (Or.inr tooBig))
  have many : 1 < S.card := by
    by_contra! few
    have few' : R ≤ 1 := by
      change (S.card:ℝ) ≤ 1
      exact_mod_cast few
    have small : m ≤ 2 := by linarith only [pop,few']
    have z := mL.trans small
    have o := (le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mpr z
    linarith only [o,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have proxyBound (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) : Y v x-F v x ≤ P₂*density := by
    have data := pointData s hQ hr hv
    have w := proxy e P fast deg q2 qcap later top Ylow Yhigh YV Ehi lo hi hQ hr s adm family data
    exact ((w.2.2.1 x).2.2).trans (mul_le_mul_of_nonneg_left (refCap' v hv) (exp_pos _).le)
  have eta0 : 0 ≤ η := rpow_nonneg (zero_le_one.trans geo.1) _
  have power0 : 0 ≤ MainFibreResidualSquare.powerPrice N := rpow_nonneg (zero_le_one.trans geo.1) _
  have Jp : 0 < (J:ℝ) := by
    rw [show J=mesh N from (FifthChildRationalGrid.meshEq N).symm]
    exact Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le meshInfo.1)
  have raw := MainMarkedOctaveExcessCm.excess T S Y F jp sp mass power0 eta0 (exp_pos _).le m0 d0 Jp upper joint close
    (by simpa only [neg_mul] using payments.1) payments.2 proxyBound (square many)
  have maxEq : levelCap N q=3*P₂*(c*(m*density)) := by rw [scaled]; rfl
  have each (x : Fin (n+2)→ℤ) (hx : x∈T) : (max (I x-levelCap N q) 0)^2 ≤ 
      c^2*(max (Z x-3*P₂*(m*density)) 0)^2 := by
    have own : I x-levelCap N q ≤ c*(Z x-3*P₂*(m*density)) := by
      rw [maxEq]
      nlinarith only [literal x hx]
    have h := own.trans (mul_le_mul_of_nonneg_left (le_max_left _ (0:ℝ)) c0)
    exact (pow_le_pow_left₀ (le_max_right _ _) (max_le h (mul_nonneg c0 (le_max_right _ _))) 2).trans_eq (mul_pow _ _ _)
  have final := onRoot T jp sp mass.le _ _ each
  rw [OriginalUniformBandMix.rootMeanScale] at final
  refine (final.trans (mul_le_mul_of_nonneg_left raw (sq_nonneg c))).trans_eq ?_
  change c^2*(13*η*(m*density)^2)=13*η*(scale N q)^2
  rw [←scaled]
  ring

end MainMarkedOctaveFieldCm

#print axioms MainMarkedOctaveFieldCm.field
