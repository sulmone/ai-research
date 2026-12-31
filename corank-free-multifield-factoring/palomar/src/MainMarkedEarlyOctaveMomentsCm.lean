/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOctaveExcessCm
public import Wave3GMainRetimedScalarTape
public import Batteries.Tactic.OpenPrivate
public import MainMarkedEarlyOctaveFarCm
public import MainMarkedEarlyOctavePositiveCm
public import MainMarkedEarlyOctaveProxyCm
import all Wave3GMainRetimedScalarTape

@[expose] public section

/-! The actual marked Main octave has its positive first moment
and its signed residual square on the original completed word. -/
noncomputable section
namespace MainMarkedEarlyOctaveMomentsCm

open Finset Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthIncomingPublic (BaseFamily)
open FifthWindowCase (topBits)
open FifthHighBoxes (E)
open FifthOwnRationalPopulation (mesh workScale)
open FifthHighBoxes (E)
open private tape dimension from Wave3GMainRetimedScalarTape
open MainRetimedMarkedReserveCm (level)
open MainRetimedCutRecurrenceCm (base)
open Wave3GPrivateTenMainInputs (degree fieldHeight width sigma sigma_pos)
open Wave3GMainRetimedSite (siteOf radius)
open Wave3GMainRetimedFarPair (score)
open OriginalSignedRootTape (finiteMean finiteMass)
open OriginalMainProxyConcentration (order error)
open MainParentChildIncidences (carrier tapeForm)
open FieldIncidences (candidates)
open PhysicalPointTest OriginalMainCalibration OriginalUniformSignedScales
open FifthChildPointCase (value)
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 9500000

theorem moments (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ} (lowB : (9508/10000:ℝ)≤B) (highB : B≤24/25)
    : ∀ᶠ N : ℕ in atTop, ∀ {n q y Q r : ℕ} [Fact q.Prime] (j P₀ : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → 2<q → q ≤ 2^e → j < 6 → base N B≤e → LatePrivateCutoffs.units B N < q →
      ∀ lo : 2^e' ≤ P₀, ∀ hi : 2*P₀ ≤ 2^e,
      V ≤ 3*M/4 → (∀ p : ℕ,p.Prime → p ≤ y → ¬p∣N) →
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (_big : 64 ≤ N.size),
      let f := family.form Q r
      let S := childBox q y M V Q r s
      let T := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let h := fun v => (FifthSourceUnit.step Q r v).natAbs
      let X := fun v => radius B N n q (h v) v
      let o : Mode e e' 1 zero_lt_one := .octave P₀ (fun _=>1) lo hi (fun _ _=>⟨le_rfl,le_rfl⟩)
      let d := fun v => ref o.ask ⌊X v⌋₊ (h v)
      let Y := fun v x => (test o.ask).read (value q Q r f v x)
      let F := fun v x => score N n e' (h v) (X v) o.ask (value q Q r f v x)
      ∀ density : ℝ, 0  ≤  density → (∀ v∈S,d v ≤ density) →
      finiteMean N.size (sigma N B) T (fun x => ∑v∈S,Y v x) ≤ 1+(D N)^(300010:ℝ)*density*S.card ∧
      (1 < S.card →
        finiteMean N.size (sigma N B) T (fun x => (∑v∈S,F v x)^2) ≤ 
          MainFibreResidualSquare.powerPrice N*density*S.card+
          MainFibreResidualSquare.powerPrice N*density^2*(FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S).card+
          MainFibreResidualSquare.residualPrice N*density^2*(S.card:ℝ)^2) := by
  filter_upwards [MainMarkedEarlyOctavePositiveCm.positivePair rh grh lowB highB,MainMarkedEarlyOctaveFarCm.far rh grh lowB highB,
    MainMarkedEarlyOctaveProxyCm.point rh grh lowB highB,OriginalMainLocalCount.scalarPrices,MainMarkedEarlyLevelCm.geometry highB,
    geometry,Dtop.eventually_ge_atTop 2,dimension] with N near far proxy price levels geo D2 dim
  intro n q y Q r prime j P₀ e e' M V deg q2 qcap j6 elo above lo hi wfit rough hQ hr s adm
    b irreducible monic bdegree family big f S T h X o d Ytest Fscore density bp' refCap
  have top := (levels j j6).2.2.2.1
  let Y := fun v x => (test o.ask).read (value q Q r f v x)
  let F := fun v x => score N n e' (h v) (X v) o.ask (value q Q r f v x)
  let A := fun v x => Y v x-F v x
  let D₀ := ∑v∈S,d v
  let p₁ := (D N)^(300010:ℝ)
  let p₂ := (D N)^(18000:ℝ)
  let p₃ := (D N)^(600010:ℝ)
  let p₀ := MainFibreResidualSquare.powerPrice N
  let η := MainFibreResidualSquare.residualPrice N
  have Dpos : 0<D N := zero_lt_one.trans_le geo.1
  have p10 : 0 ≤ p₁ := rpow_nonneg Dpos.le _
  have p20 : 0 ≤ p₂ := rpow_nonneg Dpos.le _
  have p30 : 0 ≤ p₃ := rpow_nonneg Dpos.le _
  have data (v : ℕ×ℕ) (hv : v∈S) : PointData q y M V Q r s v := pointData s hQ hr hv
  obtain ⟨_,_,_,ev,bin⟩ := family.valid Q hQ r hr
  have unit (v : ℕ×ℕ) (hv : v∈S) : IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) := by
    have parity := FifthSourceUnit.binaryParity f v (data v hv).primitive (by omega)
      (bin.symm ▸ irreducible) (bin.symm ▸ monic) (bin.symm ▸ bdegree)
    exact (FifthChildPointCase.roughUnit wfit hQ s (data v hv) f rough ev parity).neg_right
  have supports (v : ℕ×ℕ) (hv : v∈S) : 0<finiteMass N.size (sigma N B) T ∧ 0<d v ∧
      (∀ x, |F v x| ≤ 1 ∧ 0 ≤ A v x ∧ A v x ≤ exp (9000*L N)*d v) ∧
      ∀ k ≤ order N, finiteMean N.size (sigma N B) T (fun x => |A v x/d v-1|^k) ≤ 2*(error N)^k :=
    proxy j P₀ deg q2 qcap j6 elo above lo hi hQ hr s adm family (data v hv)
  have qtop := qcap.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) top)
  have lower := (tape (B:=B) dim.2 (deg.trans_le dim.1) qtop q2 f s adm (fun _=>0) (by simp)).1
  have mass : 0<finiteMass N.size (sigma N B) T :=
    (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr prime.out.pos))).trans_le lower
  have dPos (v : ℕ×ℕ) (hv : v∈S) : 0<d v := (supports v hv).2.1
  have rate : exp (9000*L N) ≤ p₂ := by
    have eq : L N=log 2+log (D N) := log_mul (by norm_num) Dpos.ne'
    have ll := (log_le_log (by norm_num : (0:ℝ)<2) D2)
    unfold p₂
    rw [rpow_def_of_pos Dpos]
    apply exp_le_exp.mpr
    linarith only [eq,ll]
  have point (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
      |F v x| ≤ 1 ∧ 0 ≤ Y v x ∧ 0 ≤ Y v x-F v x ∧ Y v x-F v x ≤ p₂*density := by
    obtain ⟨bound,p0,pCap⟩ := (supports v hv).2.2.1 x
    exact ⟨bound,((test o.ask).unit _).1,p0,pCap.trans (mul_le_mul rate (refCap v hv) (dPos v hv).le p20)⟩
  have pair (v w : ℕ×ℕ) (hv : v∈S) (hw : w∈S) (different : v≠w) :
      finiteMean N.size (sigma N B) T (fun x => Y v x*Y w x) ≤ p₃*density^2 ∧
      finiteMean N.size (sigma N B) T (Y v) ≤ p₁*density := by
    have pr := near j P₀ deg q2 qcap j6 elo above lo hi hQ hr s adm family
      (data v hv) (data w hw) (unit v hv) (unit w hw) different
    have a := (le_abs_self _).trans pr.1
    have m := (le_abs_self _).trans pr.2
    have prod : d v*d w ≤ density^2 := by
      rw [pow_two]
      exact mul_le_mul (refCap v hv) (refCap w hw) (dPos w hw).le bp'
    refine ⟨a.trans ?_,m.trans ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul price.1 prod (mul_nonneg (dPos v hv).le (dPos w hw).le) p30
    · exact mul_le_mul price.2.1 (refCap v hv) (dPos v hv).le p10
  have separated (v w : ℕ×ℕ) (hv : v∈S) (hw : w∈S) (different : v≠w)
      (angular : 1/(ShortDescent.angleBins N:ℝ)  ≤  |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      finiteMean N.size (sigma N B) T (fun x => F v x*F w x) ≤ η*density^2 := by
    have pr := far j P₀ deg q2 qcap j6 elo above lo hi hQ hr s adm family
      (data v hv) (data w hw) (unit v hv) (unit w hw) different angular
    have prod : d v*d w ≤ density^2 := by
      rw [pow_two]
      exact mul_le_mul (refCap v hv) (refCap w hw) (dPos w hw).le bp'
    exact (le_abs_self _).trans (pr.trans ((mul_le_mul_of_nonneg_right prod (rpow_nonneg Dpos.le _)).trans_eq (mul_comm _ _)))
  have two : 2*p₃ ≤ p₀ := by
    have x := mul_le_mul_of_nonneg_right D2 p30
    change 2*p₃ ≤ D N*p₃ at x
    have eq : D N*p₃=p₀ := by
      unfold p₃ p₀ MainFibreResidualSquare.powerPrice
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dpos]
      norm_num
    exact x.trans_eq eq
  have p12 : p₁+p₂ ≤ p₀ := by
    have h : p₁ ≤ p₃ := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    have k : p₂ ≤ p₃ := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [two,h,k]
  have p32 : p₃+p₂^2 ≤ p₀ := by
    have h : p₂^2 ≤ p₃ := by
      unfold p₂ p₃
      rw [pow_two,←rpow_add Dpos]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [h,two]
  have jp : 0<N.size := (by decide : 0<64).trans_le big
  have sp : 0<sigma N B := sigma_pos B big
  refine ⟨?_,?_⟩
  · by_cases small : S.card ≤ 1
    · have per (x : Fin (n+2)→ℤ) : (∑v∈S,Y v x) ≤ 1 := by
        have h := sum_le_sum (s:=S) (fun v _ => ((test o.ask).unit (value q Q r f v x)).2)
        rw [sum_const,nsmul_eq_mul,mul_one] at h
        exact h.trans (by exact_mod_cast small)
      have t := OriginalUniformBandMix.rootMeanMono sp jp T mass.le per
      rw [OriginalUniformBandMix.rootMeanConst T mass] at t
      exact t.trans (le_add_of_nonneg_right (by positivity))
    · have per (v : ℕ×ℕ) (hv : v∈S) : finiteMean N.size (sigma N B) T (Y v) ≤ p₁*density := by
        obtain ⟨w,hw,ne⟩ : ∃ w∈S,v≠w := by
          by_contra! all
          exact small (by
            have cover : S⊆{v} := fun w hw => mem_singleton.mpr (all w hw).symm
            simpa only [card_singleton] using card_le_card cover)
        exact (pair v w hv hw ne).2
      rw [OriginalUniformBandMix.rootMeanSum]
      refine (sum_le_sum per).trans ?_
      rw [sum_const,nsmul_eq_mul]
      have non : 0 ≤ (S.card:ℝ)*p₁*density := by positivity
      linarith only [non]
  · intro many
    exact MainFibreResidualSquare.squareByPositive T S Y F p₀ p₁ p₂ p₃ density η jp sp mass many bp' p20
      (rpow_nonneg Dpos.le _) p12 p32 point (fun v hv w hw ne => pair v w hv hw ne)
      (fun v hv w hw ne gap => separated v w hv hw ne gap)

end MainMarkedEarlyOctaveMomentsCm

#print axioms MainMarkedEarlyOctaveMomentsCm.moments
