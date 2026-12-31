/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedOrdinaryCenterCm
public import MainMarkedEarlyOrdinaryFarCm
public import MainMarkedEarlyOrdinaryPositiveCm
public import MainMarkedEarlyOrdinaryProxyCm

@[expose] public section

/-! Bound the actual ordinary Main conditional mean against
the sum of the tested scalar references on the same resident field. -/
noncomputable section
namespace MainMarkedEarlyOrdinaryCentreTailCm

open Finset Filter Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthIncomingPublic (BaseFamily)
open FifthWindowCase (topBits)
open FifthHighBoxes (E)
open FifthOwnRationalPopulation (mesh workScale)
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

theorem center (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ} (lowB : (9508/10000:ℝ)≤B) (highB : B≤24/25)
    (C : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ {n q y Q r : ℕ} [Fact q.Prime] (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      let V := width N B e
      n+2=degree N → 2<q → q≤2^e → j < 6 → base N B≤e → LatePrivateCutoffs.units B N < q →
      V≤3*M/4 → (∀ p : ℕ,p.Prime → p≤y → ¬p∣N) →
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, admissible q Q r s →
      ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64≤N.size),
      let f := family.form Q r
      let S := childBox q y M V Q r s
      let T := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      let L₀ := Wave3GMainTerminalTape.tape B N big T
      let h := fun v => (FifthSourceUnit.step Q r v).natAbs
      let X := fun v => radius B N n q (h v) v
      let o : Mode e e' 1 zero_lt_one := .ordinary
      let d := fun v => ref o.ask ⌊X v⌋₊ (h v)
      let m := childReference q y M V
      let μ := finiteMean N.size (sigma N B) T (MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) f s)
      ∀ density : ℝ, 0 < density → 1 < S.card → 0 < m →
      m/2≤(S.card:ℝ) → exp ((2/1000:ℝ)*H N) ≤ m*density →
      ((FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S).card:ℝ) ≤ m^2/sqrt (ShortDescent.angleBins N:ℝ) →
      (S.card:ℝ)*density≤C*(∑v∈S,d v) → (∀ v∈S,d v≤density) →
      ((15/16:ℝ)*(∑v∈S,d v) ≤ μ ∧ μ ≤ (17/16:ℝ)*(∑v∈S,d v)) ∧
      L₀.prob (fun xs => μ/2 < |((candidates (tapeForm Q r f xs) (carrier y M V Q r) (2^e') q s.val).card:ℝ)-μ|)≤
        (D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [MainMarkedEarlyOrdinaryPositiveCm.positivePair rh grh lowB highB,
    MainMarkedEarlyOrdinaryFarCm.far rh grh lowB highB,MainMarkedEarlyOrdinaryProxyCm.point rh grh lowB highB,
    MainMarkedConditionalCountCm.tail C,OriginalMainLocalCount.scalarPrices,MainFibreConditionalTail.prices C,
    MainFibreResidualSquare.payments,geometry,Dtop.eventually_ge_atTop 2] with N near far proxy conditional price orderPrice payments geo D2
  intro n q y Q r prime j e e' M V deg q2 qcap j6 elo above wfit rough hQ hr s adm
    b irreducible monic bdegree family big f S T L₀ h X o d m μ density bp' many mp pop low close compare refCap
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
  have p10 : 0≤p₁ := rpow_nonneg Dpos.le _
  have p20 : 0≤p₂ := rpow_nonneg Dpos.le _
  have p30 : 0≤p₃ := rpow_nonneg Dpos.le _
  have data (v : ℕ×ℕ) (hv : v∈S) : PointData q y M V Q r s v := pointData s hQ hr hv
  obtain ⟨_,_,_,ev,bin⟩ := family.valid Q hQ r hr
  have unit (v : ℕ×ℕ) (hv : v∈S) : IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) := by
    have parity := FifthSourceUnit.binaryParity f v (data v hv).primitive (by omega)
      (bin.symm ▸ irreducible) (bin.symm ▸ monic) (bin.symm ▸ bdegree)
    exact (FifthChildPointCase.roughUnit wfit hQ s (data v hv) f rough ev parity).neg_right
  have supports (v : ℕ×ℕ) (hv : v∈S) : 0<finiteMass N.size (sigma N B) T ∧ 0<d v ∧
      (∀ x, |F v x|≤1 ∧ 0≤A v x ∧ A v x≤exp (9000*L N)*d v) ∧
      ∀ k≤order N, finiteMean N.size (sigma N B) T (fun x => |A v x/d v-1|^k)≤2*(error N)^k :=
    proxy j deg q2 qcap j6 elo above hQ hr s adm family (data v hv)
  have occupied : S.Nonempty := card_pos.mp (zero_lt_one.trans many)
  have first := occupied
  obtain ⟨v₀,hv₀⟩ := first
  have mass := (supports v₀ hv₀).1
  have dPos (v : ℕ×ℕ) (hv : v∈S) : 0<d v := (supports v hv).2.1
  have sumPos : 0<D₀ := sum_pos dPos occupied
  have rate : exp (9000*L N)≤p₂ := by
    have eq : L N=log 2+log (D N) := log_mul (by norm_num) Dpos.ne'
    have ll := (log_le_log (by norm_num : (0:ℝ)<2) D2)
    unfold p₂
    rw [rpow_def_of_pos Dpos]
    apply exp_le_exp.mpr
    linarith only [eq,ll]
  have point (v : ℕ×ℕ) (hv : v∈S) (x : Fin (n+2)→ℤ) :
      |F v x|≤1 ∧ 0≤Y v x ∧ 0≤Y v x-F v x ∧ Y v x-F v x≤p₂*density := by
    obtain ⟨bound,p0,pCap⟩ := (supports v hv).2.2.1 x
    exact ⟨bound,((test o.ask).unit _).1,p0,pCap.trans (mul_le_mul rate (refCap v hv) (dPos v hv).le p20)⟩
  have pair (v w : ℕ×ℕ) (hv : v∈S) (hw : w∈S) (different : v≠w) :
      finiteMean N.size (sigma N B) T (fun x => Y v x*Y w x)≤p₃*density^2 ∧
      finiteMean N.size (sigma N B) T (Y v)≤p₁*density := by
    have pr := near j deg q2 qcap j6 elo above hQ hr s adm family
      (data v hv) (data w hw) (unit v hv) (unit w hw) different
    have a := (le_abs_self _).trans pr.1
    have m := (le_abs_self _).trans pr.2
    have prod : d v*d w≤density^2 := by
      rw [pow_two]
      exact mul_le_mul (refCap v hv) (refCap w hw) (dPos w hw).le bp'.le
    refine ⟨a.trans ?_,m.trans ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul price.1 prod (mul_nonneg (dPos v hv).le (dPos w hw).le) p30
    · exact mul_le_mul price.2.1 (refCap v hv) (dPos v hv).le p10
  have separated (v w : ℕ×ℕ) (hv : v∈S) (hw : w∈S) (different : v≠w)
      (angular : 1/(ShortDescent.angleBins N:ℝ) ≤ |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      finiteMean N.size (sigma N B) T (fun x => F v x*F w x)≤η*density^2 := by
    have pr := far j deg q2 qcap j6 elo above hQ hr s adm family
      (data v hv) (data w hw) (unit v hv) (unit w hw) different angular
    have prod : d v*d w≤density^2 := by
      rw [pow_two]
      exact mul_le_mul (refCap v hv) (refCap w hw) (dPos w hw).le bp'.le
    exact (le_abs_self _).trans (pr.trans ((mul_le_mul_of_nonneg_right prod (rpow_nonneg Dpos.le _)).trans_eq (mul_comm _ _)))
  have two : 2*p₃≤p₀ := by
    have x := mul_le_mul_of_nonneg_right D2 p30
    change 2*p₃≤D N*p₃ at x
    have eq : D N*p₃=p₀ := by
      unfold p₃ p₀ MainFibreResidualSquare.powerPrice
      nth_rw 1 [←rpow_one (D N)]
      rw [←rpow_add Dpos]
      norm_num
    exact x.trans_eq eq
  have p12 : p₁+p₂≤p₀ := by
    have h : p₁≤p₃ := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    have k : p₂≤p₃ := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [two,h,k]
  have p32 : p₃+p₂^2≤p₀ := by
    have h : p₂^2≤p₃ := by
      unfold p₂ p₃
      rw [pow_two,←rpow_add Dpos]
      exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
    linarith only [h,two]
  have proxyPower (k : ℕ) (bound : k≤order N) :
      finiteMean N.size (sigma N B) T (fun x => |(∑ v∈S,A v x)/D₀-1|^k)≤2*(error N)^k :=
    OriginalMainProxyConcentration.jensen T ((by decide : 0<64).trans_le big) (sigma_pos B big) S d A k _
      mass.le dPos occupied (fun v hv => (supports v hv).2.2.2 k bound)
  have avgEq (x : Fin (n+2)→ℤ) :
      (∑ v∈S,A v x)=MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) f s x-
        ∑ v∈S,F v x := by
    unfold A Y MainMarkedCountTailCm.count
    rw [sum_sub_distrib]
    rfl
  have proxy1 := proxyPower 1 orderPrice.1
  simp only [avgEq,pow_one] at proxy1
  let Z := MainMarkedCountTailCm.count (y:=y) (cut:=2^e') (M:=M) (V:=V) (Q:=Q) (r:=r) f s
  let R := fun x=>∑v∈S,F v x
  let approx := fun x=>Z x-R x
  have zp : 0<N.size := (by decide : 0<64).trans_le big
  have sp := sigma_pos B big
  have ep : 0≤η := rpow_nonneg Dpos.le _
  have p0 : 0≤p₀ := rpow_nonneg Dpos.le _
  have raw := MainFibreResidualSquare.squareByPositive T S Y F p₀ p₁ p₂ p₃ density η zp sp mass many bp'.le p20
    ep p12 p32 point (fun v hv w hw ne=>pair v w hv hw ne)
    (fun v hv w hw ne far=>separated v w hv hw ne far)
  have paid := MainFibreResidualSquare.normalize T R p₀ (H N) η m density (S.card:ℝ)
    ((FifthChildSlopeGrid.pairSet (ShortDescent.angleBins N) S).card:ℝ) (ShortDescent.angleBins N)
    C D₀ p0 ep mp bp' (Nat.cast_pos.mpr (zero_lt_one.trans many)) sumPos pop low close compare payments.1 payments.2 raw
  have centered := MainMarkedOrdinaryCenterCm.center T zp sp mass sumPos Z approx R
    (fun x=>by dsimp only [approx]; ring)
    (proxy1.trans orderPrice.2.1) (paid.trans orderPrice.2.2.1)
  have proxyHigh := proxyPower (order N) le_rfl
  simp only [avgEq] at proxyHigh
  exact ⟨centered,conditional B f s big mass D₀ p₁ p₂ p₃ density F sumPos p20 bp' many mp p12 p32 pop low close compare
    point (fun v hv w hw different=>pair v w hv hw different)
    (fun v hv w hw different angular=>separated v w hv hw different angular) proxy1 proxyHigh hQ hr⟩

end MainMarkedEarlyOrdinaryCentreTailCm

#print axioms MainMarkedEarlyOrdinaryCentreTailCm.center
