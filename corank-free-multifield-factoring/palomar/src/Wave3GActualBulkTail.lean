/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GBulkFibreTail
public import Wave3GBulkSiteRates
public import Wave3GBulkNearMoment
public import Wave3GBulkFarMoment
public import Wave3GBulkSingleMoment

@[expose] public section

noncomputable section
namespace Wave3GActualBulkTail

open Real Finset Filter IntegerInputScales AuxiliaryPrintedScales
open FieldIncidences GaussianFibres CoefficientFibres Coppersmith CoppersmithUnaryPeeling
open FifthIncoming FifthChildRationalGrid FifthChildAlgebra OriginalUniformSignedScales
open FiniteExpectation OriginalFieldLaw PhysicalPointTest
open Wave3GBulkCandidate Wave3GBulkCoupled
open Wave3GPhysicalFibreTape (reaches decode)
open Wave3GPhysicalAxes (stretch)
open FifthSourceIdealPair (multiplier)
open FifthOwnRationalPopulation (rootScale timeTop workScale)
open scoped Classical Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 18500

theorem det_bound (v w : Point) {V : ℕ} (hv : v.1≤V ∧ v.2≤V) (hw : w.1≤V ∧ w.2≤V) :
    Wave3GBulkPairGeometry.period v w≤V^2 := by
  unfold Wave3GBulkPairGeometry.period PairGeometry.det
  rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs,Nat.cast_pow]
  apply abs_le.mpr
  have h : (v.1:ℤ)*w.2≤(V:ℤ)^2 := by rw [pow_two];exact_mod_cast Nat.mul_le_mul hv.1 hw.2
  have h' : (w.1:ℤ)*v.2≤(V:ℤ)^2 := by rw [pow_two];exact_mod_cast Nat.mul_le_mul hw.1 hv.2
  have p : 0≤(v.1:ℤ)*w.2 := by positivity
  have p' : 0≤(w.1:ℤ)*v.2 := by positivity
  constructor <;> linarith only [h,h',p,p']

/-- At the literal stage scales, a good exact ancestor has a bulk
witness except for the paid conditional finite-tape tail. -/
theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {B margin : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B≤24/25) (mp : 0 < margin) (incoming : B ≤ s.pLo)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s)
    (Cprime Cgrid Ccell : ℝ) (Cprime0 : 0<Cprime) (Ccell0 : 0<Ccell) :
    ∀ᶠ N : ℕ in atTop,∀ {n q Q r : ℕ} [Fact q.Prime] (f : Form (n+3)),
    let W := (s.pHi+B)/2
    let A := alphabet kappa_u W N
    let V := alphabet kappa_u B N
    let M := height kappa_u N
    let y := alphabet kappa_u s.pLo N
    let e := bits kappa_u (B-eta_copp) N
    let ε := min (margin/48) (1/100)
    let mR := childReference q y M V
    let j := ShortDescent.angleBins N
    let J := N.size^3
    ∀(v : Point) (_ : 0<v.2) (_ : v.1.Coprime v.2) (_ : v.2.Coprime q)
      (_ : multiplier Q r v≠0) (_ : |(v.1:ℝ)/v.2|≤1)
      (_ : v.1≤A ∧ v.2≤A) (_ : V≤2*v.2)
      (_ : 2^e≤q) (_ : q≤alphabet kappa_u s.a1 N)
      (label : ZMod q) (_ : FieldIncidences.slope q v=label.val)
      (_ : Q∈fieldPrimes M) (_ : r∈offsets M) (_ : admissible q Q r label)
      (c : Fin (n+3)→ℤ) (upper : Finset ℕ) (b : ℕ) (jp : 0<N.size),
    0<b → (b:ℝ)≤IntegerInputScales.B N → ActualFieldDegree.degree kappa_u N=n+3 →
    n+3≤N.size → ((n+3:ℕ):ℝ)≤2048*rootScale N →
    q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs →
    ‖coefficientVector c‖≤(noise N:ℝ)*(N.size:ℝ)^2 →
    (∀p : ℕ,p.Prime → 2^e<p → p∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs → p∈upper) →
    (∀p∈upper,2^e≤p) → (upper.card:ℝ)≤Cprime*(rootScale N)^2 →
    exp ((2*B-s.a1-1/(3*kappa_u*s.pLo)-ε)*H N)≤ mR →
    ¬deficient q y M V Q r label →
    (∀k : ℕ,k=j ∨ k=J → ∀i l,i∈range k → l∈range k →
      cellReference q y k M V Q i l+cellAllowance Cgrid q k M V Q i
        (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey k V) l)≤Ccell*mR/(k:ℝ)^2) →
    (∀k : ℕ,k=j ∨ k=J → sumErrors Cgrid q y k M V Q r label≤ mR^2/(k:ℝ)^4) →
    let S := childBox q y M V Q r label
    (∀w∈S,IsCoprime (FieldIncidences.evaluation f w) (multiplier Q r w)) →
    (∀w∈S,|(FieldIncidences.evaluation f w:ℝ)|≤(noise N:ℝ)*|stretch (n+1) Q r w|) →
    let tape := SharedRootDrawCm.coefficientLaw N (n+1) jp
    let value₀ := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c
    let obs := fun xs =>
      if xs=VectorCoefficientLaw.listed (decode (n+3) xs) then
        Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v (decode (n+3) xs)=value₀
      else False
    0<tape.prob obs ∧
    (conditioned tape obs).prob (fun xs => ∀w∈S,¬ScalarPopulations.hit (2^e) q
      (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w (decode (n+3) xs)).natAbs)≤1/(D N)^(6*b) := by
  let ε := min (margin/48) (1/100)
  let W := (s.pHi+B)/2
  let C := max (W+1) (B+1)
  let K := s.a1+W+B+50
  let Cref := 1+64*(4*K+1)
  have ep : 0<ε := lt_min (by positivity) (by norm_num)
  have mpε : 4*ε≤ margin/2 := by linarith only [min_le_left (margin/48) (1/100:ℝ),mp]
  obtain ⟨src,bulk⟩ := Wave3GPeelingRanges.peelingFits (ε:=ε) close Bcap mp.le
    ((min_le_right _ _).trans (by norm_num)) incoming valid
  have κp := (by norm_num : (0:ℝ)<1).trans bulk.kappaLow
  have Wp := (by norm_num : (0:ℝ)<1/2).trans src.widthLow
  have Bp := (by norm_num : (0:ℝ)<1/2).trans bulk.widthLow
  have C0 : 0≤C := (show 0≤W+1 by positivity).trans (le_max_left _ _)
  have Wp' : 0<W := Wp
  have K0 : 0≤K := by dsimp only [K];linarith only [src.cutoffLow,Wp',Bp]
  have B1 : B<1 := Bcap.trans_lt (by norm_num)
  filter_upwards [Wave3GActualBulkSetup.actual close Bcap mp incoming valid Cprime Cgrid Ccell Cprime0,
    Wave3GBulkSiteRates.point rh close Bcap mp incoming valid,
    Wave3GBulkFibreTail.actual Ccell Cref 300008 600014 800001 (margin/2) Ccell0.le
      (by norm_num) (by norm_num) (by norm_num) (half_pos mp),
    Wave3GBulkSingleMoment.actual rh grh C C0,Wave3GBulkNearMoment.actual rh grh C C0,
    Wave3GBulkFarMoment.actual rh grh C C0,Wave3GBulkProxy.actual rh grh,
    Wave3GProjectedReferenceRatio.polynomial rh K K0,
    (alphabetScale kappa_u W κp Wp).eventually (gt_mem_nhds (lt_add_one W)),
    (alphabetScale kappa_u B κp Bp).eventually (gt_mem_nhds B1),
    timeTop.eventually_gt_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 64] with
      N setup rate tally single near far proxy ratios aw vw Hp large
  intro n q Q r prime f W' A V M y e ε' mR j J v vb vp vu vStep strip va vV qLo qHi label vl hQ hr hs
    c upper b jp bp bMax degree dFit dCap mark centerC all upperCut count refR good cells grid S base height tape value₀ obs
  let P := Wave3GBulkRetained.retained S v upper q (1/(N.size:ℝ)^4)
  obtain ⟨sub,size,lower,sites⟩ := setup f v vb vp vu vStep strip va vV qLo label vl hQ hr hs c (2^e) upper
    mark centerC all upperCut count refR good (cells J (Or.inr rfl)) (grid J (Or.inr rfl)) base height
  let site (w : Point) (hw : w∈P) : Site (Q:=Q) (r:=r) f v w q (2^e) N c vb vp :=
    Classical.choice (sites w hw)
  have data (w : Point) (hw : w∈P) := pointData label hQ hr (sub hw)
  have spec (w : Point) (hw : w∈P) := rate f v w vb vp vu c (site w hw) degree va strip qHi (data w hw)
  let d (w : Point) := density (Q:=Q) (r:=r) f v w q N e c
  let h (w : Point) := (signedStep (Q:=Q) (r:=r) f v w q c).natAbs
  let X (w : Point) := radius (Q:=Q) (r:=r) f v w q N c
  let U (w : Point) (z : ℤ) := Wave3GBulkProxy.proxy n N e (h w) (X w) z.natAbs
  let bad (w : Point) := Wave3GBulkSingleMoment.exceptional (Q:=Q) (r:=r) f v w q N c
  have m0 : 0≤ mR := (exp_pos _).le.trans refR
  have lower' : exp ((2*B-1/(3*kappa_u*s.pLo)-s.a1-3*ε)*H N)≤(P.card:ℝ) := by
    rw [show 2*B-1/(3*kappa_u*s.pLo)-s.a1-3*ε=2*B-s.a1-1/(3*kappa_u*s.pLo)-3*ε by ring]
    exact lower
  have pool : exp ((margin/2)*H N)≤∑i∈P,d i :=
    Wave3GBulkMass.charge valid mpε N Hp.le P d lower' (fun w hw => (spec w hw).2.2.1)
  have wBounds (w : Point) (hw : w∈P) : w.1≤V ∧ w.2≤V := by
    have b := denominatorLe (data w hw).denominator
    exact ⟨(data w hw).below.le.trans b,b⟩
  have Alog := (div_lt_iff₀ Hp).mp aw
  have Vlog := (div_lt_iff₀ Hp).mp vw
  have Apos : 0<(A:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Vpos : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have AC : (A:ℝ)≤exp (C*H N) := (log_le_iff_le_exp Apos).mp
    (Alog.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) Hp.le))
  have VC : (V:ℝ)≤exp (C*H N) := (log_le_iff_le_exp Vpos).mp (Vlog.le.trans
    (mul_le_mul_of_nonneg_right (show (1:ℝ)≤C from (show 1≤B+1 by linarith only [Bp]).trans (le_max_right _ _)) Hp.le))
  have sourceBox : (v.1:ℝ)≤exp (C*H N) ∧ (v.2:ℝ)≤exp (C*H N) :=
    ⟨(Nat.cast_le.mpr va.1).trans AC,(Nat.cast_le.mpr va.2).trans AC⟩
  have siteBox (w : Point) (hw : w∈P) : (w.1:ℝ)≤exp (C*H N) ∧ (w.2:ℝ)≤exp (C*H N) :=
    ⟨(Nat.cast_le.mpr (wBounds w hw).1).trans VC,(Nat.cast_le.mpr (wBounds w hw).2).trans VC⟩
  have logDen (w : Point) (hw : w∈P) : log (w.2:ℝ)≤H N :=
    (log_le_log (Nat.cast_pos.mpr (site w hw).wb) (Nat.cast_le.mpr (wBounds w hw).2)).trans (by simpa only [one_mul] using Vlog.le)
  have pairBox (w : Point) (hw : w∈P) (z : Point) (hz : z∈P) (u : Point) (hu : u=v ∨ u=w ∨ u=z) :
      (u.1:ℝ)≤exp (C*H N) ∧ (u.2:ℝ)≤exp (C*H N) := by
    rcases hu with rfl|rfl|rfl
    · exact sourceBox
    · exact siteBox _ hw
    · exact siteBox _ hz
  have reference (w : Point) (hw : w∈P) : exp (-H N)≤d w ∧ d w≤1 :=
    ⟨(spec w hw).1.dLower,(spec w hw).2.2.2.1⟩
  have windows (w : Point) (hw : w∈P) (i : ℕ)
      (lo : X w/(((2^e:ℕ):ℝ)^(256:ℝ))/2 ≤ i) (hi : (i:ℝ)≤X w) :=
    (spec w hw).2.2.2.2.2.2.2.2 i
      (by simpa only [div_div,mul_comm (((2^e:ℕ):ℝ)^(256:ℝ)) (2:ℝ)] using lo) hi
  have yLo (w : Point) (hw : w∈P) := (spec w hw).2.2.2.2.2.1
  have yHi (w : Point) (hw : w∈P) := (spec w hw).2.2.2.2.2.2.1
  have eBig (w : Point) (hw : w∈P) := (spec w hw).2.2.2.2.1
  have env (w : Point) (hw : w∈P) := (spec w hw).2.2.2.2.2.2.2.1
  have yWork (w : Point) (hw : w∈P) : levelY e≤workScale N := by
    have yl := yLo w hw
    have yu := yHi w hw
    linarith only [yl,yu,Hp]
  have compare (w : Point) (hw : w∈P) (z : Point) (hz : z∈P) : d w≤(D N)^Cref*d z :=
    ratios e ⌊X w⌋₊ ⌊X z⌋₊ (Wave3GProjectedEndpoint.radiusCenter kappa_u B N) (eBig w hw)
      ((by decide : 0<(13:ℕ)).trans_le (spec w hw).1.large)
      ((by decide : 0<(13:ℕ)).trans_le (spec z hz).1.large)
      (yLo w hw) (yWork w hw) (spec w hw).1.indexLow (spec w hw).1.indexHigh
      (spec z hz).1.indexLow (spec z hz).1.indexHigh (env w hw) (env z hz)
  have one (w : Point) (hw : w∈P) := single f v w vb vp vStep c large jp (site w hw) dFit centerC
    (fun u hu => pairBox w hw w hw u (hu.imp_right Or.inl)) (yLo w hw) (yHi w hw) (spec w hw).1
  have compareProxy (w : Point) (hw : w∈P) := proxy f v w vb vp c (site w hw) dCap
    (yLo w hw) (yHi w hw) (spec w hw).1 (windows w hw)
  have Vp : 0<V := Nat.pow_pos (by decide)
  have priceNear (w : Point) (hw : w∈P) (z : Point) (hz : z∈P) (ne : w≠z) :=
    near f v w z vb vp vu vStep c (site w hw) (site z hz) ne dFit dCap strip mark (pairBox w hw z hz)
      (logDen w hw) (logDen z hz) ((det_bound w z (wBounds w hw) (wBounds z hz)).trans (spec w hw).2.1)
      (yLo w hw) (yHi w hw) (spec w hw).1 (spec z hz).1
  have priceFar (w : Point) (hw : w∈P) (z : Point) (hz : z∈P) (ne : w≠z)
      (notClose : ¬FifthChildSlopeGrid.close j w z) :=
    far f v w z vb vp vu vStep c (site w hw) (site z hz) ne dFit dCap strip mark (pairBox w hw z hz)
      (logDen w hw) (logDen z hz) ((det_bound w z (wBounds w hw) (wBounds z hz)).trans (spec w hw).2.1)
      (yLo w hw) (yHi w hw) (spec w hw).1 (spec z hz).1
      (le_of_not_gt (fun h => notClose ⟨ne,h⟩)) (fun u hu => by
        rcases hu with rfl|rfl
        · exact windows _ hw
        · exact windows _ hz)
  have result := tally f v vb vp vStep c large jp dFit centerC e y M V Vp hQ hr label hs b bp bMax
    P d U bad Cgrid mR sub m0 size sites (fun i hi k hk => cells j (Or.inl rfl) i k hi hk)
    (grid j (Or.inl rfl)) pool reference compare
    (fun w hw z => (compareProxy w hw).1 _)
    (fun w hw z => by dsimp only [U,Wave3GBulkProxy.proxy];rw [sub_sub_cancel];exact (compareProxy w hw).2.1 _)
    (fun w hw z ok => (compareProxy w hw).2.2 _ ok)
    (fun w hw => (one w hw).2)
    (fun w hw => (one w hw).1)
    (fun w hw z hz ne _ => priceNear w hw z hz ne)
    (fun w hw z hz ne fn => by
      simpa only [U,Wave3GBulkProxy.proxy,sub_sub_cancel] using priceFar w hw z hz ne fn)
  have E : obs=reaches {z | Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v z=value₀} := by
    funext xs
    unfold obs reaches
    let p := xs=VectorCoefficientLaw.listed (decode (n+3) xs)
    let k := Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v (decode (n+3) xs)=value₀
    change (if p then k else False)=(p ∧ k)
    by_cases hh : p
    · rw [ite_eq_left hh,and_iff_right hh]
    · rw [ite_eq_right hh]
      exact propext (iff_of_false id (fun g => hh g.1))
  rw [E]
  exact ⟨result.1,((conditioned tape _).prob_mono (fun xs _ h' w hw => h' w (sub hw))).trans result.2⟩

end Wave3GActualBulkTail

#print axioms Wave3GActualBulkTail.det_bound
#print axioms Wave3GActualBulkTail.actual
