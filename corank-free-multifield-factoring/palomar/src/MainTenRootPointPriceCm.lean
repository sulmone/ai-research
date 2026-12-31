/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRoutedPoint
public import MainTenRootSmoothPriceCm

@[expose] public section

/-! Specialize the routed Main point proof to the sharper smooth
fraction at the literal ten root cutoffs. -/
noncomputable section
namespace MainTenRootPointPriceCm

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open FifthIncoming FifthIncomingPublic FifthChildAlgebra
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree fieldHeight width top base)
open FifthSourceIdealPair (scalarWidth dividedWidth multiplier center)
open MainRoutedOwnScalar (unmarked)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open FifthHighBoxes (E)
open OriginalMainOrdinaryWindows (reflect)
open OriginalMainScalarObservation (scalarConstant)
open TenScreenSchedule
open scoped Classical Topology

open Wave3GMainRoutedPoint (level_top geometry)

set_option maxRecDepth 28000
set_option maxHeartbeats 7500000

/-- The centered routed screen uses the unmarked Main Gaussian
with the actual child cutoff and source point. -/
theorem point_floor (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (bp : (0:ℝ)<B) (bhi : (B:ℝ)<9614997/10000000) :
    ∀ᶠ N in atTop, ∀ (j : Fin 10) {n y P p Q r S : ℕ}, n+2=degree N →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    let i := route10 j
    let V := width N B (levelBits N i)
    let e := levelBits N (i+1)
    p∈sourcePrimes P → Q∈fieldPrimes M → r∈offsets M →
    y≤P → p≤S → y≤S → S<Q → (∀ l : ℕ, l.Prime → l≤S → ¬l∣N) →
    ∀ {b : Polynomial (ZMod 2)}, Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀ (family : BaseFamily N n M b) (v : ℕ×ℕ), v∈points y M V p Q r →
    scalarConstant (1/512)*exp (-(333/1000:ℝ)*H N) ≤
      FifthOwnFieldCount.finiteMean (sigma N B) N.size (n+2)
        (fun x=>ScalarPopulations.ordinary (2^e)
          (FifthOwnFieldCount.fieldValue n Q r (family.form Q r) v x)) := by
  have dp : 0<delta_10 := by norm_num [delta_10]
  have du : delta_10<2 := by norm_num [delta_10]
  have dlo := (ActualFieldDegree.scale dp).1.eventually (Ioi_mem_nhds (show (4/5:ℝ)<delta_10 by norm_num [delta_10]))
  have dhi := (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds (show delta_10<(9/10:ℝ) by norm_num [delta_10]))
  have sharp := MainTenRootSmoothPriceCm.density rh bp (bhi.trans (by norm_num))
  filter_upwards [sharp,dlo,dhi,scaleTop.eventually_ge_atTop 100000000,workTop.eventually_ge_atTop 10000,
    timeTop.eventually_gt_atTop 0,Wave3GMainRoutedWidth.bounds bp bhi,Wave3GMainRoutedRadius.actual_log bp,
    Wave3GMainRoutedDensity.density rh,Wave3GMainRetimedProgression.point_from_spectrum rh grh,
    Wave3GMainRoute10Scales.retimed_height_bounds,
    PhysicalAuxiliaryBaseCenter.center delta_10 dp du,Wave3GResidentMainPoint.noise_above bp,
    level_top,InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    scaleTop.eventually_ge_atTop 100,workTop.eventually_ge_atTop 1,IntegerInputScales.geometry,
    eventually_gt_atTop (0:ℕ)] with N sharp dlo dhi aHuge WHuge Hpos widths radii dens point heights centers above topL large aBig Wbig geo Np
  intro j n y P p Q r S deg M i V e hp hQ hr yp pS yS sq rough b irr mon bd family v hv
  let f := family.form Q r
  have pp := (sourcePrimeData hp).1
  obtain ⟨vb,ab,prim,vbLo,vbHi,hpos,hupper⟩ := geometry pp.pos hQ hr hv
  have hn : multiplier Q r v≠0 := Int.natAbs_pos.mp hpos
  let R := unmarked (FieldIncidences.evaluation f v) (multiplier Q r v) hn
  let h := R.h.natAbs
  let T := dividedWidth R (scalarWidth n v (sigma N B:ℝ))
  let X := 8*(N.size:ℝ)^11*T
  let Y := E e
  have i5 : i≤5 := by fin_cases j <;> decide
  have Vtop : V≤width N B (top N) := by
    unfold V width FifthWindowCase.boxBits
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.div_le_div_right
    have pay := Nat.mul_le_mul_left 5001 (topL i i5)
    omega
  obtain ⟨VlogL,VlogU,yLo,yHi,yTime⟩ := widths j
  have hm : 0<(h:ℝ) := Nat.cast_pos.mpr hpos
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (vb.trans_le vbHi)
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (fieldPrimeData hQ).1.pos (fieldPrimeData hQ).2.2)
  have hlog : log (h:ℝ)≤2*workScale N := by
    have q := log_le_log hm (Nat.cast_le.mpr hupper)
    rw [Nat.cast_mul,log_mul Mp.ne' Vp.ne'] at q
    have mU : log (M:ℝ)≤(5/4:ℝ)*workScale N := heights.2
    change log (V:ℝ)≤(9/20:ℝ)*workScale N at VlogU
    linarith only [q,mU,VlogU,Wbig]
  have hN : h≤N := by
    have Id := rootIdentity geo.1 geo.2.1
    have t := mul_le_mul_of_nonneg_right aBig (show 0≤workScale N by linarith only [Wbig])
    have hlogN : log (h:ℝ)≤log (N:ℝ) := by linarith only [Id,t,hlog,Wbig]
    exact Nat.cast_le.mp ((log_le_log_iff hm (Nat.cast_pos.mpr Np)).mp hlogN)
  have hsize : (h.size:ℝ)≤8*workScale N := by
    have sz : (h.size:ℝ)≤2*log (h:ℝ)+1 := logSize hpos
    linarith only [sz,hlog,Wbig]
  obtain ⟨Xp,xlo,xhi⟩ := radii deg f v vb ab vbLo vbHi hn hlog
  have yEq : OriginalUniformSignedScales.levelY e = Y := by
    simp [Y,E,OriginalUniformSignedScales.levelY,log_pow]
  change H N≤2*Y at yTime
  change (7/10:ℝ)*log (V:ℝ)≤Y at yLo
  change Y≤log (V:ℝ) at yHi
  rw [←yEq] at yTime yLo yHi
  have hV : log (V:ℝ)≤workScale N := VlogU.trans (by linarith only [Wbig])
  have ⟨ulo,uhi,ymax,_,floor,spectrum⟩ := dens e X (log (V:ℝ)) (h:ℝ)
    Xp hm yTime hV VlogL yLo yHi xlo xhi hlog
  have aa : 0 < rootScale N := by linarith only [aHuge]
  have w0 : 0 ≤ workScale N := by linarith only [WHuge]
  have lowerD := ((lt_div_iff₀ aa).mp dlo).le
  have upperD := ((div_lt_iff₀ aa).mp dhi).le
  have xCrop := (sub_le_self _ (mul_nonneg (by norm_num : (0 : ℝ)≤300) w0)).trans xlo
  have uHalf := (Wave3GMainRoutedSpectrum.price_cropped aHuge WHuge Hpos.le hm lowerD upperD
    VlogL yLo yHi xCrop xhi hlog).1
  have huge : (100000000 : ℝ)*H N ≤ workScale N := mul_le_mul_of_nonneg_right aHuge Hpos.le
  have enough : (9/10 : ℝ)*H N ≤ Y := by
    rw [←yEq]
    linarith only [yLo,VlogL,huge,Hpos.le]
  have uHalf' : rootScale N/2 ≤ log X/Y := by rw [←yEq]; exact uHalf
  have yUpper : Y ≤ workScale N := by rw [←yEq]; exact yHi.trans hV
  have hit := sharp j X Xp uHalf' enough yUpper xhi
  have own : v∈FifthSourcePairCase.ownPoints y M V p Q r := by
    rw [←FifthOwnSource.samePoints pp.pos]
    exact hv
  have src := FifthSourcePairCase.ownMem hp own
  have data := pointData (0:ZMod 1) hQ hr (MainRoutedMarked.sourceSubset yp hQ hr 0 src)
  obtain ⟨anchor,digits,corr,ev,bin⟩ := family.valid Q hQ r hr
  have unit := FifthSourcePairCase.ownBaseUnit f hp hQ hr pS yS sq rough ev
    (bin.symm ▸ irr) (bin.symm ▸ mon) (bin.symm ▸ bd) own
  have unitR : IsCoprime R.F R.h := by
    change IsCoprime (FieldIncidences.evaluation f v) (multiplier Q r v)
    obtain ⟨a,b,eq⟩ := unit
    refine ⟨a,-b,?_⟩
    unfold FifthSourceUnit.step at eq
    linarith only [eq]
  have origin : h.Coprime R.x₀.natAbs := by
    have z := Int.isCoprime_iff_gcd_eq_one.mp (FifthSourceIdealPair.dividedUnit R unitR)
    change R.x₀.natAbs.gcd h=1 at z
    rwa [Nat.gcd_comm] at z
  have reflected : reflect (center R) = 1 ∨ reflect (center R) = -1 := by
    unfold reflect
    split <;> simp
  have cop : (PhysicalCentralRows.residue (reflect (center R)*R.x₀) h).Coprime h := by
    have z := FifthSourcePositiveRows.residueUnit (k:=1) hpos (by decide) (t:=0)
      origin rfl (reflect (center R)) reflected
    change (PhysicalCentralRows.residue (reflect (center R)*R.x₀) (multiplier Q r v).natAbs).Coprime
      (multiplier Q r v).natAbs
    simpa only [mul_zero,sub_zero,Nat.mul_one] using z.symm
  have degNative : n+2=ActualFieldDegree.degree delta_10 N := deg
  let X₀ := AuxiliaryPointDensity.radius delta_10 N 1 Q r v
  have center0 : |center R|≤X₀/2 := by
    have range := centers 1 (2*P) V Q r (family.c Q r) (family.e Q r) 0 v
      (by decide) hQ hr data (degNative ▸ anchor)
      (fun j j0 jle => digits j j0 (degNative.symm ▸ jle)) corr
    change |(FieldIncidences.evaluation f v:ℝ)/((1:ℤ):ℝ)|≤X₀/2
    dsimp only [f,BaseFamily.form]
    rw [Int.cast_one,FifthSourcePairCase.evaluate,degNative]
    simpa only [Nat.cast_one] using range
  have eqX : X=X₀*((sigma N B:ℝ)/AuxiliaryPrintedScales.noise N) := by
    have n0 : (AuxiliaryPrintedScales.noise N:ℝ)≠0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    have qOne : R.q=1 := rfl
    have hSame : R.h.natAbs=(FifthSourceUnit.step Q r v).natAbs := by
      simp only [FifthSourceUnit.step,Int.natAbs_neg]
      rfl
    unfold X T dividedWidth scalarWidth X₀ AuxiliaryPointDensity.radius AuxiliaryPrintedEndpoint.outer
    rw [qOne,hSame,Int.cast_one,Nat.cast_one,div_one,div_one,←degNative,show n+2-1=n+1 by omega]
    field_simp [n0]
  have monoX : X₀≤X := by
    rw [eqX]
    have pos : 0≤X₀ := by
      unfold X₀ AuxiliaryPointDensity.radius AuxiliaryPrintedEndpoint.outer
      positivity
    have one : 1≤(sigma N B:ℝ)/AuxiliaryPrintedScales.noise N :=
      (one_le_div (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mpr (Nat.cast_le.mpr above)
    exact le_mul_of_one_le_right pos one
  have centerX : |center R|≤X/2 := center0.trans (div_le_div_of_nonneg_right monoX (by norm_num))
  have final := point B n Q r e deg f v vb ab prim (vbHi.trans Vtop) hn
    hN hsize yTime ymax ulo uhi centerX cop floor spectrum
  exact (mul_le_mul_of_nonneg_left hit (by unfold scalarConstant; positivity)).trans final

end MainTenRootPointPriceCm

#print axioms MainTenRootPointPriceCm.point_floor
