/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedSite

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedCenter

open Filter Real FifthIncoming FifthIncomingPublic FifthChildAlgebra
open BinaryCoefficientLaw PhysicalCoefficientGrid
open Wave3GMainRetimedPairKernel (MarkedPlane)
open Wave3GPrivateTenMainInputs (sigma degree)
open Wave3GMainRetimedSite (radius siteOf)
open TenScreenSchedule (delta_10)
open scoped Classical Topology

set_option maxHeartbeats 4900000
set_option maxRecDepth 16500

/-- The actual retimed balanced Main field obeys the center
constraint at every reached primitive mark and at its own points. -/
theorem centered {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N : ℕ in atTop,∀ {n q y V Q r : ℕ},n+2=degree N → 0<q →
    let M := Wave3GPrivateTenMainInputs.fieldHeight N
    Q∈fieldPrimes M → r∈offsets M →
    ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b) {s : ZMod q}
      {v : ℕ×ℕ} (pv : PointData q y M V Q r s v),
    |(FieldIncidences.evaluation (family.form Q r) v:ℝ)/(q:ℝ)|≤
      radius B N n q (siteOf pv).h v/2 := by
  have dP : 0<delta_10 := by norm_num [delta_10]
  have dU : delta_10<2 := by norm_num [delta_10]
  filter_upwards [PhysicalAuxiliaryBaseCenter.center delta_10 dP dU,
    Wave3GResidentMainPoint.noise_above bp] with N center above
  intro n q y V Q r deg qp M hQ hr b family s v pv
  obtain ⟨anchor,digits,corr,_,_⟩ := family.valid Q hQ r hr
  have d : n+2=ActualFieldDegree.degree delta_10 N := deg
  let v0 := AuxiliaryPointDensity.radius delta_10 N q Q r v
  have a := center q y V Q r (family.c Q r) (family.e Q r) s v qp hQ hr pv (d ▸ anchor)
    (fun j jp jl => digits j jp (d.symm ▸ jl)) corr
  have raw : |(FieldIncidences.evaluation (family.form Q r) v:ℝ)/(q:ℝ)|≤v0/2 := by
    rw [BaseFamily.form,FifthSourcePairCase.evaluate,d]
    exact a
  have eq : radius B N n q (siteOf pv).h v = v0*((sigma N B:ℝ)/AuxiliaryPrintedScales.noise N) := by
    have z : (AuxiliaryPrintedScales.noise N:ℝ)≠0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    have h : (siteOf pv).h = (FifthSourceUnit.step Q r v).natAbs := rfl
    unfold radius PhysicalOuterSpan.axis v0 AuxiliaryPointDensity.radius AuxiliaryPrintedEndpoint.outer
    rw [←d,h]
    field_simp [z]
  have size : v0≤radius B N n q (siteOf pv).h v := by
    rw [eq]
    have pos : 0≤v0 := by
      unfold v0 AuxiliaryPointDensity.radius AuxiliaryPrintedEndpoint.outer
      positivity
    have one : 1≤(sigma N B:ℝ)/AuxiliaryPrintedScales.noise N :=
      (one_le_div (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mpr (Nat.cast_le.mpr above)
    exact le_mul_of_one_le_right pos one
  exact raw.trans (div_le_div_of_nonneg_right size (by norm_num))

/-- The paired native chart uses exactly the same site radii and
center as the scalar tests, whatever the other partner. -/
theorem pair {B : ℚ} {N n q Q r V : ℕ} (f : FieldIncidences.Form (n+2)) {v w : ℕ×ℕ}
    (P : MarkedPlane N B (q:=q) (Q:=Q) (r:=r) V f v w) :
    let x := X P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
    let y := Y P.geom n P.root P.input (PhysicalPairOmission.zeroTag P.geom n P.root)
    let h := (FifthSourceUnit.step Q r v).natAbs
    let h' := (FifthSourceUnit.step Q r w).natAbs
    x.center=(FieldIncidences.evaluation f v:ℝ)/(q:ℝ) ∧
    y.center=(FieldIncidences.evaluation f w:ℝ)/(q:ℝ) ∧
    P.input.h.natAbs=h ∧ P.input.h'.natAbs=h' ∧
    8*(N.size:ℝ)^11*x.width=radius B N n q h v ∧
    8*(N.size:ℝ)^11*y.width=radius B N n q h' w := by
  intro x y h h'
  have av : P.geom.a=(v.1:ℤ) := congrArg Prod.fst P.lv
  have bv : P.geom.b=(v.2:ℤ) := congrArg Prod.snd P.lv
  have aw : P.geom.A=(w.1:ℤ) := congrArg Prod.fst P.rv
  have bw : P.geom.B=(w.2:ℤ) := congrArg Prod.snd P.rv
  refine ⟨?_,?_,congrArg Int.natAbs P.leftStep,congrArg Int.natAbs P.rightStep,?_,?_⟩
  · change (P.input.F:ℝ)/P.root.q=_
    rw [P.leftEval,P.primeEq,Int.cast_natCast]
  · change (P.input.F':ℝ)/P.root.q=_
    rw [P.rightEval,P.primeEq,Int.cast_natCast]
  · change 8*(N.size:ℝ)^11*((P.input.h:ℝ)*PhysicalCoefficientGrid.width P.geom n P.geom.b
      ((P.geom.a:ℝ)/P.geom.b)/P.root.q)=_
    unfold radius PhysicalOuterSpan.axis PhysicalCoefficientGrid.width
    rw [av,bv,P.primeEq,P.sigmaEq,P.leftStep,show n+2-1=n+1 by omega,Int.cast_natCast,
      Int.cast_natCast,Int.cast_natCast]
    have eq : (h:ℝ)=(FifthSourceUnit.step Q r v:ℝ) := by
      unfold h
      rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos]
      exact Int.cast_pos.mpr (P.leftStep ▸ P.input.hpos)
    rw [eq]
    ring
  · change 8*(N.size:ℝ)^11*((P.input.h':ℝ)*PhysicalCoefficientGrid.width P.geom n P.geom.B
      ((P.geom.A:ℝ)/P.geom.B)/P.root.q)=_
    unfold radius PhysicalOuterSpan.axis PhysicalCoefficientGrid.width
    rw [aw,bw,P.primeEq,P.sigmaEq,P.rightStep,show n+2-1=n+1 by omega,Int.cast_natCast,
      Int.cast_natCast,Int.cast_natCast]
    have eq : (h':ℝ)=(FifthSourceUnit.step Q r w:ℝ) := by
      unfold h'
      rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos]
      exact Int.cast_pos.mpr (P.rightStep ▸ P.input.h'pos)
    rw [eq]
    ring

end Wave3GMainRetimedCenter

#print axioms Wave3GMainRetimedCenter.centered
#print axioms Wave3GMainRetimedCenter.pair
