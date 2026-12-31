/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTerminalAddress
import all LateAuxiliaryMarkNormalization
import all NativeAuxiliarySamplerLaw

@[expose] public section

noncomputable section
namespace Wave3GMainFloorAddress

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliarySquareExpansion
open AuxiliaryRationalReference (alphTop)
open AuxiliaryTaggedEnergy AuxiliaryOriginalMoment FifthIncoming
open NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw
open Wave3GMainTerminalAddress
open FiniteExpectation OriginalFieldLaw
open scoped Classical Topology

open private averageOneLower admissibleLabel from LateAuxiliaryMarkNormalization
open private cutSum from NativeAuxiliarySamplerLaw

set_option maxRecDepth 16500
set_option maxHeartbeats 4700000

/-- The last active Main request may use a wider search box than the
lower bound on its marked prime. The exact original rooted address
still has the same rational deficiency price. -/
theorem marked_deficit (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {δ B R Q₀ K ε τ : ℝ} (dp : 0<δ) (du : δ<2) (bp : 0<B) (rp : 0<R)
    (kp : 0<K) (ep : 0<ε) (tp : 0<τ)
    (Qp : 0<Q₀) (room : 1/δ/(3*R)<Q₀) (slack : τ<2*B-K-1/δ/(3*R)-ε)
    (σ : ℕ→ℕ) (σAbove : ∀ᶠ N in atTop, noise N≤σ N) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q : ℕ) [Fact q.Prime] [NeZero q],
      n+2=ActualFieldDegree.degree δ N →
      alphabet δ Q₀ N≤q → log (q:ℝ)≤K*H N →
      ∀ (jp : 0<N.size) (σp : 0<σ N) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      ∀ env : 0<envSize (height δ N),
      let M := height δ N
      let V := alphabet δ B N
      let y := alphabet δ R N
      let a := uniformAddresses (q:=q) env
      let c := fun _ : Address q=>OriginalFiniteCoefficientLaw.vectors (σ N) N.size σp jp (n+2)
      let mark := restriction (M:=M) f
      (marked a c mark).mean (fun z =>
        AuxiliaryActualRationalLaw.failures q 1 y M V z.1.1 z.1.2) ≤
        384*exp (-(τ*H N)) := by
  let K' := K+1
  have k'p : 0<K' := by dsimp only [K']; linarith only [kp]
  have k' : K<K' := lt_add_one _
  let G := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [root_mass (δ:=δ) dp du kp.le σ σAbove,
    Stage2RelaxedCarrier.relaxed_carrier_concentration rh G dp bp dp rp dp bp dp Qp dp k'p ep tp room slack,
    (alphabetScale δ K' dp k'p).eventually (lt_mem_nhds k'),
    AuxiliaryFieldGeometry.alphabetPower δ δ K' (1/2) dp dp k'p (by norm_num),
    (alphTop δ K' dp k'p).eventually_ge_atTop 2,
    (alphTop δ Q₀ dp Qp).eventually_ge_atTop 3,timeTop.eventually_gt_atTop 0]
    with N mass defect cap wide two three H0
  intro n q prime nz dn qmin qlog jp σp f env M V y a c mark
  have qPr : q.Prime := Fact.out
  have q2 : 2<q := (by decide : 2<3).trans_le (three.trans qmin)
  let U := alphabet δ K' N
  have U0 : 0<(U:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qPr.pos
  have qU : q≤U := Nat.cast_le.mp ((log_le_log_iff q0 U0).mp (qlog.trans ((lt_div_iff₀ H0).mp cap).le))
  have qM : q≤3*M/4 := by
    rw [←sqrt_eq_rpow] at wide
    have U2 : U^2≤M := by
      exact_mod_cast (le_sqrt (Nat.cast_nonneg U) (Nat.cast_nonneg M)).mp wide
    have le : 2*U≤U^2 := by rw [pow_two]; exact Nat.mul_le_mul_right U two
    have u := le.trans U2
    omega
  let w := rawWeight (q:=q) (σ N) N.size f
  let bad := AuxiliaryActualRationalLaw.failures q 1 y M V
  have each (Q : ℕ) (t : ℕ×ZMod q) (ht : t∈labels q M Q) :
      1/4≤w Q t ∧ w Q t≤3 := by
    obtain ⟨r,s⟩ := t
    have adm := (admissibleLabel (Or.inr qPr) ht).resolve_left qPr.ne_one
    have price := mass n q Q r dn q2 qlog (f Q r) s adm
    unfold w rawWeight
    refine ⟨?_,price.2⟩
    convert mul_le_mul_of_nonneg_left price.1 q0.le using 1
    field_simp [q0.ne']
  have normalize : 1/8≤avg q M w := by
    have base := averageOneLower (Or.inr qPr) qM env
    have e := avgMono (q:=q) (M:=M) (f:=fun _ _ => (1:ℝ)/4*1) (g:=w)
      (fun Q _ t ht => by simpa only [mul_one] using (each Q t ht).1)
    rw [avgScale] at e
    linarith only [mul_le_mul_of_nonneg_left base (by norm_num : (0:ℝ)≤1/4),e]
  have md : a.mean (density (q:ℝ) c mark)=avg q M w := by
    change (uniformAddresses (q:=q) env).mean _ = _
    rw [uniformMean (q:=q) (M:=M)]
    simp_rw [show ∀ z : Address q,density (q:ℝ) c mark z =
      if z∈addresses q M then w z.1 z.2 else 0 from rawDensity (q:=q) (M:=M) qPr.ne_one (σ N) N.size σp jp f]
    rw [cutSum,addresses_sum]
    rfl
  have integral :
      (marked a c mark).mean (fun z => bad z.1.1 z.1.2) =
        avg q M (fun Q t => w Q t*bad Q t)/avg q M w := by
    rw [originalMomentFormula a c mark (q:ℝ) (md.symm ▸ (by norm_num : (0:ℝ)<1/8).trans_le normalize),md]
    simp_rw [Law.mean_const]
    change (uniformAddresses (q:=q) env).mean _ / _ = _
    rw [uniformMean (q:=q) (M:=M)]
    simp_rw [show ∀ z : Address q,density (q:ℝ) c mark z*bad z.1 z.2 =
      if z∈addresses q M then w z.1 z.2*bad z.1 z.2 else 0 from fun z => by
        rw [show density (q:ℝ) c mark z=_ from rawDensity (q:=q) (M:=M) qPr.ne_one (σ N) N.size σp jp f z]
        split
        · rfl
        · rw [zero_mul]]
    rw [cutSum,addresses_sum]
    rfl
  rw [integral]
  apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/8).trans_le normalize)).mpr
  have transfer := avgMono (q:=q) (M:=M) (f:=fun Q t=>w Q t*bad Q t)
    (g:=fun Q t=>3*bad Q t) (fun Q _ t ht=>
      mul_le_mul_of_nonneg_right (each Q t ht).2 (by dsimp [bad,AuxiliaryActualRationalLaw.failures]; split <;> norm_num))
  rw [avgScale] at transfer
  have d := defect q 1 (by decide) (Nat.coprime_one_left q)
    (Nat.pow_pos (by decide)) qU (Or.inr ⟨qPr,qmin⟩) (by simpa only [Nat.cast_one,log_one,zero_add] using qlog)
  have e := mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ)≤3)
  have denom := mul_le_mul_of_nonneg_left normalize (by positivity : 0≤384*exp (-(τ*H N)))
  linarith only [transfer,e,denom]


end Wave3GMainFloorAddress

#print axioms Wave3GMainFloorAddress.marked_deficit
