/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTerminalAddress
public import Wave3GMainTerminalTape
public import Wave3GPhysicalFibreTape
public import LateAuxiliaryMarkNormalization
public import NativeAuxiliarySamplerLaw
import all LateAuxiliaryMarkNormalization
import all NativeAuxiliarySamplerLaw
import all Wave3GTerminalLaw

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalAddress

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliarySquareExpansion
open AuxiliaryRationalReference (alphTop)
open AuxiliaryTaggedEnergy AuxiliaryOriginalMoment FifthIncoming
open NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw
open FiniteExpectation OriginalFieldLaw
open scoped Classical Topology

set_option maxHeartbeats 3100000
set_option maxRecDepth 13000

open private degreeFits from Wave3GTerminalLaw
open private averageOneLower admissibleLabel from LateAuxiliaryMarkNormalization
open private cutSum from NativeAuxiliarySamplerLaw

/-- Bounds for the finite marked-root mass at the relaxed terminal
degree, independent of the printed auxiliary table. -/
theorem root_mass {δ K : ℝ} (dp : 0<δ) (du : δ<2) (K0 : 0≤K) (σ : ℕ→ℕ)
    (σAbove : ∀ᶠ N in atTop, noise N ≤ σ N) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q Q r : ℕ) [Fact q.Prime],
      n+2=ActualFieldDegree.degree δ N → 2<q → log (q:ℝ)≤K*H N →
      ∀ (f : FieldIncidences.Form (n+2)) (s : ZMod q), admissible q Q r s →
      let m : ℝ := OriginalSignedRootTape.finiteMass N.size (σ N)
        (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
      (1 : ℝ) / (4 * (q : ℝ)) ≤ m ∧ (q : ℝ) * m ≤ 3 := by
  let K' := K+1
  have kp : 0<K' := by dsimp only [K']; linarith only [K0]
  have kt : K<K' := lt_add_one _
  filter_upwards [degreeFits dp du, PhysicalAuxiliaryLatticeTail.room δ K' dp kp,
    (alphabetScale δ K' dp kp).eventually (lt_mem_nhds kt),
    InputDegreeScale.sizeTop.eventually_ge_atTop 2000,timeTop.eventually_gt_atTop 0,σAbove]
    with N fit spread scale large H0 σa
  intro n q Q r _ dn q2 qU f s adm m
  let j := (N.size:ℝ)
  have jp : 0<j := Nat.cast_pos.mpr (by omega)
  have jBig : 2000 ≤ j := by dsimp only [j]; exact_mod_cast large
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr (by omega)
  let V := alphabet δ K' N
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have v1 : (1:ℝ)≤V := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have qV : (q:ℝ)≤V :=
    (log_le_log_iff q0 vp).mp (qU.trans ((lt_div_iff₀ H0).mp scale).le)
  have wide : j≤(noise N:ℝ)/q := by
    apply (le_div_iff₀ q0).mpr
    have s6 : (1:ℝ) ≤ sqrt 6 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    calc
      _ ≤ j*(V:ℝ)^2 := mul_le_mul_of_nonneg_left
        (qV.trans (le_self_pow₀ v1 (by decide))) jp.le
      _ ≤ (j*sqrt 6)*(V:ℝ)^2 := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right jp.le s6) (sq_nonneg _)
      _ ≤ _ := spread
  have jq : q≤2^N.size := by
    have qNoise : q≤noise N := Nat.cast_le.mp
      ((one_le_div q0).mp ((by linarith only [jBig] : 1≤j).trans wide))
    apply qNoise.trans
    unfold noise
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.ceil_le.mpr
    exact sqrt_le_iff.mpr ⟨jp.le,le_self_pow₀ (by linarith only [jBig] : 1≤j) (by decide)⟩
  have dj : n+2≤N.size := dn ▸ fit
  have wide' : j≤(σ N:ℝ)/q := wide.trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr σa) q0.le)
  have logarithm : log (1024*((n+2:ℕ):ℝ)+1024)≤Real.pi*((σ N:ℝ)/q)^2 := by
    have bound := log_le_sub_one_of_pos (by positivity : 0<(1024:ℝ)*((n+2:ℕ):ℝ)+1024)
    have dj' : ((n+2:ℕ):ℝ)≤j := Nat.cast_le.mpr dj
    have quad := mul_le_mul_of_nonneg_right jBig jp.le
    have lj : log (1024*((n+2:ℕ):ℝ)+1024)≤j^2 := by nlinarith only [bound,dj',quad,jBig]
    exact lj.trans ((pow_le_pow_left₀ jp.le wide' 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])))
  obtain ⟨lower,upper,_⟩ := OriginalSignedRootTape.affineRoot N.size (σ N)
    ((by decide : 64≤2000).trans large) ((Nat.pow_pos (by decide) : 0<noise N).trans_le σa) dj jq q2 f s adm
    ((by linarith only [jBig] : 2≤j).trans wide') logarithm (fun _=>0) (by simp)
  exact ⟨lower,upper⟩

def rawWeight {n q : ℕ} (σ j : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q : ℕ)
    (t : ℕ×ZMod q) : ℝ :=
  (q:ℝ)*OriginalSignedRootTape.finiteMass j σ (FifthChildRootLaw.event
    (Q:=Q) (r:=t.1) (f Q t.1) t.2)

theorem rawDensity {n q M : ℕ} [NeZero q] (q1 : q≠1) (σ j : ℕ) (σp : 0<σ) (jp : 0<j)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (z : Address q) :
    density (q:ℝ) (fun _ : Address q => OriginalFiniteCoefficientLaw.vectors σ j σp jp (n+2))
      (restriction (M:=M) f) z =
      if z∈addresses q M then rawWeight σ j f z.1 z.2 else 0 := by
  unfold density
  by_cases hz : z∈addresses q M
  · have ev : restriction (M:=M) f z = Wave3GPhysicalFibreTape.reaches
        (FifthChildRootLaw.event (Q:=z.1) (r:=z.2.1) (f z.1 z.2.1) z.2.2) := by
      funext x
      simp only [restriction,hz,true_and,rootTest,q1,false_or]
      rfl
    rw [ev,ite_eq_left hz,rawWeight]
    congr 1
    exact (Wave3GPhysicalFibreTape.physical_mean σ j σp jp _ (fun _ => 0)).1
  · have ev : restriction (M:=M) f z = fun _ => False := by
      funext x
      simp only [restriction,hz,false_and]
    rw [ev,ite_eq_right hz]
    simp only [Law.prob,ite_false,Law.mean_const,mul_zero]

/-- For a genuine marked terminal address window, the admissible
nondeficient rational population has a negligible exceptional mass,
even after conditioning on the actual finite coefficient root. -/
theorem marked_deficit (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {δ B R K ε τ : ℝ} (dp : 0<δ) (du : δ<2) (bp : 0<B) (rp : 0<R)
    (kp : 0<K) (ep : 0<ε) (tp : 0<τ)
    (room : 1/δ/(3*R)<B) (slack : τ<2*B-K-1/δ/(3*R)-ε)
    (σ : ℕ→ℕ) (σAbove : ∀ᶠ N in atTop, noise N≤σ N) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q : ℕ) [Fact q.Prime] [NeZero q],
      n+2=ActualFieldDegree.degree δ N →
      alphabet δ B N≤q → log (q:ℝ)≤K*H N →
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
    Stage2RelaxedCarrier.relaxed_carrier_concentration rh G dp bp dp rp dp bp dp bp dp k'p ep tp room slack,
    (alphabetScale δ K' dp k'p).eventually (lt_mem_nhds k'),
    AuxiliaryFieldGeometry.alphabetPower δ δ K' (1/2) dp dp k'p (by norm_num),
    (alphTop δ K' dp k'p).eventually_ge_atTop 2,
    (alphTop δ B dp bp).eventually_ge_atTop 3,timeTop.eventually_gt_atTop 0]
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

end Wave3GMainTerminalAddress

#print axioms Wave3GMainTerminalAddress.root_mass

#print axioms Wave3GMainTerminalAddress.marked_deficit
