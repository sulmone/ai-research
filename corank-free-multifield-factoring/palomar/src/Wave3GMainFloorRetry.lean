/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorResidentMass
public import Wave3GMainResidentRank

@[expose] public section

noncomputable section
namespace Wave3GMainFloorRetry

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation AuxiliaryPrintedScales OriginalFiniteCoefficientLaw
open TenScreenSchedule Wave3GMainWidenedRoom Wave3GMainFloorVariance
open Wave3GPrivateTenMainInputs (law sigma sigma_pos degree base width)
open Wave3GMainFloorSquare (testValue)
open FiniteExpectation OriginalFieldLaw FifthChildRationalPopulation
open scoped Classical Topology

set_option maxRecDepth 17700
set_option maxHeartbeats 9100000

def rankSuccess (B : ℚ) (N n q Q r : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (x : Fin (n+2)→ℤ) : ℝ :=
  let V := alphabet delta_10 (searchWidth (B:ℝ)) N
  let M := height delta_10 N
  let y := alphabet delta_10 1000 N
  let G := (childBox q y M V Q r s).filter (fun w=>ScalarPopulations.hit (2^base N B) q
    (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f w x).natAbs)
  Wave3GTerminalRank.rankMean q M V Q r s (fun w=>if ∃v∈G,w=some v then 1 else 0)

private theorem rank01 (B : ℚ) (N n q Q r : ℕ) (s : ZMod q) (f : FieldIncidences.Form (n+2))
    (x : Fin (n+2)→ℤ) : 0 ≤ rankSuccess B N n q Q r s f x ∧ rankSuccess B N n q Q r s f x ≤ 1 := by
  unfold rankSuccess Wave3GTerminalRank.rankMean
  constructor
  · positivity
  · have d : (0:ℝ) < rankSpace (rawBox q (height delta_10 N)
        (alphabet delta_10 (searchWidth (B:ℝ)) N) Q r s).card := by
      apply Nat.cast_pos.mpr
      unfold rankSpace
      exact Nat.pow_pos (by decide)
    apply (div_le_iff₀ d).mpr
    rw [one_mul]
    trans ∑ _i : Fin (rankSpace (rawBox q (height delta_10 N)
        (alphabet delta_10 (searchWidth (B:ℝ)) N) Q r s).card), (1:ℝ)
    · apply sum_le_sum
      intro i hi
      dsimp only
      split <;> norm_num
    · simp

theorem countMono {Ω S : Type*} [Fintype S] (P : Law Ω) (R : Ω→S→Prop)
    (F G : Ω×S→ℝ) (compare : ∀z∈P.support,∀ s,R z s → F (z,s) ≤ G (z,s)) :
    PhysicalRootedLaw.count P R F ≤ PhysicalRootedLaw.count P R G := by
  unfold PhysicalRootedLaw.count
  apply P.mono
  intro z hz
  apply sum_le_sum
  intro s _
  by_cases h : R z s
  · simp only [ite_eq_left h]
    exact compare z hz s h
  · simp only [ite_eq_right h,le_rfl]

theorem countAddConst {Ω S : Type*} [Fintype S] (P : Law Ω) (R : Ω→S→Prop)
    (F : Ω×S→ℝ) (c : ℝ) :
    PhysicalRootedLaw.count P R (fun z=>F z+c)=
    PhysicalRootedLaw.count P R F+c*PhysicalRootedLaw.count P R (fun _=>1) := by
  unfold PhysicalRootedLaw.count
  have point (z : Ω) (s : S) :
      (if R z s then F (z,s)+c else 0)=
      (if R z s then F (z,s) else 0)+c*(if R z s then (1:ℝ) else 0) := by
    by_cases hs : R z s <;> simp [hs]
  have sumEq (z : Ω) :
      (∑ s : S, if R z s then F (z,s)+c else 0)=
      (∑ s : S, if R z s then F (z,s) else 0)+c*(∑ s : S, if R z s then (1:ℝ) else 0) := by
    simp_rw [point]
    rw [sum_add_distrib, ←mul_sum]
  simp_rw [sumEq]
  rw [P.mean_add,P.mean_scale]

/-- A last-active search repeats its literal rank draws on one
resident Main field. The bad residents and retry exhaustion are
charged together under the original marked field law. -/
theorem retry (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : A_10 ≤ (B:ℝ)) (bhi : (B:ℝ) ≤ 24/25) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime],n+2=degree N → 2 < q →
    LatePrivateCutoffs.units B N < q → log (q:ℝ) ≤ (97/100:ℝ)*H N →
    let M := height delta_10 N
    let y := alphabet delta_10 1000 N
    (∀ l : ℕ,l.Prime → l ≤ y → ¬l∣N) →
    ∀ {g : Polynomial (ZMod 2)},Irreducible g → g.Monic → g.natDegree=n+2 →
    ∀ (family : BaseFamily N n M g) (large : 64 ≤ N.size) (env : 0 < envSize M) (k : ℕ),
    exp (((B:ℝ)-1/20000)*H N) ≤ (k:ℝ) →
    let f := fun Q r=>family.form Q r
    let A := law N B large env
    PhysicalRootedLaw.count A (PhysicalRootedLaw.mark (q:=q) f)
      (fun z=>(1-rankSuccess B N n q z.1.1.1 z.1.1.2 z.2 (f z.1.1.1 z.1.1.2)
        (PhysicalFiniteSampler.decode (n+2) z.1.2))^k) ≤ 3*(17+72*varianceFactor)*(D N)^(-7*IntegerInputScales.B N)+3*exp (-(K*H N)) := by
  filter_upwards [Wave3GMainFloorResidentMass.mass rh grh blo bhi,
    Wave3GMainResidentRank.physical rh blo,Wave3GMainResidentRank.retry blo K,
    Wave3GMainFloorParams.bounds blo bhi,Wave3GMainRetimedMarkMass.mark_mass]
    with N resident rank retries params mass
  intro n q prime deg q2 qmin qlog M y rough g irr mon bd family large env k kFloor f A
  let δ := delta_10
  let V := alphabet δ (searchWidth (B:ℝ)) N
  let dFloor := exp (-(((1/δ+δ*searchWidth (B:ℝ)+Wave3GMainTerminalRoom.mainNoiseRate)/(3*(B:ℝ))+1/1000)*H N))
  let θ := (childReference q y M V/4)*dFloor
  let Z := fun Q r s x=>∑v∈childBox q y M V Q r s,testValue B N n q Q r (f Q r) v x
  let bad := fun z : PhysicalRootedLaw.Tape×ZMod q=>Z z.1.1.1 z.1.1.2 z.2
    (PhysicalFiniteSampler.decode (n+2) z.1.2)<θ
  let failure := fun z : PhysicalRootedLaw.Tape×ZMod q=>
    (1-rankSuccess B N n q z.1.1.1 z.1.1.2 z.2 (f z.1.1.1 z.1.1.2)
      (PhysicalFiniteSampler.decode (n+2) z.1.2))^k
  let mark := PhysicalRootedLaw.mark (q:=q) f
  obtain ⟨qlo,qt,_,_,_⟩ := params q qmin qlog
  have comp (z : PhysicalRootedLaw.Tape) (hz : z∈A.support) (s : ZMod q) (hit : mark z s) :
      failure (z,s) ≤ (if bad (z,s) then (1:ℝ) else 0)+exp (-(K*H N)) := by
    let Q := z.1.1
    let r := z.1.2
    let x := PhysicalFiniteSampler.decode (n+2) z.2
    let p := rankSuccess B N n q Q r s (f Q r) x
    obtain ⟨p0,p1⟩ := rank01 B N n q Q r s (f Q r) x
    have v : (0:ℝ) ≤ 1-p := sub_nonneg.mpr p1
    by_cases low : bad (z,s)
    · rw [ite_eq_left low]
      exact (pow_le_one₀ v (sub_le_self _ p0)).trans (le_add_of_nonneg_right (exp_pos _).le)
    · rw [ite_eq_right low,zero_add]
      have hA : z.1∈(fieldPrimes M)×ˢ(offsets M) := (mem_sigma.mp hz).1
      obtain ⟨hQ,hr⟩ := mem_product.mp hA
      have len : z.2.length=n+2 := by
        have a := (LateMainSourceWordSupport.word (sigma_pos B large)
          ((by decide : 0 < 64).trans_le large) (degree N) (mem_sigma.mp hz).2).1
        exact a.trans deg.symm
      have reaches := (FifthIncomingDebit.markSupport (f Q r) s hit.1 len).mp hit
      have norm : x∈FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s := reaches.2
      have qlo' : alphabet delta_10 (94/100) N ≤ q := by
        convert qlo using 2
        norm_num
      have pay := rank (cut:=2^base N B) qlo' qlog hQ hr s hit.1 (f Q r) x norm
        (le_of_not_gt low)
      exact retries k p p1 kFloor pay
  have bound := countMono A mark failure (fun z=>(if bad z then 1 else 0)+exp (-(K*H N))) comp
  have first := resident deg q2 qmin qlog rough irr mon bd family large env
  have total := mass B large env n q deg q2 qt f
  rw [countAddConst] at bound
  exact bound.trans ((add_le_add first (mul_le_mul_of_nonneg_left total (exp_pos _).le)).trans_eq (by ring))

/-- The error at a final active parent fits the same debit used
by the reached-band aggregation. -/
theorem debit (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : A_10 ≤ (B:ℝ)) (bhi : (B:ℝ) ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime],n+2=degree N → 2<q →
    LatePrivateCutoffs.units B N<q → log (q:ℝ) ≤ (97/100:ℝ)*H N →
    let M := height delta_10 N
    let y := alphabet delta_10 1000 N
    (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
    ∀ {g : Polynomial (ZMod 2)},Irreducible g → g.Monic → g.natDegree=n+2 →
    ∀ (family : BaseFamily N n M g) (large : 64≤N.size) (env : 0<envSize M) (k : ℕ),
    exp (((B:ℝ)-1/20000)*H N) ≤ (k:ℝ) →
    let f := fun Q r=>family.form Q r
    let A := law N B large env
    PhysicalRootedLaw.count A (PhysicalRootedLaw.mark (q:=q) f)
      (fun z=>(1-rankSuccess B N n q z.1.1.1 z.1.1.2 z.2 (f z.1.1.1 z.1.1.2)
        (PhysicalFiniteSampler.decode (n+2) z.1.2))^k) ≤ (D N)^(-6*IntegerInputScales.B N) := by
  let C := 3*(17+72*varianceFactor)+3
  filter_upwards [retry rh grh blo bhi 1,OriginalWeightedExcess.exponentialReserve 7 0 1
    (by norm_num) (by norm_num) (by norm_num),Dtop.eventually_ge_atTop C,schedule 1]
    with N retries expPay cD geo
  intro n q prime deg q2 qmin qlog M y rough g irr mon bd family large env k kFloor f A
  let b := IntegerInputScales.B N
  have d1 : 1 ≤ D N := (by norm_num : (1:ℝ) ≤ 8000000).trans geo.1
  have d0 : 0 < D N := zero_lt_one.trans_le d1
  have b1 : 1 ≤ b := geo.2.2.2.2.1
  have reserve : C ≤ (D N)^b := cD.trans
    ((rpow_one (D N)).symm.le.trans (rpow_le_rpow_of_exponent_le d1 b1))
  have e : exp (-(1*H N)) ≤ (D N)^(-7*b) := by
    rw [show -7*b=-(7*b) by ring,show -(1*H N)=(-1)*H N by ring]
    simpa only [add_zero] using expPay
  refine (retries deg q2 qmin qlog rough irr mon bd family large env k kFloor).trans ?_
  calc
    _ ≤ C*(D N)^(-7*b) := by
      unfold C
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e (by norm_num))
    _ ≤ (D N)^b*(D N)^(-7*b) := mul_le_mul_of_nonneg_right reserve (rpow_nonneg d0.le _)
    _ = (D N)^(-6*b) := by rw [←rpow_add d0]; congr 1; ring

end Wave3GMainFloorRetry

#print axioms Wave3GMainFloorRetry.retry
#print axioms Wave3GMainFloorRetry.debit
