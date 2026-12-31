/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GActivatedSource
public import Wave3GPhysicalSourceObs
public import Wave3GPeelingRanges

@[expose] public section

noncomputable section
namespace Wave3GSourcePointDebit

open Real Filter Finset IntegerInputScales FiniteExpectation
open FifthIncoming FifthChildAlgebra AuxiliaryPrintedScales
open Coppersmith CoppersmithUnaryPeeling
open scoped Classical Topology
set_option maxHeartbeats 4600000
set_option maxRecDepth 15500

theorem taggedGeometry {y M V p Q r : ℕ} (pp : p.Prime)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) {v : ℕ×ℕ}
    (hv : v∈FifthOwnRationalPopulation.points y M V p Q r) :
    PointData 1 (max p y) M V Q r 0 v ∧ (p:ℤ)∣(r:ℤ)*v.2-(Q:ℤ)*v.1 := by
  obtain ⟨ap,ab,cp,strip,bd,k,hk,eq⟩ := FifthOwnRationalPopulation.physical pp.pos hQ hr hv
  obtain ⟨kp,lo,hi,sm,_⟩ := tagData pp.pos hk
  have height : FifthSourceIdealPair.rationalHeight Q r v=p*k := by
    change r*v.2-Q*v.1=p*k
    rw [←eq,Nat.add_sub_cancel_left]
  refine ⟨⟨ap,ab,cp,strip,bd,Subsingleton.elim _ _,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [height]; exact Nat.mul_pos pp.pos kp
  · rw [height]; exact eq
  · rwa [height]
  · rwa [height]
  · rw [height]
    apply Nat.mul_mem_smoothNumbers
    · apply Nat.mem_smoothNumbers'.mpr
      intro q qp dvd
      rw [(Nat.prime_dvd_prime_iff_eq qp pp).mp dvd]
      exact (le_max_left p y).trans_lt (Nat.lt_succ_self _)
    · apply Nat.mem_smoothNumbers'.mpr
      exact fun q qp dvd => (Nat.mem_smoothNumbers'.mp sm q qp dvd).trans_le
        (Nat.succ_le_succ (le_max_right p y))
  · have z : (Q:ℤ)*v.1+(p:ℤ)*k=(r:ℤ)*v.2 := by exact_mod_cast eq
    exact ⟨k,by linarith only [z]⟩

private theorem lift_point {q y M V Q r : ℕ} [Fact q.Prime] {v : ℕ×ℕ}
    (h : PointData 1 y M V Q r 0 v) (vd : v.2.Coprime q) :
    PointData q y M V Q r (FieldIncidences.slope q v) v := by
  have dc : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr vd).ne_zero
  refine ⟨h.positive,h.below,h.primitive,h.strip,h.denominator,?_,h.heightPositive,
    h.heightEquation,h.heightLower,h.heightUpper,h.smooth⟩
  unfold FieldIncidences.slope
  rw [ZMod.natCast_zmod_val,mul_assoc,inv_mul_cancel₀ dc,mul_one]

private theorem admissible_of_dvd {n q Q r : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (vd : v.2.Coprime q)
    (unit : IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v))
    (c : Fin (n+2)→ℤ) (dvd : q∣(Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c).natAbs) :
    admissible q Q r (FieldIncidences.slope q v) := by
  intro h
  have dc : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr vd).ne_zero
  have root : (r:ZMod q)*v.2=(Q:ZMod q)*v.1 := by
    have eq := congrArg (fun s : ZMod q => s*(v.2:ZMod q)) h
    rwa [FieldIncidences.slope,ZMod.natCast_zmod_val,mul_assoc,mul_assoc,inv_mul_cancel₀ dc,mul_one] at eq
  have hStep : (q:ℤ)∣FifthSourceUnit.step Q r v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold FifthSourceUnit.step FifthSourceIdealPair.multiplier
    push_cast
    rw [root,mul_comm (Q:ZMod q),sub_self,mul_zero,neg_zero]
  have eq := sampledFormValue (Q:=Q) (r:=r) (a:=v.1) (b:=v.2) f
    (VectorCoefficientLaw.listed c) (by simp [VectorCoefficientLaw.listed])
  have d : (q:ℤ)∣Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v c :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr dvd)
  have dStep : (q:ℤ)∣2*((Q:ℤ)*v.1-(r:ℤ)*v.2) := by
    simpa only [FifthSourceUnit.step,FifthSourceIdealPair.multiplier,dvd_neg] using hStep
  change (q:ℤ)∣FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed c)) v at d
  have df : (q:ℤ)∣FieldIncidences.evaluation f v := by
    rw [eq] at d
    exact (dvd_add_left (dvd_mul_of_dvd_left dStep _)).mp d
  obtain ⟨a,b,eq⟩ := unit
  have one : (q:ℤ)∣1 := eq ▸ dvd_add (dvd_mul_of_dvd_right df _) (dvd_mul_of_dvd_right hStep _)
  have q1 : q∣1 := Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_one] using one)
  exact (Fact.out : q.Prime).ne_one (Nat.dvd_one.mp q1)

/-- The literal source-word loss at an activated child label costs
the conditional density times the actual modular mass, including the
factor 1/q. Nonadmissible labels cannot activate on this unit source. -/
theorem local_debit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {B margin cap ε : ℝ} {step : PeelingStepR}
    (close : b_copp<B) (Bcap : B≤24/25) (mp : 0 < margin)
    (incoming : B ≤ step.pLo) (valid : PeelingStepValidAt B kappa_u eta_copp margin step)
    (cap0 : 0<cap) (ep : 0<ε) (small : ε≤1/20) :
    ∀ᶠ N : ℕ in atTop, ∀ (jp : 0<N.size) (n q y Q r : ℕ) [Fact q.Prime],
      ∀ (v : ℕ×ℕ) (c e : ℕ→ℤ) (J : Finset ℕ) (bad : Prop),
      let W := (step.pHi+B)/2
      let V := alphabet kappa_u W N
      let M := height kappa_u N
      let cut := alphabet kappa_u step.a1 N
      n+2=ActualFieldDegree.degree kappa_u N → 2<q → q≤alphabet kappa_u cap N → q≤cut →
      Q∈fieldPrimes M → r∈offsets M → PointData 1 y M V Q r 0 v → v.2.Coprime q →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree kappa_u N) (r:ℤ) (Q:ℤ)=N →
      (∀j : ℕ,0<j → j≤ActualFieldDegree.degree kappa_u N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      let p := SharedRootDrawCm.coefficientLaw N n jp
      let obs := Wave3GPhysicalSourceObs.observe (Q:=Q) (r:=r) f v
      p.prob (fun xs => Wave3GPhysicalSourceObs.ordinary cut (obs xs) ∧
        q∈Wave3GPhysicalSourceObs.tags J (obs xs) ∧ bad) ≤
      (3/(q:ℝ))*exp (-(((1/kappa_u+kappa_u*W)/(3*step.a1)-2*ε)*H N))*
        (if admissible q Q r (FieldIncidences.slope q v) ∧ bad then 1 else 0) := by
  obtain ⟨fit,_⟩ := Wave3GPeelingRanges.peelingFits (ε:=1/10) close Bcap mp.le le_rfl incoming valid
  have rate : (1/kappa_u+kappa_u*((step.pHi+B)/2))/(3*step.a1)+ε≤966/1000 := by
    linarith only [fit.rate,small]
  filter_upwards [Wave3GActivatedSource.actual rh grh fit.kappaLow fit.kappaHigh fit.widthLow
    fit.cutoffLow fit.cutoffHigh cap0 fit.spectral ep rate fit.lowerRoom] with N localPrice
  intro jp n q y Q r prime v c e J bad W V M cut deg q2 qcap qCut hQ hr gv vd center digits corrected f unit p obs
  let s : ZMod q := FieldIncidences.slope q v
  have sEq : FieldIncidences.slope q v=s.val := by
    dsimp only [s]
    rw [FieldIncidences.slope,ZMod.natCast_zmod_val]
  have inject (xs : List (Option ℤ))
      (h : Wave3GPhysicalSourceObs.ordinary cut (obs xs) ∧ q∈Wave3GPhysicalSourceObs.tags J (obs xs) ∧ bad) :
      admissible q Q r s ∧ Wave3GActivatedSource.activated cut Q r f s v xs := by
    let u := Wave3GPhysicalFibreTape.decode (n+2) xs
    have complete : xs=VectorCoefficientLaw.listed u := by
      by_contra miss
      have gone : obs xs=none := ite_eq_right miss
      rw [gone] at h
      exact h.1
    have view : obs xs=some (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v u) :=
      ite_eq_left complete
    have m := (Wave3GPhysicalSourceObs.tag_data _ _ _ (view ▸ h.2.1)).2.2
    have sm : SmoothIntervals.smooth cut (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v u).natAbs := by
      have hp := h.1
      rw [view] at hp
      exact hp
    refine ⟨admissible_of_dvd f v vd unit u m, (Wave3GActivatedSource.activated_exact cut Q r f s v vd sEq qCut xs).mpr ?_⟩
    have valu : FifthChildPointCase.value 1 Q r f v u =
        (Wave3GAncestorLaw.evaluation (Q:=Q) (r:=r) f v u).natAbs := by
      simp only [FifthChildPointCase.value,Wave3GAncestorLaw.evaluation,Nat.cast_one,Int.ediv_one]
    exact ⟨⟨complete,valu.symm ▸ sm⟩,valu.symm ▸ m⟩
  by_cases good : admissible q Q r s ∧ bad
  · rw [ite_eq_left good,mul_one]
    exact (p.prob_mono (fun xs _ h => (inject xs h).2)).trans
      (localPrice jp n q y Q r s v c e deg q2 qcap good.1 hQ hr
        (by simpa only [s] using lift_point gv vd) center digits corrected unit)
  · rw [ite_eq_right good,mul_zero]
    exact (p.prob_mono (B:=fun _=>False) (fun xs _ h => good ⟨(inject xs h).1,h.2.2⟩)).trans_eq (by simp [Law.prob,Law.mean])

end Wave3GSourcePointDebit

#print axioms Wave3GSourcePointDebit.taggedGeometry
#print axioms Wave3GSourcePointDebit.local_debit
