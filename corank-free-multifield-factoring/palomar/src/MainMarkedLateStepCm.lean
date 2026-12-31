/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedErasureExchangeCm
public import MainMarkedOwnMassCm
public import Batteries.Tactic.OpenPrivate
import all MainMarkedErasureExchangeCm

@[expose] public section

/-! The actual late parent failure mask from its ordinary count and
clean-count gate is bounded by the next marked child mass. -/
noncomputable section
namespace MainMarkedLateStepCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open FifthWindowCase (topBits)
open Wave3GPrivateTenMainInputs (law degree fieldHeight width sigma)
open MainRetimedMarkedReserveCm (level step)
open MainRetimedCutRecurrenceCm (base)
open MainMarkedLateTotalErasureCm (Key)
open MainMarkedErasureExchangeCm (badNat)
open MainMarkedLateParentPaymentCm (loss)
open MainMarkedFibreParentMeanCm (constant)
open MainMarkedOctaveNormalizationCm (weight)
open OriginalSignedRootTape (finiteMean)
open private residueSum from MainMarkedErasureExchangeCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 10800000

def own {N n p : ℕ} (B : ℚ) (e e' Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (s : ZMod p) (xs : List (Option ℤ)) : Prop :=
  MainMarkedOwnMassCm.bad (N:=N) B (rationalCutoff N) (2^e') (fieldHeight N) (width N B e) Q r f s
    (PhysicalFiniteSampler.decode (n+2) xs)

def center {N n p : ℕ} (B : ℚ) (e e' Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod p) : ℝ :=
  finiteMean N.size (sigma N B) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    (MainMarkedCountTailCm.count (y:=rationalCutoff N) (cut:=2^e') (M:=fieldHeight N) (V:=width N B e) (Q:=Q) (r:=r) f s)

theorem step_paid (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ} (j : ℕ),
      let e := level N B j
      let e' := level N B (j+1)
      let M := fieldHeight N
      n+2=degree N → 6≤j → e'≠base N B →
      (∀ q : Key B N e',4≤q.val ∧ ¬q.val∣N) →
      (∀ k∈Ico e' e,∀ p∈CompleteBandMoment.band (2^k),2 < p ∧ LatePrivateCutoffs.units B N < p) →
      (∀ p : ℕ,p.Prime → p≤rationalCutoff N → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64≤N.size) (env : 0<envSize M),
      ∀ bad : ∀ q : Key B N e',ℕ→ℕ→ZMod q.val→List (Option ℤ)→Prop,
      let f := fun Q r=>family.form Q r
      let J := Ico e' e
      let P := law N B big env
      let Mbad := fun q : Key B N e' => PhysicalRootedLaw.count P (PhysicalRootedLaw.mark (q:=q.val) f)
        (fun z=>if bad q z.1.1.1 z.1.1.2 z.2 z.1.2 then 1 else 0)
      let parent := fun (z : PhysicalRootedLaw.Tape) (p t : ℕ) =>
        let Q := z.1.1
        let r := z.1.2
        let xs := z.2
        let s := (t:ZMod p)
        if marked Q r (f Q r) s xs ∧
          (own (N:=N) B e e' Q r (f Q r) s xs ∨
            center (N:=N) B e e' Q r (f Q r) s/4 < loss B N e e' Q r (f Q r) s xs (badNat bad Q r xs)) then
          1/(p:ℝ) else 0
      P.mean (fun z=>∑k∈J,∑p∈CompleteBandMoment.band (2^k),∑t∈range p,parent z p t)≤
        54*(J.card:ℝ)*(D N)^(-6*IntegerInputScales.B N+3)+
        (4/constant)*((D N)^(18135:ℝ)*(∑q : Key B N e',Mbad q/q.val)+(D N)^(-3*IntegerInputScales.B N+3)) := by
  have lq : (9508/10000:ℚ)≤B :=
    (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo)
  filter_upwards [MainMarkedLateTotalErasureCm.paid rh grh lo hi,MainMarkedLateParentPaymentCm.reached rh grh lo hi,
    MainMarkedOwnMassCm.mass rh grh lo hi,MainMarkedOctaveLevelCm.geometry lq hi,MainMarkedHarmonicCm.rate,geometry]
    with N erase payment owns levels harmonic geo
  intro n j e e' M deg j6 regular kids parents rough b irr mon bd family big env bad f J P Mbad parent
  let A := fun (z : PhysicalRootedLaw.Tape) (p t : ℕ) =>
    if marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 ∧ own (N:=N) B e e' z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 then
      1/(p:ℝ) else 0
  let T := fun (z : PhysicalRootedLaw.Tape) (p t : ℕ) =>
    if marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 then
      weight N e e' B p*loss B N e e' z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 (badNat bad z.1.1 z.1.2 z.2)
    else 0
  let total := fun (g : PhysicalRootedLaw.Tape→ℕ→ℕ→ℝ) z=>
    ∑k∈J,∑p∈CompleteBandMoment.band (2^k),∑t∈range p,g z p t
  let C := 4/constant
  have C0 : 0≤C := by unfold C constant AuxiliaryOuterBand.factor; positivity
  obtain ⟨link,elo,later,top,first,drop,yl,yh,yv,eh⟩ := levels j j6 regular
  let fast := BitPrivateNumberSchedule.high N e
  change e'=step N B e fast at link
  have info (k : ℕ) (hk : k∈J) (p : ℕ) (hp : p∈CompleteBandMoment.band (2^k)) :
      p.Prime ∧ p≤2^e ∧ 2^e'<p := by
    have ints := mem_Ico.mp hk
    obtain ⟨a,prime⟩ := mem_filter.mp hp
    have hi : 2*2^k≤2^e := by rw [mul_comm (2:ℕ),←pow_succ]; exact Nat.pow_le_pow_right (by decide) ints.2
    exact ⟨prime,(mem_Ioc.mp a).2.trans hi,
      (Nat.pow_le_pow_right (by decide) ints.1).trans_lt (mem_Ioc.mp a).1⟩
  have point (z : PhysicalRootedLaw.Tape) (hz : z∈P.support) (k : ℕ) (hk : k∈J)
      (p : ℕ) (hp : p∈CompleteBandMoment.band (2^k)) (t : ℕ) : parent z p t≤A z p t+C*T z p t := by
    obtain ⟨address,_⟩ := mem_sigma.mp hz
    obtain ⟨hQ,hr⟩ := mem_product.mp address
    obtain ⟨prime,upper,active⟩ := info k hk p hp
    obtain ⟨p2,above⟩ := parents k hk p hp
    let _ : Fact p.Prime := ⟨prime⟩
    let X := own (N:=N) B e e' z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2
    let erased := loss B N e e' z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 (badNat bad z.1.1 z.1.2 z.2)
    let Y := center (N:=N) B e e' z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p)/4 < erased
    let mark := marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2
    have T0 : 0≤C*T z p t := mul_nonneg C0 (by
      unfold T
      split
      · exact mul_nonneg (MainMarkedPhysicalErasureCm.weight_nonneg _ _ _ _ _) (sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>by split <;> positivity)))
      · exact le_rfl)
    by_cases rooted : mark
    · have debit := payment j deg j6 p2 upper above active regular rough hQ hr (t:ZMod p) rooted.1
        irr mon bd family big z.2 (badNat bad z.1.1 z.1.2 z.2)
      change (if mark ∧ ¬X ∧ Y then 1/(p:ℝ) else 0)≤(if mark then C*weight N e e' B p*erased else 0) at debit
      change (if mark ∧ (X ∨ Y) then 1/(p:ℝ) else 0)≤(if mark ∧ X then 1/(p:ℝ) else 0)+C*T z p t
      by_cases x : X
      · simpa only [rooted,x,true_or,true_and,ite_true] using le_add_of_nonneg_right T0
      · have shown : T z p t=weight N e e' B p*erased := ite_eq_left rooted
        rw [shown]
        simpa only [rooted,x,true_and,false_or,not_false_eq_true,and_false,ite_true,ite_false,zero_add,mul_assoc] using debit
    · change (if mark ∧ (X ∨ Y) then 1/(p:ℝ) else 0)≤(if mark ∧ X then 1/(p:ℝ) else 0)+C*T z p t
      simpa only [rooted,false_and,ite_false,zero_add] using T0
  have lift := P.mono (f:=total parent) (g:=fun z=>total A z+C*total T z) (fun z hz=>by
    unfold total
    simp only [mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun k hk=>sum_le_sum (fun p hp=>sum_le_sum (fun t _=>point z hz k hk p hp t))))
  rw [P.mean_add,P.mean_scale] at lift
  have equality : total T = (fun z=>∑q : Key B N e',∑s : ZMod q.val,MainMarkedPhysicalErasureCm.raw B N e e' J f (bad q) z s) := by
    funext z
    exact MainMarkedErasureExchangeCm.raw_eq B e e' J f bad z
  rw [equality] at lift
  have erasure := erase j deg j6 regular kids rough irr mon bd family big env bad
  have ownBudget (k : ℕ) (hk : k∈J) (p : ℕ) (hp : p∈CompleteBandMoment.band (2^k)) :
      P.mean (fun z=>∑t∈range p,A z p t)≤(54*(D N)^(-6*IntegerInputScales.B N))/p := by
    obtain ⟨prime,upper,active⟩ := info k hk p hp
    obtain ⟨p2,above⟩ := parents k hk p hp
    let _ : Fact p.Prime := ⟨prime⟩
    have h := owns j deg j6 p2 upper
      (upper.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) first)) above (link ▸ active) (link ▸ regular)
      rough irr mon bd family big env
    let F := fun z : PhysicalRootedLaw.Tape×ZMod p =>
      if own (N:=N) B e e' z.1.1.1 z.1.1.2 (f z.1.1.1 z.1.1.2) z.2 z.1.2 then (1:ℝ) else 0
    have aux : P.mean (fun z=>∑t∈range p,A z p t)=
        (1/(p:ℝ))*PhysicalRootedLaw.count P (PhysicalRootedLaw.mark f) F := by
      unfold PhysicalRootedLaw.count
      rw [←P.mean_scale]
      apply P.congr
      intro z _
      rw [mul_sum,←residueSum p]
      apply sum_congr rfl
      intro t _
      unfold A F PhysicalRootedLaw.mark
      by_cases m : marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 <;>
        by_cases h : own (N:=N) B e e' z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 <;>
        simp [m,h]
    rw [aux]
    have h' : PhysicalRootedLaw.count P (PhysicalRootedLaw.mark f) F≤54*(D N)^(-6*IntegerInputScales.B N) := by
      simpa only [F,own,link] using h
    exact (mul_le_mul_of_nonneg_left h' (div_nonneg zero_le_one (Nat.cast_nonneg _))).trans_eq (by ring)
  have ownTotal : P.mean (total A)≤54*(J.card:ℝ)*(D N)^(-6*IntegerInputScales.B N+3) := by
    unfold total
    rw [P.mean_sum]
    have second (k : ℕ) := P.mean_sum (CompleteBandMoment.band (2^k)) (fun p z=>∑t∈range p,A z p t)
    simp_rw [second]
    have c0 : 0≤54*(D N)^(-6*IntegerInputScales.B N) :=
      mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
    have per (k : ℕ) (hk : k∈J) :
        (∑p∈CompleteBandMoment.band (2^k),P.mean (fun z=>∑t∈range p,A z p t))≤
          (54*(D N)^(-6*IntegerInputScales.B N))*(D N)^(3:ℝ) := by
      have cmp := sum_le_sum (fun p hp=>ownBudget k hk p hp)
      have s := harmonic e top (CompleteBandMoment.band (2^k)) (fun p hp=>
        mem_Icc.mpr ⟨(info k hk p hp).1.pos,(info k hk p hp).2.1⟩)
      refine cmp.trans ?_
      have shape : (∑p∈CompleteBandMoment.band (2^k),(54*(D N)^(-6*IntegerInputScales.B N))/p)=
          (54*(D N)^(-6*IntegerInputScales.B N))*(∑p∈CompleteBandMoment.band (2^k),(1:ℝ)/p) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _=>by ring)
      rw [shape]
      exact mul_le_mul_of_nonneg_left s c0
    refine (sum_le_sum per).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,←mul_assoc,←mul_assoc,(mul_comm (J.card:ℝ) 54),mul_assoc,mul_assoc,
      ←rpow_add (zero_lt_one.trans_le geo.1)]
    ring
  exact lift.trans (add_le_add ownTotal (mul_le_mul_of_nonneg_left erasure C0))

end MainMarkedLateStepCm

#print axioms MainMarkedLateStepCm.step_paid
