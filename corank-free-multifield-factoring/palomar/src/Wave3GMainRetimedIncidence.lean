/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainTopRetimedRational
public import MainRoutedEarlyIncidence
import all MainRoutedEarlyIncidence

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedIncidence

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation
open FifthSourceIncidence (pointSlope)
open scoped Classical Topology BigOperators

set_option maxRecDepth 16000
set_option maxHeartbeats 5500000

def ordinaryPoints (n y z M V p Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (xs : List (Option ℤ)) : Finset (ℕ×ℕ) :=
  if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) then
    (points y M V p Q r).filter (fun v=>SmoothIntervals.smooth z
      (FifthOwnFieldCount.fieldValue n Q r f v (PhysicalFiniteSampler.decode (n+2) xs)))
  else ∅

theorem chargedPoint {N n p q P Q r y z M V : ℕ} [Fact q.Prime]
    (hp : p ∈ sourcePrimes P) (hQ : Q ∈ fieldPrimes M) (hr : r ∈ offsets M)
    (qQ : q < Q) (qV : q ≤ V/2) (qN : ¬q∣N)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    {xs : List (Option ℤ)} (len : xs.length=n+2) {v : ℕ×ℕ}
    (hv : v ∈ ordinaryPoints n y z M V p Q r f xs)
    (dv : q∣FieldIncidences.norm (sampledForm Q r f xs) v) :
    let s := pointSlope q v
    marked Q r f s xs ∧ v ∈ sourcePoints q y M V P Q r s ∧
      FifthSourceIdealPair.rationalHeight Q r v ∈ taggedNumerators q y M V p ∧
      sourcePointTest q z Q r f s v xs=1 := by
  intro s
  have complete : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs) := by
    by_contra h
    simp only [ordinaryPoints,ite_eq_right h,Finset.notMem_empty] at hv
  have parts : v ∈ points y M V p Q r ∧
      SmoothIntervals.smooth z
        (FifthOwnFieldCount.fieldValue n Q r f v (PhysicalFiniteSampler.decode (n+2) xs)) := by
    simpa only [ordinaryPoints,ite_eq_left complete,mem_filter] using hv
  obtain ⟨rv,sm0⟩ := parts
  change v ∈ points y M V p Q r at rv
  have phys := by
    with_reducible
      exact @physical y M V p Q r
        (sourcePrimeData hp).1.pos hQ hr v rv
  obtain ⟨_,_,_,_,hb,k,hk,eq⟩ := phys
  have bq := primeCoprime Fact.out (denominatorData hb).1 (qV.trans_lt (denominatorData hb).2.1)
  have qq := primeCoprime Fact.out (fieldPrimeData hQ).1 qQ
  have root : FieldIncidences.isRoot (sampledForm Q r f xs) q s.val :=
    (FieldIncidences.rootAtSlope _ v bq.symm).mp dv
  have adm := completedRootAdmissible f qq.symm qN anchor s xs len root
  have nones : none ∉ xs := by
    rw [complete]
    intro h
    obtain ⟨i,e⟩ := List.mem_ofFn.mp h
    exact Option.some_ne_none _ e
  have b0 : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr bq.symm).ne_zero
  have sl : (v.1:ZMod q)=s*(v.2:ZMod q) := by
    change (v.1:ZMod q)=((v.1:ZMod q)*(v.2:ZMod q)⁻¹)*(v.2:ZMod q)
    rw [mul_assoc,ZMod.inv_mul_of_unit _ (isUnit_iff_ne_zero.mpr b0),mul_one]
  have kq : k.Coprime q := by
    apply Nat.Coprime.symm
    apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
    intro kd
    have kz := (ZMod.natCast_eq_zero_iff k q).mpr kd
    have e := congrArg (fun a : ℕ => (a:ZMod q)) eq
    push_cast at e
    rw [kz,mul_zero,add_zero,sl,←mul_assoc] at e
    exact adm (mul_right_cancel₀ b0 e.symm)
  have hk' : k ∈ tagNumerators q y M V p := by
    obtain ⟨h,smooth,_⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨h,smooth,kq⟩
  have height : FifthSourceIdealPair.rationalHeight Q r v=p*k := by
    unfold FifthSourceIdealPair.rationalHeight
    rw [←eq,Nat.add_sub_cancel_left]
  have tag : FifthSourceIdealPair.rationalHeight Q r v ∈ taggedNumerators q y M V p :=
    mem_image.mpr ⟨k,hk',height.symm⟩
  have point : v ∈ sourcePoints q y M V P Q r s := by
    simp only [points,FifthOwnRationalPopulation.dens,RationalPointInverse.raw,mem_filter] at rv
    simp only [sourcePoints,RationalPointInverse.raw,mem_filter]
    with_reducible refine ⟨rv.1,?_,?_,sl⟩
    · change FifthSourceIdealPair.rationalHeight Q r v / 1 ∈ pooledNumerators q y M V P
      rw [Nat.div_one]
      exact mem_biUnion.mpr ⟨p,hp,tag⟩
    · change Q*v.1+1*(FifthSourceIdealPair.rationalHeight Q r v/1)=r*v.2
      simpa only [Nat.div_one,one_mul,height] using eq
  have sm : SmoothIntervals.smooth z (FieldIncidences.norm (sampledForm Q r f xs) v) := by
    simpa only [FifthOwnFieldCount.fieldValue,←complete,FieldIncidences.norm] using sm0
  have sm' := Nat.mem_smoothNumbers_of_dvd sm (Nat.div_dvd_of_dvd dv)
  have mark : marked Q r f s xs := by
    unfold marked
    exact ⟨adm,nones,root⟩
  with_reducible refine ⟨mark,point,tag,?_⟩
  rw [sourcePointTest,ite_eq_left ⟨nones,root,dv,sm'⟩]



def lostPoints {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (n y z M V p Q r : ℕ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :=
  (ordinaryPoints n y z M V p Q r f xs).filter (fun v =>
    ∃i, q i∣FieldIncidences.norm (sampledForm Q r f xs) v ∧ bad i Q r (pointSlope (q i) v) xs)

def rawLoss {ι : Type*} (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (n y z M V P Q r : ℕ) (τ : ℕ→ℝ) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  ∑p ∈ sourcePrimes P, (lostPoints q bad n y z M V p Q r f xs).card/((sourcePrimes P).card*τ p)

def load {n q : ℕ} [NeZero q] (y z M V P : ℕ) (τ : ℕ→ℝ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) :
    ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ :=
  sourceLoad y z M V P f
    (fun Q r _ => sourceWeight q y M V P Q r
      τ (fun _ _ _ => True))

def originalLoss {ι : Type*} (u : Sampler) (q : ι→ℕ)
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    (n y z M V P : ℕ) (τ : ℕ→ℝ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) : ℝ :=
  originalMean M (fun Q r => SamplerTransfer.vector u.mean (n+2)
    (rawLoss q bad n y z M V P Q r τ (f Q r)))

def incomingDebit {n q : ℕ} [NeZero q] (u : Sampler) (y z M V P : ℕ) (τ : ℕ→ℝ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : ℕ→ℕ→ZMod q→List (Option ℤ)→Prop) : ℝ :=
  markedMean u M f (fun Q r t xs => if bad Q r t xs then load y z M V P τ f Q r t xs else 0)

theorem pointwise {ι : Type*} [Fintype ι] (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop)
    {N n P Q r y z M V : ℕ} (τ : ℕ→ℝ) (hQ : Q ∈ fieldPrimes M) (hr : r ∈ offsets M)
    (yp : y ≤ P) (qQ : ∀i,q i < Q) (qV : ∀i,q i ≤ V/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p ∈ sourcePrimes P,0 ≤ τ p)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(N:ℤ))
    (xs : List (Option ℤ)) (len : xs.length=n+2) :
    rawLoss q bad n y z M V P Q r τ f xs ≤ ∑i,∑t : ZMod (q i),
      if marked Q r f t xs then
        if bad i Q r t xs then load y z M V P τ (fun _ _ => f) Q r t xs else 0
      else 0 := by
  let B := sourcePrimes P
  let S := fun p => lostPoints q bad n y z M V p Q r f xs
  let weight (p : ℕ) := (1:ℝ)/(B.card*τ p)
  let T := fun i (t : ZMod (q i)) => sourcePoints (q i) y M V P Q r t
  let g := fun i (t : ZMod (q i)) p v =>
    if v ∈ T i t ∧ FifthSourceIdealPair.rationalHeight Q r v ∈ taggedNumerators (q i) y M V p ∧
      marked Q r f t xs ∧ bad i Q r t xs then
      weight p*sourcePointTest (q i) z Q r f t v xs
    else 0
  have nonneg (i : ι) (t : ZMod (q i)) (p : ℕ) (hp : p ∈ B) (v : ℕ×ℕ) : 0 ≤ g i t p v := by
    dsimp only [g]
    split
    · exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (τ0 p hp)))
        (sourcePointUnit f t v xs).1
    · exact le_rfl
  have witness (p : ℕ) (hp : p ∈ B) (v : ℕ×ℕ) (hv : v ∈ S p) :
      weight p ≤ ∑i,∑t,g i t p v := by
    simp only [S,lostPoints,mem_filter] at hv
    obtain ⟨point,i,dv,fail⟩ := hv
    let t := pointSlope (q i) v
    have ch := by
      with_reducible
        exact @chargedPoint N n p (q i) P Q r y z M V (inferInstance) hp hQ hr
          (qQ i) (qV i) (qN i) f anchor xs len v point dv
    obtain ⟨hit,pooled,tag,test⟩ := ch
    have yes : v ∈ T i t ∧
        FifthSourceIdealPair.rationalHeight Q r v ∈ taggedNumerators (q i) y M V p ∧
        marked Q r f t xs ∧ bad i Q r t xs := ⟨pooled,tag,hit,fail⟩
    have eq : g i t p v=weight p := by
      dsimp only [g]
      rw [ite_eq_left yes,test,mul_one]
    rw [←eq]
    have first : g i t p v ≤ ∑s : ZMod (q i),g i s p v :=
      single_le_sum (fun s _ => nonneg i s p hp v) (mem_univ t)
    exact first.trans (single_le_sum (f:=fun k => ∑s : ZMod (q k),g k s p v)
      (fun k _ => sum_nonneg (fun s _ => nonneg k s p hp v)) (mem_univ i))
  have combine (i : ι) (t : ZMod (q i)) :
      (∑p ∈ B,∑v ∈ T i t,g i t p v)=
        if marked Q r f t xs then
          if bad i Q r t xs then load y z M V P τ (fun _ _ => f) Q r t xs else 0
        else 0 := by
    by_cases hit : marked Q r f t xs
    · by_cases fail : bad i Q r t xs
      · simp only [ite_eq_left hit,ite_eq_left fail,load,sourceLoad]
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro v hv
        have geometry : v ∈ sourcePoints (q i) y M V P Q r t := by
          with_reducible exact hv
        simp only [sourcePoints,RationalPointInverse.raw,mem_filter] at geometry
        have num :
            FifthSourceIdealPair.rationalHeight Q r v/1 ∈ pooledNumerators (q i) y M V P :=
          geometry.2.1
        rw [Nat.div_one] at num
        obtain ⟨p,hp,tag⟩ := mem_biUnion.mp num
        rw [sourceWeightValue yp _ _ v xs hp tag,ite_eq_left trivial,sum_eq_single p]
        · have hvT : v ∈ T i t := hv
          simp only [g,hvT,tag,hit,fail,and_true,ite_true,weight,B]
        · intro other ho ne
          have wrong : FifthSourceIdealPair.rationalHeight Q r v ∉ taggedNumerators (q i) y M V other :=
            fun h => disjoint_left.mp (taggedDisjoint (q:=q i) (M:=M) (V:=V) yp ho hp ne) h tag
          simp only [g,wrong,false_and,and_false,ite_false]
        · exact fun no => (no hp).elim
      · simp [g,hit,fail]
    · simp [g,hit]
  calc
    _ = ∑p ∈ B,∑_v ∈ S p,weight p := by
      unfold rawLoss
      refine sum_congr rfl (fun p _ => ?_)
      simp [S,weight,B,div_eq_mul_inv]
    _ ≤ ∑p ∈ B,∑v ∈ S p,∑i,∑t,g i t p v := sum_le_sum (fun p hp => sum_le_sum (witness p hp))
    _ = ∑p ∈ B,∑i,∑v ∈ S p,∑t,g i t p v := sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑i,∑p ∈ B,∑v ∈ S p,∑t,g i t p v := sum_comm
    _ = ∑i,∑p ∈ B,∑t,∑v ∈ S p,g i t p v := sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
    _ = ∑i,∑t,∑p ∈ B,∑v ∈ S p,g i t p v := sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑i,∑t,∑p ∈ B,∑v ∈ T i t,g i t p v := by
      apply sum_le_sum; intro i _
      apply sum_le_sum; intro t _
      apply sum_le_sum; intro p hp
      have extra : (∑v ∈ S p,g i t p v) ≤ ∑v ∈ S p∪T i t,g i t p v :=
        sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₁ := S p) (s₂ := T i t)) (fun v _ _ => nonneg i t p hp v)
      refine extra.trans_eq ((sum_subset (Finset.subset_union_right (s₁ := S p) (s₂ := T i t)) (fun v _ hv => ?_)).symm)
      simp only [g,hv,false_and,ite_false]
    _ = _ := sum_congr rfl (fun i _ => sum_congr rfl (fun t _ => combine i t))

theorem averaged {ι : Type*} [Fintype ι] (u : Sampler) (q : ι→ℕ) [∀i,Fact (q i).Prime]
    (bad : ∀i,ℕ→ℕ→ZMod (q i)→List (Option ℤ)→Prop) {N n P y z M V : ℕ} (τ : ℕ→ℝ)
    (yp : y ≤ P) (qQ : ∀Q ∈ fieldPrimes M,∀i,q i < Q)
    (qV : ∀i,q i ≤ V/2) (qN : ∀i,¬q i∣N)
    (τ0 : ∀p ∈ sourcePrimes P,0 ≤ τ p)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (anchor : ∀Q ∈ fieldPrimes M,∀r ∈ offsets M,
      FieldIncidences.evaluation (f Q r) (r,Q)=(N:ℤ)) :
    originalLoss u q bad n y z M V P τ f ≤ ∑i,incomingDebit u y z M V P τ f (bad i) := by
  have onLength (d : ℕ) (f g : List (Option ℤ)→ℝ) (h : ∀xs,xs.length=d → f xs ≤ g xs) :
      SamplerTransfer.vector u.mean d f ≤ SamplerTransfer.vector u.mean d g := by
    induction d generalizing f g with
    | zero => exact h [] rfl
    | succ d ih =>
      change u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => f (z::xs))) ≤ 
        u.mean (fun z => SamplerTransfer.vector u.mean d (fun xs => g (z::xs)))
      exact u.mono _ _ (fun z => ih _ _ (fun xs hx => h (z::xs) (by simp [hx])))
  calc
    _ ≤ originalMean M (fun Q r => SamplerTransfer.vector u.mean (n+2) (fun xs =>
      ∑i,∑t : ZMod (q i),if marked Q r (f Q r) t xs then
        if bad i Q r t xs then load y z M V P τ f Q r t xs else 0
      else 0)) := by
        apply originalMono
        intro Q hQ r hr
        apply onLength
        intro xs len
        exact pointwise q bad τ hQ hr yp (qQ Q hQ) qV qN τ0 (f Q r) (anchor Q hQ r hr) xs len
    _ = _ := by
      simp_rw [vectorSum]
      rw [originalSum]
      simp_rw [incomingDebit,markedMean,vectorSum]


end Wave3GMainRetimedIncidence

#print axioms Wave3GMainRetimedIncidence.averaged
