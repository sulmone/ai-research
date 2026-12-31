/- SPDX-License-Identifier: MIT -/
/- Portions adapted from the Brown formalization, Copyright (c) 2026 Adam Brown. -/
module

public import MainTenSourceRationalShapeCm
public import FifthIncomingNormalization
public import Batteries.Tactic.OpenPrivate
import all FifthIncomingNormalization

@[expose] public section

/-! Normalize reciprocal source weights with the minimum reference of
the same printed octave and the original denominator strip. -/
noncomputable section
namespace MainTenSourceWeightCm

open Filter Finset Real FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (reference rationalCutoff rationalBits nums dens tops rootScale scaleTop topsFloor)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GPrivateTenMainInputs (fieldHeight width)
open private prefixCompare from FifthIncomingNormalization
open scoped Classical Topology BigOperators

set_option autoImplicit false
set_option maxRecDepth 29000
set_option maxHeartbeats 6700000

private theorem endpoints {M V P p t : ℕ} (hp : p∈sourcePrimes P) (ht : t∈sourcePrimes P)
    (pos : 1≤tops M V t) : (tops M V p:ℝ)≤4*(tops M V t:ℝ) := by
  obtain ⟨pp,pl,_⟩ := sourcePrimeData hp
  obtain ⟨tp,_,tu⟩ := sourcePrimeData ht
  let A := (M:ℝ)*V
  let b := A/(8*(p:ℝ))
  let x := A/(8*(t:ℝ))
  have p0 : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have t0 : 0<(t:ℝ) := Nat.cast_pos.mpr tp.pos
  have A0 : 0≤A := by positivity
  have b0 : 0≤b := div_nonneg A0 (by positivity)
  have relation : (t:ℝ)≤2*(p:ℝ) := by exact_mod_cast (show t≤2*p by omega)
  have scale : b≤2*x := by
    dsimp only [b,x]
    rw [←mul_div_assoc,div_le_div_iff₀ (mul_pos (by norm_num) p0) (mul_pos (by norm_num) t0)]
    nlinarith only [mul_le_mul_of_nonneg_left relation (mul_nonneg (by norm_num : (0:ℝ)≤8) A0)]
  have lo := Nat.floor_le b0
  have hi := Nat.lt_floor_add_one x
  have eq : tops M V p=⌊b⌋₊ := topsFloor M V p pp.pos
  have eq' : tops M V t=⌊x⌋₊ := topsFloor M V t tp.pos
  rw [←eq] at lo
  rw [←eq'] at hi
  have one : (1:ℝ)≤tops M V t := Nat.one_le_cast.mpr pos
  linarith only [lo,hi,one,scale]

theorem localCompare (rh : RiemannHypothesis) {B : ℚ} (lo : (9508/10000:ℝ)≤B) (hi : B≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) (P : ℕ),
      let e := levelBits N (route10 i)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      (∀ p∈sourcePrimes P,LatePrivateCutoffs.units B N<p ∧ p≤2^e) →
      ∀ p∈sourcePrimes P,∀ t∈sourcePrimes P,reference y M V p≤64*reference y M V t := by
  obtain ⟨u0,pref⟩ := eventually_atTop.mp ((prefixCompare rh).and (FifthOwnRationalPopulation.numeratorFromRH rh))
  filter_upwards [MainTenSourceRationalShapeCm.geometry lo hi,scaleTop.eventually_ge_atTop (4096*u0)]
    with N shape big
  intro i P e M V y tag p hp t ht
  let Y := log (y:ℝ)
  let X := tops M V p
  let T := tops M V t
  let u := log (X:ℝ)/Y
  let v := log (T:ℝ)/Y
  have hpModel := shape i p (sourcePrimeData hp).1 (tag p hp).1 (tag p hp).2
  have htModel := shape i t (sourcePrimeData ht).1 (tag t ht).1 (tag t ht).2
  have Yp : 0<Y := log_pos (Nat.one_lt_cast.mpr (one_lt_pow₀ (by decide : 1<(2:ℕ))
    (by have w := hpModel.bits; omega)))
  have x0 : 0<X := hpModel.num
  have t0 : 0<T := htModel.num
  have umin : u0≤u := by
    have h := hpModel.lower
    change rootScale N/4096≤u at h
    linarith only [h,big]
  have vmin : u0≤v := by
    have h := htModel.lower
    change rootScale N/4096≤v at h
    linarith only [h,big]
  have Xeq : (X:ℝ)=exp (u*Y) := by dsimp only [u]; rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr x0)]
  have Teq : (T:ℝ)=exp (v*Y) := by dsimp only [v]; rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr t0)]
  have num := (pref u umin).2 (rationalBits N) M V p hpModel.bits hpModel.mesoscale hpModel.window Xeq
  have den := (pref v vmin).2 (rationalBits N) M V t htModel.bits htModel.mesoscale htModel.window Teq
  have psi : SmoothRatios.Ψ y X≤8*SmoothRatios.Ψ y T := by
    by_cases h : T≤X
    · exact (pref u umin).1 (rationalBits N) X T hpModel.bits t0 h (endpoints hp ht t0)
        hpModel.mesoscale hpModel.window Xeq
    · have t : (X:ℝ)≤(T:ℝ) := Nat.cast_le.mpr (le_of_not_ge h)
      have monotone : SmoothRatios.Ψ y X≤SmoothRatios.Ψ y T := by
        unfold SmoothRatios.Ψ
        exact Nat.cast_le.mpr (card_le_card (fun v hv=>Nat.mem_smoothNumbersUpTo.mpr
          ⟨(Nat.mem_smoothNumbersUpTo.mp hv).1.trans (Nat.floor_mono t),(Nat.mem_smoothNumbersUpTo.mp hv).2⟩))
      have positive : 0<SmoothRatios.Ψ y T := SmoothRatios.positive (Nat.one_le_cast.mpr t0)
      linarith only [monotone,positive]
  have cnt : ((nums y M V p).card:ℝ)≤64*(nums y M V t).card := by
    have cap : ((nums y M V p).card:ℝ)≤SmoothRatios.Ψ y X := num.2
    have h : SmoothRatios.Ψ y T/8≤((nums y M V t).card:ℝ) := den.1
    linarith only [cap,h,psi]
  unfold reference
  convert div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cnt (Nat.cast_nonneg ((dens V).card)))
    (Nat.cast_nonneg M) using 1
  ring

theorem pooledUpper {q y M V P : ℕ} (qp : 0<q) (M0 : 0<M) :
    (q:ℝ)*sourceReference q y M V P≤∑p∈sourcePrimes P,reference y M V p := by
  have q0 : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr qp.ne'
  have Mp : (M:ℝ)≠0 := Nat.cast_ne_zero.mpr M0.ne'
  have each (p : ℕ) (hp : p∈sourcePrimes P) :
      (taggedNumerators q y M V p).card≤(nums y M V p).card := by
    rw [taggedCard (sourcePrimeData hp).1.pos]
    apply card_le_card
    intro n hn
    obtain ⟨inBox,hs,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨inBox,hs,by simp⟩
  have allCard : (pooledNumerators q y M V P).card≤∑p∈sourcePrimes P,(nums y M V p).card :=
    card_biUnion_le.trans (sum_le_sum each)
  have cast : ((pooledNumerators q y M V P).card:ℝ)≤∑p∈sourcePrimes P,((nums y M V p).card:ℝ) := by
    exact_mod_cast allCard
  calc
    _ = ((pooledNumerators q y M V P).card:ℝ)*(dens V).card/(M:ℝ) := by
      unfold sourceReference FifthOwnRationalPopulation.dens
      field_simp [q0,Mp]
    _ ≤ (∑p∈sourcePrimes P,((nums y M V p).card:ℝ))*(dens V).card/(M:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right cast (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ = _ := by simp only [reference,sum_div,sum_mul]


theorem normalized {q y M V P : ℕ} (qp : 0<q) (Mp : 0<M) (yp : y≤P)
    (nonempty : (sourcePrimes P).Nonempty) (d c L : ℝ) (d0 : 0<d) (c0 : 0≤c)
    (ratio : c≤L*d) (positive : ∀ p∈sourcePrimes P,0<reference y M V p)
    (compare : ∀ p∈sourcePrimes P,∀ t∈sourcePrimes P,reference y M V p≤64*reference y M V t) :
    let τ := fun p=>reference y M V p*d
    let a := (sourcePrimes P).sup' nonempty (fun p=>(1:ℝ)/((sourcePrimes P).card*τ p))
    0≤a ∧ a*(sourceReference q y M V P*c)≤64*L/q ∧
    ∀ Q r (s : ZMod q) v,v∈sourcePoints q y M V P Q r s → ∀ xs,
      0 ≤ sourceWeight q y M V P Q r τ (fun _ _ _=>True) v xs ∧
      sourceWeight q y M V P Q r τ (fun _ _ _=>True) v xs≤a := by
  intro τ a
  have tags0 : 0<((sourcePrimes P).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  have threshold (p : ℕ) (hp : p∈sourcePrimes P) : 0<τ p := mul_pos (positive p hp) d0
  have cap (p : ℕ) (hp : p∈sourcePrimes P) : (1:ℝ)/((sourcePrimes P).card*τ p)≤a :=
    le_sup' (fun p=>(1:ℝ)/((sourcePrimes P).card*τ p)) hp
  obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup' nonempty (fun p=>(1:ℝ)/((sourcePrimes P).card*τ p))
  change a=1/((sourcePrimes P).card*τ p) at eq
  have a0 : 0≤a := by rw [eq]; exact div_nonneg zero_le_one (mul_nonneg tags0.le (threshold p hp).le)
  refine ⟨a0,?_,fun Q r s v hv xs=>sourceWeightCap yp a0 τ threshold cap (fun _ _ _=>True) s v hv xs⟩
  have bound : (q:ℝ)*sourceReference q y M V P≤((sourcePrimes P).card:ℝ)*(64*reference y M V p) :=
    (pooledUpper (y:=y) (V:=V) (P:=P) qp Mp).trans (by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum (fun t ht=>compare t ht p hp))
  have mul := mul_le_mul bound ratio c0 (mul_nonneg tags0.le
    (mul_nonneg (by norm_num) (positive p hp).le))
  have paid := mul_le_mul_of_nonneg_left mul a0
  apply (le_div_iff₀ (Nat.cast_pos.mpr qp)).mpr
  calc
    _ = a*((q:ℝ)*sourceReference q y M V P*c) := by ring
    _ ≤ _ := paid
    _ = _ := by
      rw [eq]
      dsimp only [τ]
      field_simp [tags0.ne',d0.ne',(positive p hp).ne']

end MainTenSourceWeightCm

#print axioms MainTenSourceWeightCm.localCompare
#print axioms MainTenSourceWeightCm.pooledUpper
#print axioms MainTenSourceWeightCm.normalized
