/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPhysical
import all Wave3GPrivateTenWindows
import all Wave3GPrivateTenBoxes
import all Wave3GPrivateTenCutoffs

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenCentered

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open Wave3GPrivateTenBoxes
open Wave3GPrivateTenCost (radius sizes)
open MainPrivateEntropyLimit (topRate)
open MainPrivateWindowReciprocal (octave octave_disjoint sum_octave)
open scoped Topology Classical

open private radius_scale from Wave3GPrivateTenWindows
open private bottom_scale from Wave3GPrivateTenBoxes
open private multiplier multiplier_pos from Wave3GPrivateTenCutoffs

set_option maxHeartbeats 2300000
set_option maxRecDepth 12500

def bands (N : ℕ) (i : Fin 10) : Finset ℕ := Icc (bottom N i) (top N i)

def primes (N : ℕ) (i : Fin 10) : Finset ℕ := (bands N i).biUnion octave

private theorem band_card (i : Fin 10) :
    ∀ᶠ N : ℕ in atTop, (bands N i).card ≤ bottom N i := by
  let c := multiplier i*topRate
  have cp : 0<c := mul_pos (multiplier_pos _) (by unfold topRate; positivity)
  filter_upwards [(bottom_scale i).eventually (lt_mem_nhds (half_lt_self cp)),
    (radius_scale i).eventually (gt_mem_nhds (show (0:ℝ)<c/8 by positivity)),
    workTop.eventually_ge_atTop (1/(c/4)),workTop.eventually_gt_atTop 0,cutoffs]
    with N lower rad large wp ⟨radLe,_,_⟩
  have l := ((lt_div_iff₀ wp).mp lower).le
  have r := ((div_lt_iff₀ wp).mp rad).le
  have one := (div_le_iff₀ (by positivity : 0<c/4)).mp large
  have width : 2*radius N i+1 ≤ bottom N i := by
    exact_mod_cast (show (2:ℝ)*(radius N i:ℝ)+1 ≤ (bottom N i:ℝ) by linarith only [l,r,one])
  unfold bands
  rw [Nat.card_Icc]
  unfold bottom top at *
  have r' : radius N i ≤ centre N i := radLe i
  unfold radius at width r'
  omega

/-- The centered windows used for the ten-screen lower supply also
have bounded harmonic mass and disjoint prime supports. -/
theorem actual_ten_windows : ∀ᶠ N : ℕ in atTop,
    (∀ i : Fin 10, (∑ p∈primes N i,1/(p:ℝ)) ≤ 4) ∧
    (∀ j k : Fin 10, j ≠ k → Disjoint (primes N j) (primes N k)) ∧
    (∀ i p, p∈primes N i → p.Prime ∧ 3<p ∧ p ≤ 2^topBits N) := by
  filter_upwards [cutoffs,eventually_all.mpr band_card] with N ⟨_,upper,sep⟩ sparse
  have small (i : Fin 10) (s : ℕ) (hs : s∈bands N i) :
      3  ≤  s-1 ∧ (bottom N i:ℝ)/2 ≤ ((s-1:ℕ):ℝ) := by
    have sp : 4  ≤  s := (upper ⟨i,s,hs⟩).1
    have slo := (mem_Icc.mp hs).1
    have s1 : 1  ≤  s := by omega
    refine ⟨by omega,?_⟩
    rw [Nat.cast_sub s1,Nat.cast_one]
    have h : (bottom N i:ℝ) ≤ s := Nat.cast_le.mpr slo
    have b : (4:ℝ) ≤ s := Nat.cast_le.mpr sp
    linarith only [h,b]
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases pos : 0<bottom N i
    · have lp : (0:ℝ)<bottom N i := Nat.cast_pos.mpr pos
      unfold primes
      rw [sum_biUnion (fun u hu v hv ne =>
        octave_disjoint (by have := (small i u hu).1; omega) (by have := (small i v hv).1; omega) ne)]
      calc
        _  ≤  ∑ _u∈bands N i,4/(bottom N i:ℝ) := by
          apply sum_le_sum
          intro u hu
          have h := small i u hu
          have den : (0:ℝ)<((u-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
          apply (sum_octave (by omega)).trans
          exact (div_le_div_iff₀ den lp).mpr (by linarith only [h.2])
        _  ≤  _ := by
          simp only [sum_const,nsmul_eq_mul]
          rw [←mul_div_assoc]
          apply (div_le_iff₀ lp).mpr
          have a : ((bands N i).card:ℝ) ≤ bottom N i := Nat.cast_le.mpr (sparse i)
          linarith only [a]
    · have nil : bands N i=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((sparse i).trans (Nat.le_of_not_gt pos)))
      simp [primes,nil]
  · intro j k ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨s,hs,ps⟩ := mem_biUnion.mp hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hq
    have st : s ≠ t := fun e => ne (congrArg Sigma.fst (sep (a₁:=⟨j,s,hs⟩) (a₂:=⟨k,t,ht⟩) e))
    exact Finset.disjoint_left.mp (octave_disjoint (by have := (small j s hs).1; omega)
      (by have := (small k t ht).1; omega) st) ps pt
  · intro i p hp
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hp
    obtain ⟨pp,pr⟩ := mem_filter.mp h
    have t := mem_Ioc.mp pp
    have a := (small i j hj).1
    have b := (upper ⟨i,j,hj⟩).2
    have top : Wave3GPrivateTenCutoffs.bits N i ≤ topBits N := by
      unfold Wave3GPrivateTenCutoffs.bits
      apply Nat.div_le_of_le_mul
      have ii : i.val+1 ≤ 10 := i.isLt
      have r := Nat.mul_le_mul_right (8975*topBits N) (Nat.pow_le_pow_left ii 2)
      nlinarith only [r]
    refine ⟨pr,lt_trans ?_ t.1,t.2.trans (Nat.pow_le_pow_right (by decide) (b.trans top))⟩
    exact (by decide : 3<2^3).trans_le (Nat.pow_le_pow_right (by decide) a)

end Wave3GPrivateTenCentered

#print axioms Wave3GPrivateTenCentered.actual_ten_windows
