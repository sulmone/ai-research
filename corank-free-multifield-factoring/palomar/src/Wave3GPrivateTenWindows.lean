/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenEntropy
public import MainPrivateWindowReciprocal
import all Wave3GPrivateTenEntropy
import all MainPrivateWindowReciprocal
import all Wave3GPrivateTenCutoffs

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenWindows

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open Wave3GPrivateTenCutoffs
open MainPrivateWindowReciprocal (octave octave_disjoint sum_octave)
open scoped Topology Classical

set_option maxHeartbeats 1900000
open private tag_limit from Wave3GPrivateTenEntropy
open private multiplier multiplier_pos from Wave3GPrivateTenCutoffs

def radius (N : ℕ) (i : Fin 10) : ℕ := bits N i/(N.size.size)^2

def low (N : ℕ) (i : Fin 10) : ℕ := bits N i-radius N i

def bands (N : ℕ) (i : Fin 10) : Finset ℕ := Icc (low N i) (bits N i)

/-- The chosen window ends at its physical screen cutoff. Its width is
a polylogarithmic fraction of the cutoff's binary logarithm. -/
def primes (N : ℕ) (i : Fin 10) : Finset ℕ := (bands N i).biUnion octave

private theorem radius_scale (i : Fin 10) :
    Tendsto (fun N : ℕ => (radius N i:ℝ)/workScale N) atTop (𝓝 0) := by
  have sizes : Tendsto (fun N : ℕ => (N.size.size:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop)
  have squares := ((tendsto_pow_atTop (α:=ℝ) (by decide : 2≠0)).comp sizes).inv_tendsto_atTop
  have hi := (tag_limit i).mul squares
  rw [mul_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [workTop.eventually_ge_atTop 0] with N wp
    exact div_nonneg (Nat.cast_nonneg _) wp
  · filter_upwards [workTop.eventually_gt_atTop 0] with N wp
    change ((radius N i:ℝ)/workScale N)≤((bits N i:ℝ)/workScale N)*((N.size.size:ℝ)^2)⁻¹
    calc
      _ ≤ (((bits N i:ℝ)/((N.size.size:ℝ)^2)))/workScale N :=
        div_le_div_of_nonneg_right
          (by unfold radius; rw [←Nat.cast_pow]; exact Nat.cast_div_le) wp.le
      _ = _ := by ring

private theorem low_scale (i : Fin 10) :
    Tendsto (fun N : ℕ => (low N i:ℝ)/workScale N) atTop
      (𝓝 (multiplier i * MainPrivateEntropyLimit.topRate)) := by
  have h := (tag_limit i).sub (radius_scale i)
  rw [sub_zero] at h
  apply h.congr
  intro N
  unfold low
  have le : radius N i≤bits N i := Nat.div_le_self _ _
  rw [Nat.cast_sub le, sub_div]

private theorem vpos (i : Fin 10) : 0 < multiplier i * MainPrivateEntropyLimit.topRate :=
  mul_pos (multiplier_pos i) (by unfold MainPrivateEntropyLimit.topRate; positivity)

private theorem ordered (j k : Fin 10) (lt : j<k) :
    ∀ᶠ N : ℕ in atTop,bits N j<low N k := by
  have a : (j.val:ℝ)+1 < (k.val:ℝ)+1 := by exact_mod_cast Nat.succ_lt_succ lt
  have p : multiplier j < multiplier k := by
    have j0 : 0≤(j.val:ℝ)+1 := by positivity
    have h := pow_lt_pow_left₀ a j0 (by decide : (2:ℕ)≠0)
    unfold multiplier
    linarith only [h]
  have t0 : 0 < MainPrivateEntropyLimit.topRate := by unfold MainPrivateEntropyLimit.topRate; positivity
  have q := mul_lt_mul_of_pos_right p t0
  filter_upwards [(tag_limit j).eventually_lt (low_scale k) q,workTop.eventually_gt_atTop 0]
    with N h wp
  exact_mod_cast (div_lt_div_iff_of_pos_right wp).mp h

private theorem small_octaves (i : Fin 10) :
    ∀ᶠ N : ℕ in atTop,
    ∀ a∈bands N i, 3≤a-1 ∧ (low N i:ℝ)/2≤((a-1:ℕ):ℝ) := by
  let c := multiplier i*MainPrivateEntropyLimit.topRate
  have cp : 0<c := vpos _
  filter_upwards [(low_scale i).eventually (lt_mem_nhds (half_lt_self cp)),
    workTop.eventually_ge_atTop (8/(c/2)),workTop.eventually_gt_atTop 0]
    with N above large wp
  have size : 8≤low N i := by
    have h : (8:ℝ)≤(c/2)*workScale N := by simpa only [mul_comm] using ((div_le_iff₀ (half_pos cp)).mp large)
    exact_mod_cast h.trans ((lt_div_iff₀ wp).mp above).le
  intro a ha
  have al := (mem_Icc.mp ha).1
  refine ⟨by omega,?_⟩
  have a1 : 1≤a := by omega
  rw [Nat.cast_sub a1, Nat.cast_one]
  linarith only [show (8:ℝ)≤low N i by exact_mod_cast size,show (low N i:ℝ)≤a by exact_mod_cast al]

private theorem band_card (i : Fin 10) :
    ∀ᶠ N : ℕ in atTop, (bands N i).card≤low N i := by
  let c := multiplier i*MainPrivateEntropyLimit.topRate
  have cp : 0<c := vpos _
  filter_upwards [(low_scale i).eventually (lt_mem_nhds (half_lt_self cp)),
    (radius_scale i).eventually (gt_mem_nhds (show (0:ℝ)<c/4 by positivity)),
    workTop.eventually_ge_atTop (1/(c/4)),workTop.eventually_gt_atTop 0] with N lower rad large wp
  have l := ((lt_div_iff₀ wp).mp lower).le
  have r := ((div_lt_iff₀ wp).mp rad).le
  have one := (div_le_iff₀ (by positivity : 0<c/4)).mp large
  have width : radius N i+1≤low N i := by
    exact_mod_cast (show (radius N i:ℝ)+1≤(low N i:ℝ) by linarith only [l,r,one])
  unfold bands
  rw [Nat.card_Icc]
  have sub : radius N i≤bits N i := Nat.div_le_self _ _
  unfold low at *
  omega

/-- Exact ten windows have disjoint prime support, uniformly bounded
reciprocal mass and prime values in the stock roughness range. -/
theorem actual_ten_windows : ∀ᶠ N : ℕ in atTop,
    (∀ i : Fin 10, (∑ p∈primes N i,1/(p:ℝ))≤4) ∧
    (∀ j k : Fin 10, j≠k → Disjoint (primes N j) (primes N k)) ∧
    (∀ i p, p∈primes N i → p.Prime ∧ 3<p ∧ p≤2^topBits N) := by
  have compare : ∀ j k : Fin 10, ∀ᶠ N : ℕ in atTop,j<k → bits N j<low N k := by
    intro j k
    by_cases h : j<k
    · exact (ordered j k h).mono (fun _ good _=>good)
    · exact Filter.Eventually.of_forall (fun _ x => (h x).elim)
  filter_upwards [eventually_all.mpr (fun j=>eventually_all.mpr (compare j)),
    eventually_all.mpr small_octaves,eventually_all.mpr band_card] with N sep small sparse
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases pos : 0<low N i
    · have lp : (0:ℝ)<low N i := Nat.cast_pos.mpr pos
      unfold primes
      rw [sum_biUnion (fun u hu v hv ne =>
        octave_disjoint (by have := (small i u hu).1; omega) (by have := (small i v hv).1; omega) ne)]
      calc
        _ ≤ ∑ _u∈bands N i,4/(low N i:ℝ) := by
          apply sum_le_sum
          intro u hu
          have h := small i u hu
          have den : (0:ℝ)<((u-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
          apply (sum_octave (by omega)).trans
          exact (div_le_div_iff₀ den lp).mpr (by linarith only [h.2])
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          rw [←mul_div_assoc]
          apply (div_le_iff₀ lp).mpr
          have a : ((bands N i).card:ℝ)≤low N i := Nat.cast_le.mpr (sparse i)
          linarith only [a]
    · have nil : bands N i=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ((sparse i).trans (Nat.le_of_not_gt pos)))
      simp [primes,nil]
  · intro j k ne
    have apart {j k : Fin 10} (h : j<k) : Disjoint (primes N j) (primes N k) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      obtain ⟨s,hs,ps⟩ := mem_biUnion.mp hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp hq
      have st : s<t := (mem_Icc.mp hs).2.trans_lt ((sep j k h).trans_le (mem_Icc.mp ht).1)
      exact Finset.disjoint_left.mp (octave_disjoint (by have := (small j s hs).1; omega)
        (by have := (small k t ht).1; omega) st.ne) ps pt
    obtain h|h := lt_or_gt_of_ne ne
    · exact apart h
    · exact (apart h).symm
  · intro i p hp
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hp
    obtain ⟨pp,pr⟩ := mem_filter.mp h
    have t := mem_Ioc.mp pp
    have a := (small i j hj).1
    have upper : Wave3GPrivateTenCutoffs.bits N i ≤ topBits N := by
      unfold Wave3GPrivateTenCutoffs.bits
      apply Nat.div_le_of_le_mul
      have ii : i.val+1≤10 := i.isLt
      have r := Nat.mul_le_mul_right (8975*topBits N) (Nat.pow_le_pow_left ii 2)
      nlinarith only [r]
    refine ⟨pr,lt_trans ?_ t.1,t.2.trans (Nat.pow_le_pow_right (by decide) ((mem_Icc.mp hj).2.trans upper))⟩
    exact (by decide : 3<2^3).trans_le (Nat.pow_le_pow_right (by decide) a)

end Wave3GPrivateTenWindows

#print axioms Wave3GPrivateTenWindows.actual_ten_windows
