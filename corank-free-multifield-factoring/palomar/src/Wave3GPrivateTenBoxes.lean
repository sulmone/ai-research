/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenBalanced
import all MainPrivateEntropyLimit
import all LatePrivateCutoffs
import all Wave3GPrivateTenCutoffs
import all Wave3GPrivateTenWindows
import all Wave3GPrivateTenEntropy

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenBoxes

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open Wave3GPrivateTenCutoffs Wave3GPrivateTenEntropy
open MainPrivateEntropyLimit (normCutoff normRate topRate)
open PrivateWindowOrderedCharge (Band)
open scoped Topology Classical BigOperators

set_option maxHeartbeats 2600000
open private boundedRounding from MainPrivateEntropyLimit
open private ceilCast from LatePrivateCutoffs
open private multiplier multiplier_pos from Wave3GPrivateTenCutoffs
open private radius_scale from Wave3GPrivateTenWindows
open private tag_limit from Wave3GPrivateTenEntropy

def centre (N : ℕ) (j : Fin 10) : ℕ :=
  ⌊(mass j:ℝ)*(normTargetBits N:ℝ)/count N j⌋₊

def boxes (N : ℕ) : Wave3GPrivateTenBalanced.Boxes :=
  ⟨centre N,Wave3GPrivateTenWindows.radius N,count N⟩

abbrev Bin (N : ℕ) := Wave3GPrivateTenBalanced.Index (boxes N)

def top (N : ℕ) (j : Fin 10) : ℕ := centre N j+Wave3GPrivateTenWindows.radius N j

def bottom (N : ℕ) (j : Fin 10) : ℕ := centre N j-Wave3GPrivateTenWindows.radius N j

theorem charge (N : ℕ) : (∑ j : Fin 10,count N j*centre N j)≤normTargetBits N := by
  have term (j : Fin 10) :
      (count N j:ℝ)*(centre N j:ℝ)≤(mass j:ℝ)*normTargetBits N := by
    have z : 0≤(mass j:ℝ)*(normTargetBits N:ℝ) := by unfold mass; push_cast; positivity
    unfold centre
    by_cases h : count N j=0
    · simpa [h] using z
    · have k : (0:ℝ) < count N j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      have a := Nat.floor_le (div_nonneg z k.le)
      linarith only [(le_div_iff₀ k).mp a]
  have m : (∑ j : Fin 10,(mass j:ℝ))=1 := by norm_num [Fin.sum_univ_succ,mass]
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => term j)
  rw [←Finset.sum_mul,m,one_mul] at b
  exact_mod_cast b

private theorem centre_scale (j : Fin 10) :
    Tendsto (fun N : ℕ => (centre N j:ℝ)/workScale N) atTop
      (𝓝 (multiplier j*topRate)) := by
  have lim := (normCutoff.div (count_scale j) (by norm_num : (92/385:ℝ)≠0)).const_mul (mass j:ℝ)
  have eq : (mass j:ℝ)*(normRate/(92/385))=multiplier j*topRate := by
    unfold mass normRate multiplier topRate
    push_cast
    ring
  rw [eq] at lim
  have raw : Tendsto (fun N : ℕ => ((mass j:ℝ)*normTargetBits N/count N j)/workScale N)
      atTop (𝓝 (multiplier j*topRate)) := by
    apply lim.congr'
    filter_upwards [geometry,scaleTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0,
      (count_scale j).eventually_ne (by norm_num : (92/385:ℝ)≠0)] with N geo ap wp h
    have kp := (div_ne_zero_iff.mp h).1
    change (mass j:ℝ)*(((normTargetBits N:ℝ)/log (N:ℝ))/((count N j:ℝ)/rootScale N))=_
    rw [←rootIdentity geo.1 geo.2.1]
    field_simp [kp,ap.ne',wp.ne']
  apply boundedRounding (C:=1) workTop raw
  filter_upwards with N
  have n : 0≤(mass j:ℝ)*normTargetBits N/count N j := by unfold mass; push_cast; positivity
  have lo := Nat.floor_le n
  have hi := Nat.lt_floor_add_one ((mass j:ℝ)*normTargetBits N/count N j)
  exact ⟨by unfold centre; linarith only [hi],by unfold centre; linarith only [lo]⟩

private theorem radius_centre (j : Fin 10) :
    ∀ᶠ N : ℕ in atTop,Wave3GPrivateTenWindows.radius N j≤centre N j := by
  have p : 0 < multiplier j*topRate := mul_pos (multiplier_pos _) (by unfold topRate; positivity)
  filter_upwards [(radius_scale j).eventually_lt (centre_scale j) p,
    workTop.eventually_gt_atTop 0] with N h wp
  exact_mod_cast ((div_lt_div_iff_of_pos_right wp).mp h).le

private theorem top_scale (j : Fin 10) :
    Tendsto (fun N : ℕ => (top N j:ℝ)/workScale N) atTop (𝓝 (multiplier j*topRate)) := by
  simpa only [top,Nat.cast_add,add_div,add_zero] using (centre_scale j).add (radius_scale j)

private theorem bottom_scale (j : Fin 10) :
    Tendsto (fun N : ℕ => (bottom N j:ℝ)/workScale N) atTop (𝓝 (multiplier j*topRate)) := by
  have h := (centre_scale j).sub (radius_scale j)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [radius_centre j] with N g
  rw [bottom,Nat.cast_sub g,sub_div]

private theorem upper (j : Fin 10) :
    ∀ᶠ N : ℕ in atTop,top N j≤bits N j := by
  filter_upwards [((InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop)).eventually_ge_atTop 2,
    (count_scale j).eventually_ne (by norm_num : (92/385:ℝ)≠0),
    workTop.eventually_gt_atTop 0,
    (tag_limit j).eventually (lt_mem_nhds
      (show 0 < multiplier j*topRate from mul_pos (multiplier_pos _) (by unfold topRate; positivity)))] with N b
        k_nz wp hp
  have b2 : (2:ℝ)≤N.size.size := by exact_mod_cast b
  have ep := (div_pos_iff_of_pos_right wp).mp hp
  have kp := lt_of_le_of_ne (Nat.cast_nonneg _) ((div_ne_zero_iff.mp k_nz).1).symm
  let a : ℝ := (mass j:ℝ)*normTargetBits N
  have an : 0≤a := by unfold a mass; push_cast; positivity
  have kl : (1+1/(N.size.size:ℝ))*a/(bits N j:ℝ)≤(count N j:ℝ) := by
    unfold count a
    have same : (((1+1/(N.size.size:ℚ))*mass j*(normTargetBits N:ℚ)/bits N j:ℚ):ℝ) =
        (1+1/(N.size.size:ℝ))*((mass j:ℝ)*(normTargetBits N:ℝ))/bits N j := by
      push_cast
      ring
    rw [←same]
    exact_mod_cast (Nat.le_ceil ((1+1/(N.size.size:ℚ))*mass j*(normTargetBits N:ℚ)/bits N j))
  have centreUpper : (centre N j:ℝ)≤a/count N j := Nat.floor_le (div_nonneg an kp.le)
  have radUpper : (Wave3GPrivateTenWindows.radius N j:ℝ)≤
      (bits N j:ℝ)/((N.size.size:ℝ)^2) := by
    unfold Wave3GPrivateTenWindows.radius
    rw [←Nat.cast_pow]
    exact Nat.cast_div_le
  have bound := (add_le_add centreUpper radUpper).trans (upperWindowArithmetic b2 ep kp kl)
  exact_mod_cast bound

private theorem ordered (j k : Fin 10) (lt : j<k) :
    ∀ᶠ N : ℕ in atTop,top N j<bottom N k := by
  have a : (j.val:ℝ)+1 < (k.val:ℝ)+1 := by exact_mod_cast Nat.succ_lt_succ lt
  have p : multiplier j < multiplier k := by
    have j0 : 0≤(j.val:ℝ)+1 := by positivity
    have h := pow_lt_pow_left₀ a j0 (by decide : (2:ℕ)≠0)
    unfold multiplier
    linarith only [h]
  have t0 : 0 < topRate := by unfold topRate; positivity
  filter_upwards [(top_scale j).eventually_lt (bottom_scale k) (mul_lt_mul_of_pos_right p t0),
    workTop.eventually_gt_atTop 0] with N h wp
  exact_mod_cast (div_lt_div_iff_of_pos_right wp).mp h

/-- Each balanced dyadic band lies below its own executable screen cutoff.
The ten families of bands are disjoint. -/
theorem cutoffs : ∀ᶠ N : ℕ in atTop,
    (∀ j, (boxes N).radius j≤(boxes N).centre j) ∧
    (∀ i : Bin N, 4 ≤ i.2.val ∧ i.2.val≤bits N i.1) ∧
    Function.Injective (fun i : Bin N => i.2.val) := by
  have btm (j : Fin 10) : ∀ᶠ N : ℕ in atTop,4≤bottom N j := by
    let c := multiplier j*topRate
    have cp : 0<c := mul_pos (multiplier_pos _) (by unfold topRate; positivity)
    filter_upwards [(bottom_scale j).eventually (lt_mem_nhds (half_lt_self cp)),
      workTop.eventually_ge_atTop (4/(c/2)),workTop.eventually_gt_atTop 0]
      with N large size wp
    have h : (4:ℝ)≤(c/2)*workScale N :=
      by simpa only [mul_comm] using ((div_le_iff₀ (half_pos cp)).mp size)
    exact_mod_cast h.trans ((lt_div_iff₀ wp).mp large).le
  have comp : ∀ j k : Fin 10, ∀ᶠ N : ℕ in atTop,j<k → top N j<bottom N k := by
    intro j k
    by_cases h : j<k
    · exact (ordered j k h).mono (fun _ p _ => p)
    · exact Eventually.of_forall (fun _ l => (h l).elim)
  filter_upwards [eventually_all.mpr radius_centre,eventually_all.mpr upper,eventually_all.mpr btm,
    eventually_all.mpr (fun j => eventually_all.mpr (comp j))] with N rad hi lo cmp
  refine ⟨rad,fun i => ⟨(lo i.1).trans (mem_Icc.mp i.2.property).1,
    (mem_Icc.mp i.2.property).2.trans (hi i.1)⟩,?_⟩
  intro i j eq
  by_cases e : i.1=j.1
  · obtain ⟨a,i⟩ := i
    obtain ⟨b,j⟩ := j
    change a=b at e
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext eq)
  · rcases lt_or_gt_of_ne e with lt|lt
    · have h := ((mem_Icc.mp i.2.property).2.trans_lt (cmp i.1 j.1 lt)).trans_le
        (mem_Icc.mp j.2.property).1
      exact (h.ne eq).elim
    · have h := ((mem_Icc.mp j.2.property).2.trans_lt (cmp j.1 i.1 lt)).trans_le
        (mem_Icc.mp i.2.property).1
      exact (h.ne eq.symm).elim

end Wave3GPrivateTenBoxes

#print axioms Wave3GPrivateTenBoxes.charge
#print axioms Wave3GPrivateTenBoxes.cutoffs
