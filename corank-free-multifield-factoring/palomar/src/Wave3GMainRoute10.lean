/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenStockGap
public import Wave3GPrivateTenMainInputs
import all Wave3GPrivateTenStockGap
import all Wave3GPrivateTenCutoffs
import all Wave3GPrivateTenEntropy
import all MainRoutedSchedule

@[expose] public section

noncomputable section
namespace Wave3GMainRoute10

open Filter Real Finset IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthHighBoxes (E)
open MainRoutedSchedule (levelBits levelsApprox smallTime)
open Wave3GPrivateTenCentered (bands)
open Wave3GPrivateTenBoxes (top bottom)
open scoped Classical Topology

open private multiplier from Wave3GPrivateTenCutoffs
open private tag_limit from Wave3GPrivateTenEntropy
open private bounds from Wave3GPrivateTenStockGap
open private widthApprox from MainRoutedSchedule

set_option maxHeartbeats 4200000
set_option maxRecDepth 17000

def route10 : Fin 10→ℕ := ![5,3,2,2,1,1,1,0,0,0]

def aboveSet10 : Finset (Fin 10) := {1,2,4,7}

def sourceWidth10 (N : ℕ) (j : Fin 10) := FifthHighBoxes.width N (levelBits N (route10 j))

def sourceCeiling10 (N : ℕ) (j : Fin 10) := 2^levelBits N (route10 j)

def childCeiling10 (N : ℕ) (j : Fin 10) := 2^levelBits N (route10 j+1)

private theorem windowBounds10 : ∀ᶠ N : ℕ in atTop,∀ j s,s ∈ bands N j →
    (multiplier j-1/500000)*(topBits N:ℝ) ≤ ((s-1:ℕ):ℝ) ∧
    (s:ℝ) ≤ multiplier j*topBits N := by
  filter_upwards [eventually_all.mpr bounds,Wave3GPrivateTenBoxes.cutoffs,smallTime]
    with N hb ⟨_,cut,_⟩ ⟨big,_,_,_⟩
  intro j s hs
  have low : (bottom N j:ℝ) ≤ s := Nat.cast_le.mpr (mem_Icc.mp hs).1
  have high := (cut ⟨j,s,hs⟩).2
  have e : (100000000:ℝ) ≤ topBits N := by exact_mod_cast big
  have sl : (s:ℝ) ≤ ((s-1:ℕ):ℝ)+1 := by exact_mod_cast (show s ≤ s-1+1 by omega)
  have p : (s:ℝ) ≤ Wave3GPrivateTenCutoffs.bits N j := Nat.cast_le.mpr high
  have trunc : (Wave3GPrivateTenCutoffs.bits N j:ℝ) ≤ multiplier j*topBits N := by
    unfold Wave3GPrivateTenCutoffs.bits
    have b := (Nat.cast_div_le :
      ((((j.val+1)^2*8975*topBits N/1150000:ℕ):ℝ)) ≤ 
        ((((j.val+1)^2*8975*topBits N):ℕ):ℝ)/((1150000:ℕ):ℝ))
    unfold multiplier
    push_cast at b
    convert b using 1
    ring
  refine ⟨?_,p.trans trunc⟩
  linarith only [(hb j).1,low,sl,e,
    show (multiplier j-1/500000)*(topBits N:ℝ)=
      (multiplier j-1/1000000)*(topBits N:ℝ)-(topBits N:ℝ)/1000000 by ring]

theorem highAtRoute10 : ∀ᶠ N : ℕ in atTop,∀i ≤ 5,
    (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ) < levelBits N i := by
  filter_upwards [levelsApprox,smallTime] with N lev ⟨Ebig,_,_,sw⟩
  intro i hi
  have E0 : 0 < (topBits N:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 100000000).trans_le Ebig)
  have p : MainRoutedSchedule.slope^5 ≤ MainRoutedSchedule.slope^i := pow_le_pow_of_le_one (by norm_num [MainRoutedSchedule.slope]) (by norm_num [MainRoutedSchedule.slope]) hi
  have big := mul_le_mul_of_nonneg_right p E0.le
  have gap : (topBits N:ℝ)/1000 < MainRoutedSchedule.slope^5*(topBits N:ℝ) := by
    have h : (1/1000:ℝ) < MainRoutedSchedule.slope^5 := by norm_num [MainRoutedSchedule.slope]
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm] using mul_lt_mul_of_pos_right h E0
  have sw' : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ) ≤ (topBits N:ℝ)/1000 := by
    have t : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ) ≤ ((topBits N/1000:ℕ):ℝ) := Nat.cast_le.mpr sw
    exact t.trans (Nat.cast_div_le)
  exact_mod_cast sw'.trans_lt (gap.trans_le (big.trans (lev i).1))


private theorem cert (j : Fin 10) :
    let i := route10 j
    let lo := MainRoutedSchedule.slope^i
    let ch := MainRoutedSchedule.slope^(i+1)+((i+1:ℕ):ℝ)/1000000
    let vLo := (5001/10000:ℝ)*lo
    let vHi := (5001/10000:ℝ)*(lo+(i:ℝ)/1000000)+1/1000000
    i ≤ 5 ∧
    ch+1/10000 ≤ multiplier j-1/500000 ∧ multiplier j+1/10000 ≤ lo ∧
    ch+1/2000 ≤ vLo ∧ ch ≤ 41/100 ∧
    1/200 ≤ vLo ∧ vHi ≤ 501/1000 ∧
    multiplier j+1/2500 ≤ 2*vLo ∧ ch+1/200 ≤ 2*vLo ∧
    (j ∈ aboveSet10 → multiplier j+1/2000 ≤ vLo) ∧
    (j ∉ aboveSet10 → vHi+1/1000 ≤ multiplier j-1/500000) := by
  fin_cases j <;> norm_num [route10,multiplier,MainRoutedSchedule.slope,Matrix.cons_val_succ,aboveSet10]

structure BandBounds10 (N : ℕ) (j : Fin 10) (s : ℕ) : Prop where
  routeHigh : (⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ) < levelBits N (route10 j)
  routeLow : childCeiling10 N j < 2^(s-1)
  routeUpper : 2^s ≤ sourceCeiling10 N j
  rootFits : childCeiling10 N j ≤ sourceWidth10 N j/2
  widthSmall : log (sourceWidth10 N j:ℝ) ≤ (501/1000:ℝ)*E (topBits N)
  widthLarge : E (topBits N)/200 ≤ log (sourceWidth10 N j:ℝ)
  rootSmall : log (childCeiling10 N j:ℝ) ≤ (41/100:ℝ)*E (topBits N)
  denominatorBelow : j ∉ aboveSet10 → sourceWidth10 N j < 2^(s-1)
  denominatorAbove : j ∈ aboveSet10 → 2^s ≤ sourceWidth10 N j/2
  ownVolume : workScale N/5000 ≤ 2*log (sourceWidth10 N j:ℝ)-E s
  pooledVolume : workScale N/400 ≤ 2*log (sourceWidth10 N j:ℝ)-log (childCeiling10 N j:ℝ)

theorem actualBands10 : ∀ᶠ N : ℕ in atTop,∀j s,s ∈ bands N j → BandBounds10 N j s := by
  filter_upwards [levelsApprox,smallTime,highAtRoute10,windowBounds10,mainRanges,
    workTop.eventually_ge_atTop 1] with N all ⟨big,_,B,_⟩ high win main wBig
  intro j s hs
  let i := route10 j
  let b := boxBits (levelBits N i) (baseBits N)
  let c := levelBits N (i+1)
  let e : ℝ := topBits N
  let lo := MainRoutedSchedule.slope^i
  let ch := MainRoutedSchedule.slope^(i+1)+((i+1:ℕ):ℝ)/1000000
  let vLo := (5001/10000:ℝ)*lo
  let vHi := (5001/10000:ℝ)*(lo+(i:ℝ)/1000000)+1/1000000
  obtain ⟨i5,a,g,h,k,m,n,o,t,f,z⟩ := cert j
  have eBig : (100000000:ℝ) ≤ e := by dsimp only [e];exact_mod_cast big
  have ep : 0 < e := by linarith only [eBig]
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have childUp : (c:ℝ) ≤ ch*e := by
    dsimp only [c,ch,e]
    convert (all (i+1)).2 using 1
    ring
  have widthL : vLo*e ≤ (b:ℝ) := by
    dsimp only [vLo,lo,b,e]
    have q := mul_le_mul_of_nonneg_left (all i).1 (by norm_num : (0:ℝ) ≤ 5001/10000)
    exact (by simpa only [mul_assoc] using q :
      (5001/10000:ℝ)*MainRoutedSchedule.slope^i*(topBits N:ℝ) ≤ (5001/10000:ℝ)*(levelBits N i:ℝ)).trans (widthApprox big B).1
  have widthU : (b:ℝ) ≤ vHi*e := by
    have q := mul_le_mul_of_nonneg_left (all i).2 (by norm_num : (0:ℝ) ≤ 5001/10000)
    have r := (widthApprox (e:=levelBits N i) big B).2.trans
      (add_le_add_left q _)
    refine r.trans_eq ?_
    dsimp only [vHi,lo,e]
    ring
  have sl : (multiplier j-1/500000)*e ≤ ((s-1:ℕ):ℝ) := (win j s hs).1
  have su : (s:ℝ) ≤ multiplier j*e := (win j s hs).2
  have mid : c < s-1 := by
    have d := mul_le_mul_of_nonneg_right a ep.le
    change (ch+1/10000)*e ≤ (multiplier j-1/500000)*e at d
    rw [add_mul] at d
    have gp := mul_pos (by norm_num : (0:ℝ) < 1/10000) ep
    have c' : (c:ℝ) < ((s-1:ℕ):ℝ) :=
      (childUp.trans_lt (lt_add_of_pos_right _ gp)).trans_le (d.trans sl)
    exact_mod_cast c'
  have sup : s ≤ levelBits N i := by
    have d := mul_le_mul_of_nonneg_right g ep.le
    change (multiplier j+1/10000)*e ≤ lo*e at d
    rw [add_mul] at d
    have l : lo*e ≤ (levelBits N i:ℝ) := (all i).1
    exact_mod_cast (show (s:ℝ) ≤ (levelBits N i:ℝ) by linarith only [su,d,l,ep])
  have fit : c+1 ≤ b := by
    have d := mul_le_mul_of_nonneg_right h ep.le
    change (ch+1/2000)*e ≤ vLo*e at d
    rw [add_mul] at d
    have gp : (1:ℝ) ≤ (1/2000:ℝ)*e := by linarith only [eBig]
    have q : (c:ℝ)+1 ≤ (b:ℝ) := (add_le_add childUp gp).trans (d.trans widthL)
    exact_mod_cast q
  have lv : log (sourceWidth10 N j:ℝ)=(b:ℝ)*log 2 := by simp [sourceWidth10,FifthHighBoxes.width,log_pow,b,i]
  have lc : log (childCeiling10 N j:ℝ)=(c:ℝ)*log 2 := by simp [childCeiling10,log_pow,c,i]
  have fit' : 2^c ≤ 2^b/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) fit
  have hSmall : (c:ℝ) ≤ (41/100:ℝ)*e := childUp.trans (mul_le_mul_of_nonneg_right k ep.le)
  have wL : e/200 ≤ (b:ℝ) := by
    have a : e/200 ≤ vLo*e := by
      convert mul_le_mul_of_nonneg_right m ep.le using 1
      ring
    exact a.trans widthL
  have wU : (b:ℝ) ≤ (501/1000:ℝ)*e := widthU.trans (mul_le_mul_of_nonneg_right n ep.le)
  refine ⟨high i i5,Nat.pow_lt_pow_right (by decide) mid,Nat.pow_le_pow_right (by decide) sup,fit',?_,?_,?_,?_,?_,?_,?_⟩
  · rw [lv]
    unfold E
    convert mul_le_mul_of_nonneg_right wU l2.le using 1
    dsimp only [e];ring
  · rw [lv]
    unfold E
    convert mul_le_mul_of_nonneg_right wL l2.le using 1
    dsimp only [e];ring
  · rw [lc]
    unfold E
    convert mul_le_mul_of_nonneg_right hSmall l2.le using 1
    dsimp only [e];ring
  · intro ne
    have d := mul_le_mul_of_nonneg_right (z ne) ep.le
    change (vHi+1/1000)*e ≤ (multiplier j-1/500000)*e at d
    rw [add_mul] at d
    have gp := mul_pos (by norm_num : (0:ℝ) < 1/1000) ep
    have q : (b:ℝ) < ((s-1:ℕ):ℝ) :=
      (widthU.trans_lt (lt_add_of_pos_right _ gp)).trans_le (d.trans sl)
    exact Nat.pow_lt_pow_right (by decide) (by exact_mod_cast q)
  · intro same
    have d := mul_le_mul_of_nonneg_right (f same) ep.le
    change (multiplier j+1/2000)*e ≤ vLo*e at d
    rw [add_mul] at d
    have gp : (1:ℝ) ≤ (1/2000:ℝ)*e := by linarith only [eBig]
    have q : (s:ℝ)+1 ≤ (b:ℝ) := by linarith only [d,su,widthL,gp]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by exact_mod_cast q)
  · rw [lv]
    have d := mul_le_mul_of_nonneg_right o ep.le
    change (multiplier j+1/2500)*e ≤ 2*vLo*e at d
    have q : e/2500 ≤ 2*(b:ℝ)-s := by
      linarith only [d,su,widthL,show (multiplier j+1/2500)*e=multiplier j*e+e/2500 by ring,
        show 2*vLo*e=2*(vLo*e) by ring]
    have p := mul_le_mul_of_nonneg_right q l2.le
    change workScale N/5000 ≤ 2*((b:ℝ)*log 2)-(s:ℝ)*log 2
    have hmain : (3/5:ℝ)*workScale N ≤ e*log 2 := main.1
    linarith only [hmain,p,wBig,show e/2500*log 2=(e*log 2)/2500 by ring,
      show (2*(b:ℝ)-s)*log 2=2*((b:ℝ)*log 2)-(s:ℝ)*log 2 by ring]
  · rw [lv,lc]
    have d := mul_le_mul_of_nonneg_right t ep.le
    change (ch+1/200)*e ≤ 2*vLo*e at d
    have d' : ch*e+e/200 ≤ 2*(vLo*e) := by convert d using 1 <;> ring
    have q : e/200 ≤ 2*(b:ℝ)-c := by
      apply (le_sub_iff_add_le).mpr
      rw [add_comm]
      exact (add_le_add_left childUp _).trans (d'.trans (mul_le_mul_of_nonneg_left widthL (by norm_num)))
    have p := mul_le_mul_of_nonneg_right q l2.le
    have hmain : (3/5:ℝ)*workScale N ≤ e*log 2 := main.1
    linarith only [hmain,p,wBig,show e/200*log 2=(e*log 2)/200 by ring,
      show (2*(b:ℝ)-c)*log 2=2*((b:ℝ)*log 2)-(c:ℝ)*log 2 by ring]


abbrev sourceUpper10 (N : ℕ) := Wave3GPrivateTenCutoffs.target N (Fin.last 9)

theorem sourceUpper10_scale :
    Tendsto (fun N : ℕ => log (sourceUpper10 N:ℝ)/workScale N) atTop (𝓝 (25/46:ℝ)) := by
  have h := (tag_limit (Fin.last 9)).mul_const (log 2)
  have coeff : multiplier (Fin.last 9)*MainPrivateEntropyLimit.topRate*log 2=(25/46:ℝ) := by
    unfold multiplier MainPrivateEntropyLimit.topRate
    simp only [Fin.val_last,Nat.cast_ofNat]
    field_simp [(log_pos (by norm_num : (1:ℝ) < 2)).ne']
    norm_num
  rw [coeff] at h
  apply h.congr
  intro N
  unfold sourceUpper10 Wave3GPrivateTenCutoffs.target
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  ring

theorem sourceUpper10_log :
    ∀ᶠ N : ℕ in atTop,∀ p : ℕ,0 < p → p ≤ sourceUpper10 N →
      log (p:ℝ) ≤ (5/9:ℝ)*workScale N := by
  filter_upwards [sourceUpper10_scale.eventually (gt_mem_nhds (by norm_num : (25/46:ℝ) < 5/9)),
    workTop.eventually_gt_atTop 0] with N price wp
  intro p pp bound
  exact (log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr bound)).trans
    ((div_lt_iff₀ wp).mp price).le

end Wave3GMainRoute10

#print axioms Wave3GMainRoute10.actualBands10
#print axioms Wave3GMainRoute10.sourceUpper10_log
