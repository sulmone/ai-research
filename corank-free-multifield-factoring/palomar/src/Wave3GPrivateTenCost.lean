/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenSplit
public import MainPrivateEntropyCost
import all MainPrivateEntropyCost
import all MainPrivateScreenPrice

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenCost

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthWindowCase
open Wave3GPrivateTenBoxes Wave3GPrivateTenMask Wave3GPrivateTenEntropy
open Wave3GPrivateTenCutoffs (bits)
open KalaiClassLaw
open MainPrivateCumulativeCharge (rankCost)
open scoped Topology Classical BigOperators

open private each from MainPrivateScreenPrice
open private normalizedRank normalizedSize from MainPrivateEntropyCost

set_option maxHeartbeats 2900000
set_option maxRecDepth 14000

abbrev radius := Wave3GPrivateTenWindows.radius

def price (N : ℕ) (j : Fin 10) : ℕ := 64*bits N j

def window (N : ℕ) (j : Fin 10) : ℕ :=
  (2*count N j*radius N j+1)*((count N j).factorial*(16384*N.size.size^2)^(count N j))

def cost (N : ℕ) : ℕ := 256*(normTargetBits N+6)^2*∏ j : Fin 10,window N j

private theorem target : ∀ᶠ N : ℕ in atTop, normTargetBits N ≤
    (∑ j : Fin 10,count N j*centre N j)+(∑ j : Fin 10,count N j) := by
  have qp (j : Fin 10) : ∀ᶠ N : ℕ in atTop,0<count N j := by
    filter_upwards [(count_scale j).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<92/385)),
      scaleTop.eventually_gt_atTop 0] with N h ap
    exact_mod_cast ((div_pos_iff_of_pos_right ap).mp h)
  filter_upwards [eventually_all.mpr qp] with N kp
  have each (j : Fin 10) : (mass j:ℝ)*(normTargetBits N:ℝ)≤
      ((count N j*centre N j+count N j:ℕ):ℝ) := by
    have up := Nat.lt_floor_add_one ((mass j:ℝ)*(normTargetBits N:ℝ)/(count N j:ℝ))
    change (mass j:ℝ)*(normTargetBits N:ℝ)/(count N j:ℝ)<(centre N j:ℝ)+1 at up
    have h := (div_lt_iff₀ (Nat.cast_pos.mpr (kp j))).mp up
    push_cast
    linarith only [h]
  have m : (∑ j : Fin 10,(mass j:ℝ))=1 := by norm_num [Fin.sum_univ_succ,mass]
  have t:=sum_le_sum (s:=univ) (fun j _ => each j)
  rw [←sum_mul,m,one_mul] at t
  rw [←sum_add_distrib]
  exact_mod_cast t

theorem sizes :
    ∀ᶠ N : ℕ in atTop,6≤N.size ∧ ∀ j : Fin 10,
      0<count N j ∧ count N j≤N.size ∧ radius N j≤N.size ∧ 0<bits N j ∧ bits N j≤N.size := by
  filter_upwards [cutoffs,InputDegreeScale.sizeTop.eventually_ge_atTop 6] with N ⟨_,cut,_⟩ six
  refine ⟨six,?_⟩
  intro j
  have inBand : centre N j∈Icc (centre N j-radius N j) (centre N j+radius N j) :=
    mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  have four : 4≤centre N j := (cut ⟨j,centre N j,inBand⟩).1
  have bp : 0<bits N j :=
    (by decide : 0<4).trans_le (four.trans (cut ⟨j,centre N j,inBand⟩).2)
  have btop : bits N j≤topBits N := by
    unfold Wave3GPrivateTenCutoffs.bits
    apply Nat.div_le_of_le_mul
    have b : (j.val+1)^2*8975≤1150000 := by
      have jl : j.val+1≤10 := j.isLt
      have s := Nat.mul_le_mul_right 8975 (Nat.pow_le_pow_left jl 2)
      exact s.trans (by decide : 10^2*8975≤1150000)
    simpa only [mul_comm (topBits N),mul_assoc] using Nat.mul_le_mul_right (topBits N) b
  have ttop : topBits N≤N.size := by
    unfold topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have kp : 0<count N j := by
    by_contra! z
    have e := Nat.eq_zero_of_le_zero z
    simp only [centre,e,Nat.cast_zero,div_zero,Nat.floor_zero] at four
    omega
  have m : 0≤(mass j:ℝ) ∧ (mass j:ℝ)≤1 := by fin_cases j <;> norm_num [mass]
  have ns : normTargetBits N≤N.size := by unfold normTargetBits; omega
  have lo := Nat.floor_le (div_nonneg (mul_nonneg m.1 (Nat.cast_nonneg (normTargetBits N)))
    (Nat.cast_nonneg (count N j)))
  change (centre N j:ℝ)≤_ at lo
  have ck := (le_div_iff₀ (Nat.cast_pos.mpr kp)).mp lo
  have c1 : (1:ℝ)≤centre N j := by exact_mod_cast ((by decide : 1≤4).trans four)
  have low := mul_le_mul_of_nonneg_right c1 (Nat.cast_nonneg (count N j) : (0:ℝ)≤count N j)
  have high := mul_le_mul_of_nonneg_right m.2 (Nat.cast_nonneg (normTargetBits N))
  have qc : count N j≤normTargetBits N := by
    exact_mod_cast (show (count N j:ℝ)≤normTargetBits N by linarith only [ck,low,high])
  exact ⟨kp,qc.trans ns,(Nat.div_le_self _ _).trans (btop.trans ttop),bp,btop.trans ttop⟩

private theorem width :
    ∀ᶠ N : ℕ in atTop,∀ j : Fin 10,64*bits N j ≤ 8192*(N.size.size)^2*(2*radius N j+1) := by
  filter_upwards [(InputDegreeScale.sizeTop.comp InputDegreeScale.sizeTop).eventually_ge_atTop 1]
    with N size j
  have ss : 1≤N.size.size := size
  have npos : 0<N.size.size^2 := Nat.pow_pos (by omega : 0<N.size.size)
  have a := Nat.mod_lt (bits N j) npos
  have d := Nat.mod_add_div (bits N j) (N.size.size^2)
  change bits N j % N.size.size^2+N.size.size^2*radius N j=bits N j at d
  nlinarith only [a,d,Nat.zero_le (N.size.size* N.size.size*radius N j),Nat.zero_le (N.size.size^2)]

theorem relative : ∀ᶠ N : ℕ in atTop,
    denominator N (price N)*Fintype.card (Reduced N) ≤ numerator N*cost N := by
  filter_upwards [target,width,eventually_gt_atTop (0:ℕ)] with N tgt priceWidth pos
  let a (j : Fin 10) := (2*count N j*radius N j+1)*((count N j).factorial*(64*bits N j)^(count N j))
  let b (j : Fin 10) := 2^(count N j*centre N j)*2^(count N j)
  let c (j : Fin 10) := (2*radius N j+1)^(count N j)*2^(count N j*centre N j)
  have time : 2^normTargetBits N≤∏ j : Fin 10,b j := by
    dsimp only [b]
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) tgt
  have cls := (MainPrivateScreenCharge.classUpper pos).trans (Nat.mul_le_mul_left _ time)
  have joint : (∏ j : Fin 10,a j)*(∏ j : Fin 10,b j) ≤ (∏ j : Fin 10,c j)*∏ j : Fin 10,window N j := by
    rw [←prod_mul_distrib,←prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => each (c:=centre N j)
      (k:=count N j) (priceWidth j))
  let poly:=256*(normTargetBits N+6)^2
  calc
    _ ≤ (∏ j : Fin 10,a j)*(poly*∏ j : Fin 10,b j) := Nat.mul_le_mul_left _ cls
    _ = poly*((∏ j : Fin 10,a j)*∏ j : Fin 10,b j) := by ac_rfl
    _ ≤ poly*((∏ j : Fin 10,c j)*∏ j : Fin 10,window N j) := Nat.mul_le_mul_left _ joint
    _ = _ := by change poly*((∏ j : Fin 10,c j)*∏ j : Fin 10,window N j) =
                       (∏ j : Fin 10,c j)*(poly*∏ j : Fin 10,window N j)
                ac_rfl

def entropy (N : ℕ) := ∑ j : Fin 10,(count N j:ℝ)*log (count N j:ℝ)

private theorem logBound :
    ∀ᶠ N : ℕ in atTop,log (cost N:ℝ) ≤
      log (1024*3^10) + 22*log (N.size:ℝ) + entropy N + ∑ j : Fin 10,(count N j:ℝ)*rankCost N := by
  filter_upwards [sizes] with N size
  let n:=N.size
  let b:=N.size.size
  have np : 0<n := by have := size.1; dsimp only [n]; omega
  have bp : 0<b := Nat.size_pos.mpr np
  let w (j : Fin 10) := (count N j)^(count N j)*(16384*b^2)^(count N j)
  have field (j : Fin 10) : window N j≤(3*n^2)*w j := by
    have bounds:=size.2 j
    have m:=Nat.mul_le_mul bounds.2.1 bounds.2.2.1
    have wr : 2*count N j*radius N j+1≤3*n^2 := by
      dsimp only [n] at *
      nlinarith only [m,np]
    exact Nat.mul_le_mul wr (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))
  have tar : normTargetBits N+6≤2*n := by unfold normTargetBits; dsimp only [n]; have := size.1; omega
  have co := Nat.mul_le_mul (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left tar 2))
    (prod_le_prod₀ (s:=univ) (fun _ _ => Nat.zero_le _) (fun j _ => field j))
  have plain : cost N≤1024*3^10*n^22*(∏ j : Fin 10,w j) := by
    refine co.trans_eq ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  have fpos (j : Fin 10) : 0<window N j := Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.mul_pos (by decide : 0<16384) (Nat.pow_pos bp))))
  have cp : 0<cost N := Nat.mul_pos (by positivity) (prod_pos (fun j _ => fpos j))
  have wpos (j : Fin 10) : 0<w j := Nat.mul_pos (Nat.pow_pos (size.2 j).1)
    (Nat.pow_pos (Nat.mul_pos (by decide : 0<16384) (Nat.pow_pos bp)))
  have label (j : Fin 10) : log ((w j:ℕ):ℝ) = (count N j:ℝ)*log (count N j:ℝ)+(count N j:ℝ)*rankCost N := by
    change log (((count N j)^(count N j)*(16384*b^2)^(count N j):ℕ):ℝ)=_
    have kr : (0:ℝ) < count N j := Nat.cast_pos.mpr (size.2 j).1
    have br : (0:ℝ) < b := Nat.cast_pos.mpr bp
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by norm_num) (by positivity),log_pow]
    rfl
  have big := log_le_log (Nat.cast_pos.mpr cp) (Nat.cast_le.mpr plain : (cost N:ℝ)≤_)
  push_cast at big
  rw [log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun j _ => (Nat.cast_pos.mpr (wpos j) : (0:ℝ)<w j).ne')),
    log_mul (by norm_num) (by positivity),log_pow,Real.log_prod (fun j _ => (Nat.cast_pos.mpr (wpos j) : (0:ℝ)<w j).ne')] at big
  simp only [label,sum_add_distrib] at big
  dsimp only [entropy]
  push_cast at big
  rw [show (1024*3^10:ℝ)=60466176 by norm_num]
  simpa only [n,add_assoc] using big

private def budget (N : ℕ) :=
  log (1024*3^10)/H N + 22*(log (N.size:ℝ)/H N) + entropy N/H N +
    ∑ j : Fin 10,(count N j:ℝ)/rootScale N*(rankCost N/lam N)

private theorem predicted : Tendsto budget atTop (𝓝 (920/1155:ℝ)) := by
  have const : Tendsto (fun N => log (1024*3^10)/H N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Pi.inv_apply,mul_zero] using timeTop.inv_tendsto_atTop.const_mul (log (1024*3^10))
  have v : Tendsto (fun N => ∑ j : Fin 10, (count N j:ℝ)/rootScale N*(rankCost N/lam N)) atTop (𝓝 0) := by
    have each (j : Fin 10) := (count_scale j).mul normalizedRank
    simpa only [mul_zero,sum_const_zero] using tendsto_finsetSum (univ : Finset (Fin 10)) (fun j _ => each j)
  have e : Tendsto (fun N => entropy N/H N) atTop (𝓝 (920/1155:ℝ)) := by
    have ef := tendsto_finsetSum (univ : Finset (Fin 10)) (fun j _ => window_entropy j)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,entropy,sum_div,
      show (10:ℝ)*(92/1155)=920/1155 by norm_num] using ef
  have h := ((const.add (normalizedSize.const_mul 22)).add e).add v
  simpa only [budget,mul_zero,zero_add,add_zero] using! h

theorem coefficient (η : ℝ) (pos : 0<η) :
    ∀ᶠ N : ℕ in atTop, log (cost N:ℝ) ≤ (920/1155+η)*H N := by
  have upper := predicted.eventually (gt_mem_nhds (show (920/1155:ℝ)<920/1155+η by linarith))
  filter_upwards [logBound,timeTop.eventually_gt_atTop 0,upper] with N amount time cap
  have norm := div_le_div_of_nonneg_right amount time.le
  have price : log (cost N:ℝ)/H N≤budget N := by
    apply norm.trans_eq
    unfold budget
    simp only [add_div,Finset.sum_div,mul_div_assoc]
    congr 1
    apply sum_congr rfl
    intro j _
    change (count N j:ℝ)*(rankCost N/(rootScale N*lam N)) = _
    ring
  exact (div_le_iff₀ time).mp (price.trans cap.le)

end Wave3GPrivateTenCost

#print axioms Wave3GPrivateTenCost.relative
#print axioms Wave3GPrivateTenCost.coefficient
