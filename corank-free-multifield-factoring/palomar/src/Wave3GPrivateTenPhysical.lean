/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenCost

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPhysical

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation FifthIncoming
open Wave3GPrivateTenBoxes Wave3GPrivateTenMask Wave3GPrivateTenCost
open Wave3GPrivateTenSplit (logEdge supply)
open MainRoutedRational (lowEdge)
open Wave3GPrivateTenCutoffs (bits)
open KalaiClassLaw MainPrivateSharedDraw
open scoped Topology Classical BigOperators

set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

private theorem pricing (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, Odd N → ∀ mask : Mask N,
      (∀ i, (((sourcePrimes (lowEdge i.2.val)).filter (mask i)).card:ℝ)≤
        ((sourcePrimes (lowEdge i.2.val)).card:ℝ)/4) →
      (∀ j, 0<price N j) ∧
      (∀ i, (boxes N).quota i.1≤(usable mask i).card) ∧
      (∀ i, 2^i.2.val≤price N i.1*((usable mask i).card+1-(boxes N).quota i.1)) := by
  filter_upwards [cutoffs,sizes,logEdge,supply rh grh,
    LateInternalOverhead.polynomial 1 32 (by norm_num) (by norm_num) 2]
    with N ⟨_,cut,_⟩ ⟨_,size⟩ edge split poly
  intro odd mask few
  have cp (j : Fin 10) : 0<price N j := Nat.mul_pos (by decide) (size j).2.2.2.1
  refine ⟨cp,?_⟩
  have both (i : Bin N) :
      (boxes N).quota i.1≤(usable mask i).card ∧
      2^i.2.val≤price N i.1*((usable mask i).card+1-(boxes N).quota i.1) := by
    let a : ℝ := lowEdge i.2.val
    let t : ℝ := bits N i.1
    let L := log (2*a)
    let k := (boxes N).quota i.1
    let n := (usable mask i).card
    have tpos : 0<t := Nat.cast_pos.mpr (size i.1).2.2.2.1
    have apos : 0<a := by dsimp [a,lowEdge]; positivity
    have a1 : (1:ℝ)≤a := by dsimp [a, lowEdge]; exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 2)
    have Lpos : 0<L := log_pos (by linarith only [a1])
    have s1 : 1 ≤ i.2.val := (by decide : 1≤4).trans (cut i).1
    have E : (2:ℝ)*a=2^i.2.val := by
      dsimp only [a,lowEdge]
      rw [Nat.cast_pow,Nat.cast_ofNat,←pow_succ']
      congr 2
      omega
    have top : L≤t := by
      unfold L
      rw [E,log_pow]
      have nlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      calc
        _ ≤ (i.2.val:ℝ)*1 := mul_le_mul_of_nonneg_left (by linarith only [nlog]) (Nat.cast_nonneg _)
        _ ≤ _ := by simpa only [one_mul,mul_one] using (Nat.cast_le.mpr (cut i).2 : (i.2.val:ℝ)≤t)
    have p₁ : (32:ℝ)*(N.size:ℝ)^2≤exp (H N) := by
      rw [one_mul] at poly
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (N.size:ℝ)≤N.size+1) 2)
        (by norm_num : (0:ℝ)≤32)).trans poly
    have p₂ : exp (H N)≤a := (le_log_iff_exp_le apos).mp (edge i)
    have kd : (k:ℝ)≤N.size := Nat.cast_le.mpr (size i.1).2.1
    have td : t≤N.size := Nat.cast_le.mpr (size i.1).2.2.2.2
    have small : (k:ℝ)≤a/(32*t) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) tpos)).mpr
      have md := mul_le_mul kd td tpos.le (Nat.cast_nonneg (N.size) : (0:ℝ)≤N.size)
      have z := mul_le_mul_of_nonneg_left md (by norm_num : (0:ℝ)≤32)
      rw [pow_two] at p₁
      nlinarith only [z,p₁,p₂]
    have clean : a/(16*t)≤(n:ℝ) :=
      (div_le_div_of_nonneg_left apos.le (mul_pos (by norm_num) Lpos)
        (mul_le_mul_of_nonneg_left top (by norm_num))).trans (split odd mask few i)
    have dbl : a/(16*t)=2*(a/(32*t)) := by field_simp [tpos.ne']; ring
    have spare : a/(32*t)≤(n:ℝ)-k := by rw [dbl] at clean; linarith only [clean,small]
    have room : k≤n := by
      have z := div_nonneg apos.le (mul_nonneg (by norm_num : (0:ℝ)≤32) tpos.le)
      exact_mod_cast (show (k:ℝ)≤n by linarith only [spare,z])
    refine ⟨room,?_⟩
    have reserve := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<32) tpos)).mp
      (show a/(32*t)≤(n:ℝ)+1-k by linarith only [spare])
    have h : (2:ℝ)*a≤(64*t)*((n:ℝ)+1-k) := by nlinarith only [reserve]
    rw [E] at h
    have nn : k≤n+1 := room.trans (Nat.le_succ n)
    change 2^i.2.val≤(64*bits N i.1)*(n+1-k)
    exact_mod_cast (show (2:ℝ)^i.2.val≤((64*bits N i.1:ℕ):ℝ)*((n+1-k:ℕ):ℝ) by
      rw [Nat.cast_sub nn,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
      exact h)
  exact ⟨fun i => (both i).1,fun i => (both i).2⟩

/-- On any reached main field with at most one quarter of each centered
band erased, the exact completed binary class sampler supplies the ten
screen quota density. The same density holds in every selected good genus. -/
theorem retained_row_mass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {η : ℝ} (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,∀ [IsDomain (Zsqrtd (disc N))] [Fintype (G N)],
      ∀ {K : ℕ} (np : 0<N) (hK : cap N≤2^K) (mask : Mask N), Odd N → MainPrivateGenusLimit.Rough N →
      (∀ i, (((sourcePrimes (lowEdge i.2.val)).filter (mask i)).card:ℝ)≤
        ((sourcePrimes (lowEdge i.2.val)).card:ℝ)/4) →
        exp (-(η*H N))≤formMass hK (good np (represented mask)) ∧
        ∀ I∈good np (represented mask),
          exp (-((920/1155+η)*H N))≤formMass hK (rows np (represented mask) I) := by
  filter_upwards [pricing rh grh,physical,relative,coefficient η ep,
    MainPrivateGenusLimit.eventualCap ep] with N p law rel coef genus
  intro dom cls K np hK mask odd rough goodBands
  obtain ⟨Cp,room,edge⟩ := p odd mask goodBands
  obtain ⟨_,gen,rows⟩ := law np hK mask (price N) Cp room edge
  have search : 0<N.size.size := Nat.size_pos.mpr (Nat.size_pos.mpr np)
  have wh (j : Fin 10) : 0<window N j := Nat.mul_pos (Nat.succ_pos _)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.mul_pos (by decide : 0<16384) (Nat.pow_pos search))))
  have costp : (0:ℝ)<cost N := Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (prod_pos (fun j _ => wh j)))
  have denp : 0<denominator N (price N) :=
    prod_pos (fun j _ => Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Cp j))))
  have clspos : (0:ℝ)<Fintype.card (Reduced N) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (nonempty_reduced np))
  have den : (0:ℝ)<(denominator N (price N):ℝ)*Fintype.card (Reduced N) :=
    mul_pos (Nat.cast_pos.mpr denp) clspos
  have cmp : 1/(cost N:ℝ) ≤ (numerator N:ℝ)/((denominator N (price N):ℝ)*Fintype.card (Reduced N)) := by
    apply (div_le_div_iff₀ costp den).mpr
    rw [one_mul]
    exact_mod_cast rel
  have torEq : (MainPrivateSharedClass.torsion (G N)).card = MainPrivateGenusLimit.squareMapCard N := by
    rw [MainPrivateGenusLimit.squareMapCard_eq np,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun x : G N=>x^2=1)).symm
  have torp : (0:ℝ)<MainPrivateGenusLimit.squareMapCard N :=
    Nat.cast_pos.mpr (MainPrivateGenusLimit.squareMapCard_positive np)
  have costExp := (log_le_iff_le_exp costp).mp coef
  constructor
  · apply le_trans _ gen
    rw [torEq,exp_neg,←one_div]
    exact one_div_le_one_div_of_le torp (genus rough)
  · intro I hi
    apply le_trans _ (cmp.trans (rows I hi))
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le costp costExp

end Wave3GPrivateTenPhysical

#print axioms Wave3GPrivateTenPhysical.retained_row_mass
