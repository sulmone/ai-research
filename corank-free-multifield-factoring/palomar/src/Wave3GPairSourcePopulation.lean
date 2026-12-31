/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AuxiliaryRationalReference
public import Wave3GSourceGuardPrice
public import Wave3GSourcePointDebit
import all AuxiliaryRationalReference

@[expose] public section

noncomputable section
namespace Wave3GPairSourcePopulation

open Real Filter Finset IntegerInputScales AuxiliaryPrintedScales FifthIncoming FifthOwnRationalPopulation
open Coppersmith CoppersmithUnaryPeeling
open scoped Classical Topology
set_option maxHeartbeats 4600000
set_option maxRecDepth 15000

private theorem half_room {M u : ℕ} (big : 4≤M)
    (top : (u:ℝ)≤(M:ℝ)^(1/2:ℝ)) : u≤3*M/4 := by
  have M4 : 4≤(M:ℝ) := Nat.cast_le.mpr big
  have M0 : 0≤(M:ℝ) := Nat.cast_nonneg _
  have half : (M:ℝ)^(1/2:ℝ)≤(M:ℝ)/2 := by
    rw [←sqrt_eq_rpow]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_right M4 M0]
  have le : (2:ℝ)*u≤M := by linarith only [top.trans half]
  have q : 2*u≤M := by exact_mod_cast le
  omega

private theorem height_sq {κ : ℝ} {N : ℕ} (Np : 0<N) : (height κ N)^2≤N := by
  let d := ActualFieldDegree.degree κ N
  have d2 : (2:ℝ)≤d := Nat.cast_le.mpr ((by decide : 2≤3).trans (ActualFieldDegree.rounding _).2.1)
  have Nr : 0<(N:ℝ) := Nat.cast_pos.mpr Np
  have lo : (height κ N:ℝ)≤(N:ℝ)^(1/(d:ℝ)) := Nat.floor_le (rpow_nonneg Nr.le _)
  have hi : ((N:ℝ)^(1/(d:ℝ)))^2≤N := by
    rw [←rpow_natCast,←rpow_mul Nr.le]
    have q : (1/(d:ℝ))*(2:ℕ)≤1 := by
      rw [div_mul_eq_mul_div,one_mul,Nat.cast_ofNat]
      exact (div_le_one (by linarith only [d2])).mpr d2
    exact (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr Np) q).trans_eq (rpow_one _)
  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) lo 2).trans hi

/-- A fixed incoming rational prime in the reached peeling band has
enough actual unrooted source points on all but an exponentially small
fraction of the original shared addresses. -/
theorem actual (rh : RiemannHypothesis) {B margin ε : ℝ} {step : PeelingStepR}
    (close : b_copp < B) (Bcap : B≤24/25) (mp : 0 < margin)
    (incoming : B ≤ step.pLo) (valid : PeelingStepValidAt B kappa_u eta_copp margin step)
    (ep : 0 < ε) (small : ε≤1/20) :
    ∀ᶠ N : ℕ in atTop, ∀p : ℕ,p.Prime → p≤alphabet kappa_u step.pHi N →
      let W := (step.pHi+B)/2
      let M := height kappa_u N
      let V := alphabet kappa_u W N
      let y := alphabet kappa_u step.pLo N
      let j := ShortDescent.angleBins N
      let b := 1/(3*kappa_u*step.pLo)
      let S := fun Q r => points y M V p Q r
      let Good := fun Q r => ¬bad j y M V p Q r
      0<envSize M ∧
      (∀Q∈fieldPrimes M,∀r∈offsets M,Good Q r →
        2≤(S Q r).card ∧ exp ((B-b-3*ε)*H N)≤((S Q r).card:ℝ)) ∧
      badChance j y M V p≤exp (-((B-b-2*ε)*H N)) := by
  let κ := kappa_u
  let W := (step.pHi+B)/2
  let a := step.pLo
  let z := step.pHi
  let k := 1/(3*κ*a)
  have κp : 0<κ := kappa_u_pos
  have κ1 : 1≤κ := by linarith only [kappa_u_bounds.1,show κ=kappa_u from rfl]
  obtain ⟨fit,_⟩ := Wave3GPeelingRanges.peelingFits close Bcap mp.le (small.trans (by norm_num)) incoming valid
  have a9 : (9/10:ℝ)<a := by dsimp only [a]; linarith only [incoming,close,b_copp_bounds.1]
  have ap := (by norm_num : (0:ℝ)<9/10).trans a9
  have zp : 0<z := ap.trans_le valid.2.1.le
  have Wp : 0<W := (by norm_num : (0:ℝ)<1/2).trans fit.widthLow
  have k4 : k<2/5 := by
    dsimp only [k]
    apply (div_lt_iff₀ (by positivity : 0<3*κ*a)).mpr
    have r := mul_le_mul_of_nonneg_right κ1 ap.le
    nlinarith only [r,a9]
  have kEq : 1/κ/(3*a)=k := by dsimp only [k]; rw [div_div]; congr 1;ring
  have rate := AuxiliaryRationalReference.actual rh κ W κ a κ z z ε κp Wp κp ap κp zp ep
    (by rw [kEq];linarith only [k4,a9]) (fun N => log (alphabet κ z N:ℝ))
    (alphabetScale κ z κp zp)
  have Apos : 0<B-k-ε := by linarith only [close,b_copp_bounds.1,k4,small]
  filter_upwards [rate,
    AuxiliaryFieldGeometry.alphabetPower κ κ W (1/2) κp κp Wp (by norm_num),
    AuxiliaryFieldGeometry.alphabetPower κ κ a (1/2) κp κp ap (by norm_num),
    AuxiliaryFieldGeometry.alphabetPower κ κ z (1/2) κp κp zp (by norm_num),
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually AuxiliaryFieldGeometry.priceSmall,
    Wave3GSourceGuardPrice.grid_prefactor 21120 ε ep,
    OriginalWeightedExcess.meshPrices 0 0 1 le_rfl le_rfl zero_lt_one,
    timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log 4/(min ε (B-k-ε))),
    eventually_gt_atTop (0:ℕ)] with N ref Wcap acap zcap M32 cost pref angle Hp Hlarge Np
  intro p pp upper W' M V y j b S Good
  let m := reference y M V p
  have h := ref 1 p pp.pos upper (Or.inl rfl) (by
    rw [Nat.cast_one,log_one,add_zero]
    exact log_le_log (Nat.cast_pos.mpr pp.pos) (Nat.cast_le.mpr upper))
  have refLe : AuxiliaryTaggedPopulation.reference 1 p y M V≤ m := by
    unfold AuxiliaryTaggedPopulation.reference m reference
    simp only [Nat.cast_one,one_mul,nums]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (card_le_card ((erase_subset _ _).trans (erase_subset _ _)))
  have mLo : exp ((B-k-ε)*H N)≤ m := by
    have n : 2*W-z-1/κ/(3*a)-ε=B-k-ε := by rw [kEq];dsimp only [W,z];ring
    rw [n] at h
    exact h.trans refLe
  have mP := (exp_pos _).trans_le mLo
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have ml : 0<log (M:ℝ) := log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le M32))
  have env : 0<envSize M := (div_pos (sq_pos_of_pos Mp) (mul_pos (by norm_num) ml)).trans_le
    (envLower rh M32 cost)
  have M4 : 4≤M := (by decide : 4≤32).trans M32
  have short : max (max p y) V≤3*M/4 :=
    max_le (max_le (upper.trans (half_room M4 zcap)) (half_room M4 acap)) (half_room M4 Wcap)
  have V2 : V^2≤M := by
    have eq : ((M:ℝ)^(1/2:ℝ))^2=M := by
      rw [←rpow_natCast,←rpow_mul Mp.le,show (1/2:ℝ)*(2:ℕ)=1 by norm_num,rpow_one]
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg V) Wcap 2).trans_eq eq
  have M2 : M^2≤N := height_sq Np
  have MT : tops M V p*V≤M^2 := calc
    _ ≤ (M*V)*V := Nat.mul_le_mul_right V (Nat.div_le_self _ _)
    _ = M*V^2 := by ring
    _ ≤ M^2 := by simpa only [pow_two] using Nat.mul_le_mul_left M V2
  have Tsize : ((tops M V p*V).size:ℝ)≤N.size := Nat.cast_le.mpr (Nat.size_le_size (MT.trans M2))
  have logM : log (M:ℝ)≤N.size := by
    have MN := (Nat.le_mul_of_pos_right M (by omega : 0<M)).trans (by simpa only [pow_two] using M2)
    have q := log_le_log Mp (Nat.cast_le.mpr (MN.trans (Nat.lt_size_self N).le))
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at q
    have n : log 2≤1 := by
      have le := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith only [le]
    exact q.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) n)
  have j1 : 1≤j := angle.1
  have j1R : (1:ℝ)≤j := Nat.one_le_cast.mpr j1
  have poly : (4+(j:ℝ)^4)*(4224*log (M:ℝ)*((tops M V p*V).size:ℝ))≤exp (ε*H N) := by
    have left : 4+(j:ℝ)^4≤5*(j:ℝ)^4 := by linarith only [one_le_pow₀ (n:=4) j1R]
    have right : 4224*log (M:ℝ)*((tops M V p*V).size:ℝ)≤4224*(N.size:ℝ)^2 := by
      have h := mul_le_mul logM Tsize (Nat.cast_nonneg _) (Nat.cast_nonneg _ : (0:ℝ)≤N.size)
      convert mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤4224) using 1 <;> ring
    apply (mul_le_mul left right (by positivity) (by positivity)).trans
    convert pref j (Or.inl rfl) using 1
    ring
  have failure := badChanceBound (show 0<j by omega) M4 pp short env mP
  have relative := relativeErrorFromRH rh M32 mP cost MT
  have tail : badChance j y M V p≤exp (-((B-k-2*ε)*H N)) := by
    calc
      _ ≤ (4+(j:ℝ)^4)*(paidError y M V p/m^2) := failure.trans_eq (by ring)
      _ ≤ ((4+(j:ℝ)^4)*(4224*log (M:ℝ)*((tops M V p*V).size:ℝ)))/m := by
        have h := mul_le_mul_of_nonneg_left relative
          (add_nonneg (by norm_num : (0:ℝ)≤4) (pow_nonneg (Nat.cast_nonneg j) 4))
        apply h.trans_eq
        change (4+(j:ℝ)^4)*(4224*log (M:ℝ)*((tops M V p*V).size:ℝ)/m)=_
        ring
      _ ≤ exp (ε*H N)/exp ((B-k-ε)*H N) :=
        div_le_div_of_nonneg_right poly mP.le |>.trans
          (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) mLo)
      _ = _ := by rw [←exp_sub]; congr 1;ring
  have paid : log 4≤ min ε (B-k-ε)*H N := by
    have p := (div_le_iff₀ (lt_min ep Apos)).mp Hlarge
    simpa only [mul_comm] using p
  have big : (4:ℝ)≤exp ((B-k-ε)*H N) := by
    rw [←exp_log (by norm_num : (0:ℝ)<4),exp_le_exp]
    exact paid.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) Hp.le)
  refine ⟨env,?_ ,tail⟩
  intro Q hQ r hr good
  have enough := (acceptedBounds M4 (show 0<j by omega) hQ good).1
  have m4 := big.trans mLo
  have two : (2:ℝ)≤((S Q r).card:ℝ) := by
    change reference y M V p/2≤((S Q r).card:ℝ) at enough
    linarith only [m4,enough]
  refine ⟨by exact_mod_cast two,?_⟩
  have room : exp ((B-k-3*ε)*H N)≤exp ((B-k-ε)*H N)/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,←exp_log (by norm_num : (0:ℝ)<2),←exp_add,exp_le_exp]
    have a := paid.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) Hp.le)
    have b : log 2 ≤ log 4 := log_le_log (by norm_num) (by norm_num)
    linarith only [a,b,mul_nonneg ep.le Hp.le]
  exact room.trans ((div_le_div_of_nonneg_right mLo (by norm_num)).trans enough)

end Wave3GPairSourcePopulation

#print axioms Wave3GPairSourcePopulation.actual
