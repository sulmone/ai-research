/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GRationalNearGuard
public import FifthChildRationalPopulation
public import AuxiliaryPrintedEndpoint
public import AuxiliaryFieldGeometry
public import OriginalWeightedExcess
import all FifthChildRationalPopulation
import all AuxiliaryPrintedEndpoint
import all AuxiliaryFieldGeometry
import all OriginalWeightedExcess

@[expose] public section

noncomputable section
namespace Wave3GRationalGridPrice

open Real Filter Finset IntegerInputScales FifthChildRationalGrid FifthIncoming FifthOwnRationalPopulation
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open scoped Classical Topology
set_option maxHeartbeats 1800000

/-- The grid-bad part of the actual marked rational environments has
the normalized GRH residual charge, without requiring q to exceed
the rational width. -/
theorem bad_mass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ (q y j M V : ℕ) [Fact q.Prime],0<j → 32≤M → 0<V →
      y≤3*M/4 → V≤3*M/4 → q≤3*M/4 → productEnd M V≤M^2 → primePrice M≤(M:ℝ)/32 →
      let m := childReference q y M V
      0<m →
      markedMean q M (fun Q r s =>
        if m^2/(j:ℝ)^4<sumErrors C q y j M V Q r s then 1 else 0)≤
        4224*log (M:ℝ)*((productEnd M V).size:ℝ)*(j:ℝ)^4/m := by
  obtain ⟨C,C0,grid⟩ := integratedCells grh
  refine ⟨C,C0,?_⟩
  intro q y j M V prime jp M32 Vp yM VM qM room primeCost m mp
  have Mp : 0<M := (by decide : 0<32).trans_le M32
  have qp := prime.out.pos
  have lmp : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have env : 0<envSize M :=
    (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr Mp)) (mul_pos (by norm_num) lmp)).trans_le
      (envLower rh M32 primeCost)
  have expected := normalizedCells (qp.trans_le qM) env (grid q y j M V jp Mp Vp yM VM qM)
  have fail := FifthChildRationalPopulation.finiteFailureBound rh M32 qp mp primeCost room
  have pos := sq_pos_of_pos (div_pos mp (by norm_num : (0:ℝ)<4))
  have small : FifthChildRationalGrid.paidError q y M V≤4224*log (M:ℝ)*((productEnd M V).size:ℝ)*m := by
    unfold failureBound at fail
    rw [←div_div] at fail
    change FifthChildRationalGrid.paidError q y M V/(m/4)^2≤67584*log (M:ℝ)*((productEnd M V).size:ℝ)/m at fail
    have top := (div_le_iff₀ pos).mp fail
    apply top.trans_eq
    field_simp [mp.ne']
    ring
  have h := Wave3GRationalNearGuard.bad_mass C m (FifthChildRationalGrid.paidError q y M V) jp mp expected
  apply h.trans
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans_eq (by field_simp [mp.ne'])

/-- GRH cell discrepancies fit the declared grid allowance even when
the modulus is below the denominator width. -/
theorem whole_allowance {C : ℝ} (C0 : 0≤C) {q y j M V Q : ℕ}
    (qp : 0<q) (jp : 0<j) (M32 : 32≤M) (hQ : Q∈fieldPrimes M)
    (B1 : 1≤(childDenominatorsAt q V).card)
    (central : 32*C*(q:ℝ)^(33/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)*((V:ℝ)+2)*(j:ℝ)^2≤
      (childNumerators q y M V).card) :
    childAllowance C q M V Q≤childReference q y M V/(j:ℝ)^2 := by
  let A : ℝ := (childNumerators q y M V).card
  let B : ℝ := (childDenominatorsAt q V).card
  let F := C*(q:ℝ)^(1/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)
  let S := sqrt (B*(1+((V+1:ℕ):ℝ)/q))
  have qP : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have q1 : 1≤(q:ℝ) := Nat.one_le_cast.mpr qp
  have jP : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have Mpos : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have b1 : 1≤B := Nat.one_le_cast.mpr B1
  have b0 := zero_le_one.trans b1
  have F0 : 0≤F := by dsimp only [F];positivity
  have V2 : 1≤(V:ℝ)+2 := by linarith only [(Nat.cast_nonneg V : (0:ℝ)≤V)]
  have den : ((V+1:ℕ):ℝ)/(q:ℝ)≤(V:ℝ)+1 := by
    rw [Nat.cast_add,Nat.cast_one]
    exact div_le_self (by positivity) q1
  have r : S≤B*((V:ℝ)+2) := by
    dsimp only [S]
    apply (sqrt_le_iff.mpr ?_)
    refine ⟨by positivity,?_⟩
    have e := mul_le_mul_of_nonneg_left (show 1+((V+1:ℕ):ℝ)/q≤(V:ℝ)+2 by linarith only [den]) b0
    have p : 1≤B*((V:ℝ)+2) := by simpa using mul_le_mul b1 V2 zero_le_one b0
    exact e.trans (le_self_pow₀ p (by decide : 2≠0))
  have Qgap : (M:ℝ)/2≤((Q-1:ℕ):ℝ) := by
    have lo := (fieldPrimeData hQ).2.1
    have hi : (M:ℝ)≤2*((Q-1:ℕ):ℝ) := by exact_mod_cast (show M≤2*(Q-1) by omega)
    linarith only [hi]
  have Qp := (half_pos Mpos).trans_le Qgap
  have use : childAllowance C q M V Q=2*F*S/((Q-1:ℕ):ℝ) := by
    unfold childAllowance OriginalSmoothRationalGrid.allowance
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    dsimp only [F,S,B,SmoothPrefixTransfer.loss]
    norm_num
    ring
  have central' : 32*F*(q:ℝ)*((V:ℝ)+2)*(j:ℝ)^2≤A := by
    have eq : 32*F*(q:ℝ)=32*C*(q:ℝ)^(33/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ) := by
      dsimp only [F]
      have qpow : (q:ℝ)^(1/32:ℝ)*(q:ℝ)=(q:ℝ)^(33/32:ℝ) := by
        nth_rw 2 [←rpow_one (q:ℝ)]
        rw [←rpow_add qP]
        congr 1
        norm_num
      rw [show (32*(C*(q:ℝ)^(1/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)))*(q:ℝ)=
        32*C*((q:ℝ)^(1/32:ℝ)*(q:ℝ))*(numeratorEnd M V:ℝ)^(17/32:ℝ) by ring,qpow]
    rw [eq]
    exact central
  rw [use]
  have b := mul_le_mul_of_nonneg_left r (show 0≤2*F by positivity)
  apply (div_le_div₀ (by positivity) b (half_pos Mpos) Qgap).trans
  change 2*F*(B*((V:ℝ)+2))/((M:ℝ)/2)≤A*B/((q:ℝ)*(M:ℝ))/(j:ℝ)^2
  rw [div_div,div_le_div_iff₀ (half_pos Mpos) (by positivity)]
  have v := mul_le_mul_of_nonneg_right central' (show 0≤B*((M:ℝ)/2) by positivity)
  nlinarith only [v,show 0≤F*B*((V:ℝ)+2)*(q:ℝ)*(M:ℝ)*(j:ℝ)^2 by positivity]

theorem cell_allowance {C : ℝ} (C0 : 0≤C) {q y j M V Q i k : ℕ}
    (qp : 0<q) (jp : 0<j) (M32 : 32≤M) (hQ : Q∈fieldPrimes M)
    (B1 : 1≤(childDenominatorsAt q V).card)
    (central : 32*C*(q:ℝ)^(33/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)*((V:ℝ)+2)*(j:ℝ)^2≤
      (childNumerators q y M V).card) :
    cellAllowance C q j M V Q i (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤
      childReference q y M V/(j:ℝ)^2 :=
  (allowanceMono C0).trans (whole_allowance C0 qp jp M32 hQ B1 central)

/-- The allowance is work-scale smaller than an actual occupied
rational box, despite allowing q below the denominator width. -/
theorem whole_allowance_mesh {κ W C : ℝ} (κp : 0<κ) (Wp : 0<W) (W1 : W<1) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀q y j : ℕ,0<q → 0<j → log (j:ℝ)≤H N →
      let M := AuxiliaryPrintedScales.height κ N
      let V := AuxiliaryPrintedScales.alphabet κ W N
      q≤V → 1≤childReference q y M V →
      ∀Q∈fieldPrimes M,childAllowance C q M V Q≤childReference q y M V/(j:ℝ)^2 := by
  let K := max 1 C
  have Kp : 0<K := zero_lt_one.trans_le (le_max_left _ _)
  have alpha : 0<1/κ := one_div_pos.mpr κp
  have low := (AuxiliaryPrintedScales.heightScale κ κp).eventually (lt_mem_nhds (half_lt_self alpha))
  have high := (AuxiliaryPrintedScales.alphabetScale κ W κp Wp).eventually (gt_mem_nhds W1)
  filter_upwards [low,high,timeTop.eventually_ge_atTop (max 1 (log (32*K))),
    scaleTop.eventually_ge_atTop (40*κ),timeTop.eventually_gt_atTop 0,workTop.eventually_gt_atTop 0,
    (AuxiliaryFieldGeometry.heightTop κ κp).eventually_ge_atTop 32] with
      N Mh Vl time scale Hp Wbig M32
  intro q y j qp jp jLog M V qV ref Q hQ
  let X := numeratorEnd M V
  let A := ((childNumerators q y M V).card:ℝ)
  let B := ((childDenominatorsAt q V).card:ℝ)
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have V1 : 1≤(V:ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have qP : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have jP : 0<(j:ℝ) := Nat.cast_pos.mpr jp
  have H1 : 1≤H N := (le_max_left _ _).trans time
  have Mlog : 20*H N≤log (M:ℝ) := by
    have a := (lt_div_iff₀ Wbig).mp Mh
    have b := mul_le_mul_of_nonneg_right scale Hp.le
    change (40*κ)*H N≤workScale N at b
    have c := mul_le_mul_of_nonneg_left b (show 0≤(1/κ)/2 by positivity)
    have k : ((1/κ)/2)*(40*κ*H N)=20*H N := by field_simp [κp.ne'];ring
    exact (k ▸ c).trans a.le
  have Vlog : log (V:ℝ)≤H N := by
    have h := (div_lt_iff₀ Hp).mp Vl
    simpa only [one_mul] using h.le
  have qLog := (log_le_log qP (Nat.cast_le.mpr qV)).trans Vlog
  have xPos : 0<X := by
    apply Nat.div_pos _ (by decide : 0<8)
    exact (by decide : 8≤32).trans (M32.trans (Nat.le_mul_of_pos_right M (Nat.pow_pos (by decide))))
  have xP : 0<(X:ℝ) := Nat.cast_pos.mpr xPos
  have xLog : log (X:ℝ)≤log (M:ℝ)+log (V:ℝ) := by
    have upper := log_le_log xP (show (X:ℝ)≤(M:ℝ)*V by
      exact_mod_cast (Nat.div_le_self (M*V) 8))
    rwa [log_mul Mp.ne' Vp.ne'] at upper
  have v2Log : log ((V:ℝ)+2)≤3*H N := by
    have a := log_le_log (show 0<(V:ℝ)+2 by positivity) (show (V:ℝ)+2≤3*V by linarith only [V1])
    rw [log_mul (by norm_num) Vp.ne'] at a
    linarith only [a,Vlog,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have mAB : (q:ℝ)*(M:ℝ)≤A*B := by
    change 1≤(A*B)/((q:ℝ)*M) at ref
    exact (one_le_div (mul_pos qP Mp)).mp ref
  have Bpos : 0<B := pos_of_mul_pos_right ((mul_pos qP Mp).trans_le mAB) (Nat.cast_nonneg _)
  have B1 : 1≤(childDenominatorsAt q V).card := Nat.cast_pos.mp Bpos
  have BV : B≤V := by
    have h := (card_le_card (s:=childDenominatorsAt q V) (t:=Icc 1 V) (by
      intro n hn
      have h := (mem_filter.mp hn).1
      exact mem_Icc.mpr ⟨(denominatorData h).1.pos,denominatorLe h⟩))
    exact Nat.cast_le.mpr (h.trans_eq (by rw [Nat.card_Icc];omega))
  have A0 : 0≤A := Nat.cast_nonneg _
  have lowerA : ((q:ℝ)*M)/V≤A := (div_le_iff₀ Vp).mpr
    (mAB.trans (mul_le_mul_of_nonneg_left BV A0))
  have eqM : 32*K*(q:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)*((V:ℝ)+2)*(j:ℝ)^2*(V:ℝ)≤M := by
    apply (log_le_log_iff (by positivity) Mp).mp
    have c1 : 0<32*K := mul_pos (by norm_num) Kp
    have c2 := mul_pos c1 (rpow_pos_of_pos qP (1/32:ℝ))
    have c3 := mul_pos c2 (rpow_pos_of_pos xP (17/32:ℝ))
    have c4 := mul_pos c3 (show 0<(V:ℝ)+2 by positivity)
    have c5 := mul_pos c4 (pow_pos jP 2)
    rw [log_mul c5.ne' Vp.ne',log_mul c4.ne' (pow_pos jP _).ne',
      log_mul c3.ne' (show (V:ℝ)+2≠0 by positivity),log_mul c2.ne' (rpow_pos_of_pos xP _).ne',
      log_mul c1.ne' (rpow_pos_of_pos qP _).ne',log_rpow qP,log_rpow xP,log_pow]
    have t := (le_max_right _ _).trans time
    norm_num only [Nat.cast_ofNat]
    linarith only [t,qLog,xLog,Vlog,v2Log,jLog,Mlog,Hp.le]
  have central : 32*C*(q:ℝ)^(33/32:ℝ)*(X:ℝ)^(17/32:ℝ)*((V:ℝ)+2)*(j:ℝ)^2≤A := by
    apply le_trans _ lowerA
    apply (le_div_iff₀ Vp).mpr
    have qPow : (q:ℝ)^(33/32:ℝ)=(q:ℝ)^(1/32:ℝ)*q := by
      rw [show (33/32:ℝ)=1/32+1 by norm_num,rpow_add qP,rpow_one]
    rw [qPow]
    have h := mul_le_mul_of_nonneg_left eqM qP.le
    have k := mul_le_mul_of_nonneg_right (le_max_right 1 C)
      (show 0≤32*((q:ℝ)^(1/32:ℝ)*q)*(X:ℝ)^(17/32:ℝ)*((V:ℝ)+2)*(j:ℝ)^2*(V:ℝ) by positivity)
    nlinarith only [h,k]
  exact whole_allowance C0 qp jp M32 hQ B1 central

theorem allowance_mesh {κ W C : ℝ} (κp : 0<κ) (Wp : 0<W) (W1 : W<1) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀q y j : ℕ,0<q → 0<j → log (j:ℝ)≤H N →
      let M := AuxiliaryPrintedScales.height κ N
      let V := AuxiliaryPrintedScales.alphabet κ W N
      q≤V → 1≤childReference q y M V →
      ∀Q∈fieldPrimes M,∀i k,cellAllowance C q j M V Q i
        (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤
          childReference q y M V/(j:ℝ)^2 := by
  filter_upwards [whole_allowance_mesh κp Wp W1 C0] with N ready
  intro q y j qp jp jlog M V qV ref Q hQ i k
  exact (allowanceMono C0).trans (ready q y j qp jp jlog qV ref Q hQ)

theorem allowance_at_input {κ W C : ℝ} (κp : 0<κ) (Wp : 0<W) (W1 : W<1) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀q y : ℕ,0<q →
      let M := AuxiliaryPrintedScales.height κ N
      let V := AuxiliaryPrintedScales.alphabet κ W N
      let j := ShortDescent.angleBins N
      q≤V → 1≤childReference q y M V →
      ∀Q∈fieldPrimes M,∀i k,cellAllowance C q j M V Q i
        (RationalGridEnergy.cell (childDenominatorsAt q V) (bkey j V) k)≤
          childReference q y M V/(j:ℝ)^2 := by
  filter_upwards [allowance_mesh κp Wp W1 C0,
    OriginalWeightedExcess.meshPrices 0 0 1 le_rfl le_rfl zero_lt_one] with N price angles
  intro q y qp M V j qV ref Q hQ i k
  have jP : 0<(j:ℝ) := Nat.cast_pos.mpr angles.1
  have jLog : log (j:ℝ)≤H N := by
    have t := angles.2.2
    change (j:ℝ)*exp (-1*H N)≤(D N)^(-(0*IntegerInputScales.B N+0)) at t
    have t' : (j:ℝ)*exp (-H N)≤1 := by simpa only [neg_one_mul,zero_mul,zero_add,neg_zero,rpow_zero] using t
    have h := log_le_log (mul_pos jP (exp_pos _)) t'
    rw [log_mul jP.ne' (exp_pos _).ne',log_one,log_exp] at h
    linarith only [h]
  exact price q y j qp angles.1 jLog qV ref Q hQ i k

end Wave3GRationalGridPrice

#print axioms Wave3GRationalGridPrice.bad_mass
#print axioms Wave3GRationalGridPrice.cell_allowance

#print axioms Wave3GRationalGridPrice.allowance_at_input

#print axioms Wave3GRationalGridPrice.allowance_mesh
