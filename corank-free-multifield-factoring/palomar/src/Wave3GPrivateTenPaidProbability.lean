/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidTransfer
public import LateAuxiliaryPoolBudget
import all LateAuxiliaryPoolBudget

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPaidProbability

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open Wave3GPrivateTenPaidScan
open Wave3GPrivateTenPaidBook
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open LateAuxiliaryPoolBudget (upper)
open FastEllipticTargetOnly (TargetTriples)
open KalaiClassLaw
open scoped Classical Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 14500

private theorem tiny (n : ℕ) (large : 16≤n) :
    (40*(n:ℝ))/(2:ℝ)^(128*n)≤1/(2:ℝ)^n := by
  have a : n≤2^n := Nat.le_of_lt (Nat.lt_two_pow_self (n:=n))
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show n+6≤127*n by omega)
  rw [pow_add] at b
  have h : 40*n≤2^(127*n) := by
    nlinarith only [Nat.mul_le_mul_left 40 a,b,show (2:ℕ)^6=64 by decide]
  have cast : 40*(n:ℝ)≤(2:ℝ)^(127*n) := by exact_mod_cast h
  have den : (0:ℝ)<2^n := by positivity
  rw [div_le_div_iff₀ (by positivity) den,one_mul,show 128*n=127*n+n by omega,pow_add]
  exact mul_le_mul_of_nonneg_right cast den.le

private theorem affordable {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ)
    (small : (rawRate B ζ:ℝ)<3) :
    ∀ᶠ N : ℕ in atTop,(raw N B ζ:ℝ)*(40*(N.size:ℝ))/(2:ℝ)^(128*N.size)≤exp (-H N) := by
  have rpos : (0:ℝ)<rawRate B ζ := by unfold rawRate; push_cast; linarith only [bp,zp]
  have rp := (LatePrivateCutoffs.units_limit rpos).eventually (gt_mem_nhds small)
  have big := (AuxiliaryPrintedScales.alphabetScale LateAuxiliarySchedule.mainD 1024
    (by norm_num [LateAuxiliarySchedule.mainD]) (by norm_num)).eventually (lt_mem_nhds (by norm_num : (4:ℝ)<1024))
  filter_upwards [rp,big,timeTop.eventually_ge_atTop 1,InputDegreeScale.sizeTop.eventually_ge_atTop 16,
    LateAuxiliaryPoolBudget.both] with N rp bp H1 size tail
  have hp : 0<H N := zero_lt_one.trans_le H1
  have tip : 0<(raw N B ζ:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have up : 0<(upper N:ℝ) := by unfold upper AuxiliaryPrintedScales.alphabet; positivity
  have bound : (raw N B ζ:ℝ)≤upper N := by
    apply (log_le_log_iff tip up).mp
    have l := (div_lt_iff₀ hp).mp rp
    have h := (lt_div_iff₀ hp).mp bp
    change log (raw N B ζ:ℝ)<3*H N at l
    change 4*H N<log (upper N:ℝ) at h
    linarith only [l,h,H1]
  calc
    _ = (raw N B ζ:ℝ)*((40*(N.size:ℝ))/(2:ℝ)^(128*N.size)) := by rw [mul_div_assoc]
    _ ≤ (raw N B ζ:ℝ)*(1/(2:ℝ)^N.size) := mul_le_mul_of_nonneg_left (tiny N.size size) tip.le
    _ = (raw N B ζ:ℝ)/(2:ℝ)^N.size := by ring
    _ ≤ (upper N:ℝ)/(2:ℝ)^N.size := div_le_div_of_nonneg_right bound (by positivity)
    _ ≤ exp (-H N) := by simpa only [one_div,one_mul,inv_pow,div_eq_mul_inv] using tail.1

/-- Uniform across all fixed raw class arrays of the actual ten-screen
size, the probability of any unsafe represented-slot numerical report
is at most exp(-H) on the book of independent physical gate tapes. -/
theorem numerical_failure (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {c : ℝ} (cp : 0<c) (models : TargetTriples c) {B ζ : ℚ} (bp : (0:ℝ)<B) (zp : (0:ℝ)<ζ)
    (small : (rawRate B ζ:ℝ)<3) :
    ∀ᶠ N : ℕ in atTop,∀ (mask : Mask N) (data : Fin (raw N B ζ)→Reduced N),
      let g := (univ : Finset (Book N B (raw N B ζ))).filter (fun tape=>∃ i,unsafeOn mask data tape i)
      (g.card:ℝ)/(Fintype.card (Book N B (raw N B ζ)):ℝ)≤exp (-H N) := by
  filter_upwards [book_price rh grh cp models bp,affordable bp zp small] with N priced amount
  intro mask data g
  have p : (2:ℝ)^(128*N.size)*g.card≤
      (raw N B ζ:ℝ)*(40*(N.size:ℝ))*Fintype.card (Book N B (raw N B ζ)) := by
    exact_mod_cast priced mask data
  set T := Fintype.card (Book N B (raw N B ζ))
  by_cases h : T=0
  · rw [h,Nat.cast_zero,div_zero]
    exact (exp_pos _).le
  · have tp : (0:ℝ)<T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    apply le_trans _ amount
    rw [div_le_div_iff₀ tp (by positivity)]
    linarith only [p,show (g.card:ℝ)*2^(128*N.size)=2^(128*N.size)*g.card by ac_rfl]

end Wave3GPrivateTenPaidProbability

#print axioms Wave3GPrivateTenPaidProbability.numerical_failure
