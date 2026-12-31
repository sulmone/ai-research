/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainPoolLawCm
public import NativeLateMainUnmarkedGuard
import all NativeLateMainUnmarkedGuard

@[expose] public section

/-! The empty-root guard estimate charges both rejection and proper
gcd outcomes of the actual retimed coefficient slot. -/
noncomputable section
namespace CofinalMainSlotAvailabilityCm

open BitYSetup.Field (baseForm)
open Filter Real IntegerInputScales
open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (timeTop)
open PhysicalFiniteSampler PhysicalAuxiliaryCountLaw
open PhysicalAcceptedMoments (rootLaw accept debit rejection)
open OriginalFiniteCoefficientLaw (vectors)
open PhysicalRootGuardPrice (Y prime_floor)
open CofinalMainPoolLawCm (accepts accepts_eq)
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 8400000

theorem fibre :
    ∀ᶠ N : ℕ in atTop,∀ [NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
      ∀ (B : ℚ) (n Q r : ℕ),n+2≤N.size → ∀ {b : Polynomial (ZMod 2)}
      (family : BaseFamily N n (Wave3GPrivateTenMainInputs.fieldHeight N) b),
      Q∈fieldPrimes (Wave3GPrivateTenMainInputs.fieldHeight N) →
      r∈offsets (Wave3GPrivateTenMainInputs.fieldHeight N) → IsUnit (Q:ZMod N) →
      family.form Q r=baseForm N n Q r →
      (1/2:ℝ)≤accepts N n (RetimedMainExactSetupCm.sigma N B) Q r := by
  filter_upwards [PhysicalRootGuardPrice.main 1 zero_lt_one,
    FifthOwnSeparated.coefficientPrices,InputDegreeScale.sizeTop.eventually_ge_atTop 4096,
    timeTop.eventually_ge_atTop (log 8)] with N fee prices huge time
  intro nz odd rough B n Q r dim b family hQ hr qUnit base
  let σ := RetimedMainExactSetupCm.sigma N B
  let jp : 0<N.size := (by decide : 0<4096).trans_le huge
  have large : 64≤N.size := (by decide : 64≤4096).trans huge
  have sp : 0<σ := Wave3GPrivateTenMainInputs.sigma_pos B large
  let g := emptySystem (n+2)
  have mod1 : g.modulus=1 := by simp [g,CompatibleFiniteRoots.System.modulus]
  have idx1 : g.index=1 := by simp [g,CompatibleFiniteRoots.System.index]
  have iroom : 1≤PhysicalRootIndexRoom.cap N := by
    exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have sj : N.size^2≤σ := by
    change N.size^2≤(Wave3GPrivateTenMainInputs.width N B (Wave3GPrivateTenMainInputs.top N))^2*N.size^10
    exact (Nat.pow_le_pow_right jp (by decide : 2≤10)).trans
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.pow_pos (by decide))))
  have big : (4096:ℝ)≤N.size := Nat.cast_le.mpr huge
  have jσ : (N.size:ℝ)^2≤σ := by exact_mod_cast sj
  have j0 : (0:ℝ)<N.size := Nat.cast_pos.mpr jp
  have σ0 : (0:ℝ)<σ := Nat.cast_pos.mpr sp
  have jr : (N.size:ℝ)≤σ := (le_self_pow₀ (by linarith only [big] : 1≤(N.size:ℝ))
    (n:=2) (by decide)).trans jσ
  have flat : 2≤(σ:ℝ)/g.modulus := by rw [mod1,Nat.cast_one,div_one]; linarith only [big,jr]
  have width : log (1024*(((n+2:ℕ):ℝ)+1))≤Real.pi*((σ:ℝ)/g.modulus)^2 := by
    rw [mod1,Nat.cast_one,div_one]
    have l := log_le_sub_one_of_pos (show 0<1024*(((n+2:ℕ):ℝ)+1) by positivity)
    have dr : ((n+2:ℕ):ℝ)≤N.size := Nat.cast_le.mpr dim
    have square := pow_le_pow_left₀ j0.le jr 2
    have pi := le_mul_of_one_le_left (sq_nonneg (σ:ℝ)) (by linarith only [pi_gt_three] : (1:ℝ)≤Real.pi)
    have space := mul_le_mul_of_nonneg_right big j0.le
    nlinarith only [l,dr,square,pi,space,big]
  have imax : (g.index:ℝ)≤exp ((N.size:ℝ)^2) := by
    rw [idx1,Nat.cast_one]
    exact one_le_exp (sq_nonneg _)
  let P := vectors σ N.size sp jp (n+2)
  let S := PhysicalFiniteSampler.accepts id g.event
  let A := accept (N:=N) Q r (family.form Q r)
  have guard := rejection family hQ hr qUnit odd g (mod1 ▸ Nat.coprime_one_left N)
    N.size σ large sp dim flat width imax (Y N) (by unfold Y; positivity) (prime_floor rough)
  have transfer := NativeEmptyCrtGuard.removeCondition P S A
  change 1-P.prob A≤1-P.prob S+(1-(rootLaw g σ N.size sp jp).prob A) at transfer
  have eq : P.prob S=FifthOwnFieldCount.finiteMean σ N.size (n+2) (fun _=>1) := by
    dsimp only [S,P,g]
    rw [emptyEvent,PhysicalMarkedGuardMeasure.mass]
    simp only [OriginalSignedRootTape.finiteMass,Set.indicator_univ,FifthOwnFieldCount.finiteMean]
  have exhausted := FifthOwnFieldCount.exhaustionBound σ N.size (n+2) prices.1 sp dim
  have clock : exp (-H N)≤1/8 := by
    rw [show (1/8:ℝ)=exp (-log 8) by rw [exp_neg,exp_log (by norm_num)]; norm_num]
    exact exp_le_exp.mpr (neg_le_neg time)
  have stock := fee 1 (by decide) iroom
  have stockSmall : 12*(N.size:ℝ)*(1/Y N)+exp (-((N.size:ℝ)^9))≤1/8 := by
    have nonnegative : 0≤12*(N.size:ℝ)*(1/(ShortScorePhysicalWidth.sigma N:ℝ)) := by positivity
    have stockBound := stock.trans (by simpa only [one_mul] using clock)
    unfold debit at stockBound
    simp only [Nat.cast_one] at stockBound
    nlinarith only [stockBound,nonnegative]
  have coefficientSmall : 12*(N.size:ℝ)/(σ:ℝ)≤1/8 := by
    apply (div_le_iff₀ σ0).mpr
    have room := mul_le_mul_of_nonneg_right big j0.le
    nlinarith only [room,jσ,j0.le]
  have exhaustionSmall : 2*exp (-((N.size:ℝ)^10))≤1/8 := by
    rw [exp_neg]
    have low := add_one_le_exp ((N.size:ℝ)^10)
    have power := le_self_pow₀ (by linarith only [big] : 1≤(N.size:ℝ)) (n:=10) (by decide)
    have expBound : 16≤exp ((N.size:ℝ)^10) := by linarith only [low,power,big]
    have invBound : (exp ((N.size:ℝ)^10))⁻¹≤(16:ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) expBound
    linarith only [invBound,show (16:ℝ)⁻¹=1/16 by norm_num]
  have guardSmall : debit N σ N.size g.modulus (Y N)≤1/4 := by
    unfold debit
    rw [mod1,Nat.cast_one,mul_add]
    simp only [mul_one_div] at stockSmall ⊢
    linarith only [stockSmall,coefficientSmall]
  rw [eq] at transfer
  have lost := transfer.trans (add_le_add (exhausted.trans exhaustionSmall) (guard.trans guardSmall))
  have sufficient : (1/2:ℝ)≤P.prob A := by linarith only [lost]
  rw [accepts_eq N n σ Q r sp jp]
  simpa only [P,A,base] using sufficient

end CofinalMainSlotAvailabilityCm

#print axioms CofinalMainSlotAvailabilityCm.fibre
