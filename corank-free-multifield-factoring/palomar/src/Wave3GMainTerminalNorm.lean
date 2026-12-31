/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GTerminalNorm
public import Wave3GMainTerminalTape
import all LateAuxiliaryPoolSupport

@[expose] public section

noncomputable section
namespace Wave3GMainTerminalNorm

open Filter Real Finset ActualFieldDegree FiniteGaussianCost
open FifthOwnRationalPopulation (workScale workTop)
open AuxiliaryPrintedScales FifthIncoming FifthIncomingPublic DyadicCoefficientDraw
open FifthChildRationalPopulation (rawBox)
open Wave3GTerminalNorm (heightPow heightLe)
open Wave3GMainTerminalTape (tape)
open Wave3GPrivateTenMainInputs (sigma)
open TenScreenSchedule OriginalFieldLaw
open scoped Classical Topology
open private vectorSupport from LateAuxiliaryPoolSupport
set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

theorem main_radius_le {B : ℚ} (bp : (0:ℝ)<B) :
    ∀ᶠ N in atTop, radius (sigma N B) N.size≤height delta_10 N := by
  have sum := (Wave3GMainNoiseLimit.noise_scale bp).add (logBitCost.const_mul 10)
  rw [mul_zero,add_zero] at sum
  have lim : Tendsto (fun N => log (radius (sigma N B) N.size:ℝ)/workScale N)
      atTop (𝓝 Wave3GMainTerminalRoom.mainNoiseRate) := by
    apply sum.congr'
    filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N large
    have jpos : (N.size:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
    have σpos : (sigma N B:ℝ)≠0 := Nat.cast_ne_zero.mpr (Wave3GPrivateTenMainInputs.sigma_pos B large).ne'
    simp only [radius,Nat.cast_mul,Nat.cast_pow,log_mul σpos (pow_ne_zero _ jpos),log_pow]
    ring
  have dp : 0<delta_10 := by norm_num [delta_10]
  have rates : Wave3GMainTerminalRoom.mainNoiseRate < 1/delta_10 := by
    norm_num [Wave3GMainTerminalRoom.mainNoiseRate,delta_10]
  filter_upwards [lim.eventually_lt (heightScale delta_10 dp) rates,
    workTop.eventually_gt_atTop 0,(AuxiliaryFieldGeometry.heightTop delta_10 dp).eventually_gt_atTop 0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N less W0 Mpos large
  have radP : (0:ℝ)<radius (sigma N B) N.size := Nat.cast_pos.mpr
    (Nat.mul_pos (Wave3GPrivateTenMainInputs.sigma_pos B large) (Nat.pow_pos (by omega)))
  exact Nat.cast_le.mp ((log_lt_log_iff radP (Nat.cast_pos.mpr Mpos)).mp
    ((div_lt_div_iff_of_pos_right W0).mp less)).le

theorem coefficients {δ : ℝ} (dp : 0<δ) (du : δ<2)
    (σ : ℕ→ℕ) (rad : ∀ᶠ N in atTop, radius (σ N) N.size ≤ height δ N) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ},n+2=degree δ N → ∀
    {b : Polynomial (ZMod 2)} (base : BaseFamily N n (height δ N) b),
    ∀ Q∈fieldPrimes (height δ N),∀ r∈offsets (height δ N),∀xs : List (Option ℤ),
    (∀ j, (drawCoordinate xs j).natAbs≤radius (σ N) N.size) → ∀i,(sampledForm Q r (base.form Q r) xs i).natAbs≤N := by
  filter_upwards [rad,PhysicalAuxiliaryBaseCenter.sampled δ dp du,
    PhysicalAuxiliaryBaseCenter.scales δ dp du,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 7] with N rho head large m7
  intro n deg b base Q hQ r hr xs supported i
  let M:=height δ N
  let k:=degree δ N
  let R:=radius (σ N) N.size
  obtain ⟨pr,_,upper⟩ := fieldPrimeData hQ
  have rq := (offsetLt hQ hr).le
  obtain ⟨anchor,center,eb,_,_⟩ := base.valid Q hQ r hr
  have ic := FifthBaseCenter.parityHeight (base.c Q r) (base.e Q r) (n+2) N r Q M pr.pos rq upper
    (deg ▸ (head Q hQ)) anchor center eb i.val (Nat.le_of_lt_succ i.isLt)
  have ib : ((base.form Q r) i).natAbs≤(k+3)*M := by
    change |(((base.form Q r) i : ℤ):ℝ)|≤_ at ic
    dsimp only [k]
    rw [←deg]
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at ic
    exact_mod_cast ic
  let x := if i.val=0 then 0 else drawCoordinate xs (i.val-1)
  have ux : x.natAbs≤R := by dsimp only [x];split <;> first | exact Nat.zero_le _ | exact supported _
  have uy := supported i.val
  have addend : ((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val).natAbs≤2*(M*R) := by
    calc
      _ ≤ ((Q:ℤ)*x).natAbs+((r:ℤ)*drawCoordinate xs i.val).natAbs := Int.natAbs_sub_le _ _
      _ ≤ M*R + M*R := by
        simp only [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul upper ux) (Nat.mul_le_mul (rq.trans upper) uy)
      _ = _ := by ring
  have first := Int.natAbs_add_le ((base.form Q r) i) (2*((Q:ℤ)*x-(r:ℤ)*drawCoordinate xs i.val))
  rw [Int.natAbs_mul] at first
  have bound : (sampledForm Q r (base.form Q r) xs i).natAbs≤(k+3)*M+4*(M*R) := by
    apply first.trans
    exact Nat.add_le_add ib (by change 2*_≤4*(M*R);omega)
  have dk : k+1≤M := (Nat.lt_two_pow_self (n := k)).trans_le large.1
  have c : k+3≤3*M := by omega
  change R≤M at rho
  change 7≤M at m7
  have cub : (k+3)*M+4*(M*R)≤M^3 := by
    have a := Nat.add_le_add (Nat.mul_le_mul_right M c)
      (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left M rho))
    have b := Nat.mul_le_mul_right (M^2) m7
    nlinarith only [a,b]
  have d3 : 3≤k := (rounding _).2.1
  exact bound.trans (cub.trans ((Nat.pow_le_pow_right (by omega) d3).trans (heightPow δ N)))

/-- The actual terminal screen arguments fit the N³ dispatcher at
every decoded point and every supported dyadic coefficient sample. -/
theorem arguments {W : ℝ} (wp : 0<W) (B : ℚ)
    (rad : ∀ᶠ N in atTop, radius (sigma N B) N.size ≤ height delta_10 N) :
    ∀ᶠ N : ℕ in atTop, ∀ n q : ℕ, n+2=degree delta_10 N →
    let δ := delta_10
    let M := height δ N
    let V := alphabet δ W N
    ∀ {b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
    ∀ Q∈fieldPrimes M, ∀ r∈offsets M, ∀ (s : ZMod q) (large : 64≤N.size),
    let f := base.form Q r
    let p := tape B N large (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    ∀ xs∈p.support, ∀ v∈rawBox q M V Q r s,
      AuxiliaryExecutedArguments.rational 1 Q r v≤N^3 ∧
      AuxiliaryExecutedArguments.algebraic q (sampledForm Q r f xs) v≤N^3 := by
  let δ := delta_10
  have dp : 0<δ := by norm_num [δ,delta_10]
  have du : δ<2 := by norm_num [δ,delta_10]
  filter_upwards [coefficients dp du (fun N=>sigma N B) rad,PhysicalAuxiliaryBaseCenter.scales δ dp du,
    AuxiliaryFieldGeometry.alphabetPower δ δ W (1/2) dp dp wp (by norm_num),
    eventually_gt_atTop (0:ℕ)] with N cof degH width np
  intro n q degreeEq δ' M V b base Q hQ r hr s large f p xs hx v hv
  have pos : 0<sigma N B := Wave3GPrivateTenMainInputs.sigma_pos B large
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  let C := OriginalFiniteCoefficientLaw.vectors (sigma N B) N.size pos jp (n+2)
  have on : xs∈C.support := by
    let acc := Wave3GPhysicalFibreTape.reaches (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)
    change xs∈(conditioned C acc).support at hx
    by_cases good : 0<C.prob acc
    · rw [conditioned,dite_eq_left good] at hx
      exact (mem_filter.mp hx).1
    · rw [conditioned,dite_eq_right good] at hx
      exact hx
  have rw := (vectorSupport pos jp (n+2) on).2
  have hc := cof degreeEq base Q hQ r hr xs rw
  have vM : V≤M := by
    have vp : 1≤V := Nat.pow_pos (by decide)
    rw [←sqrt_eq_rpow] at width
    have abs := (le_sqrt (Nat.cast_nonneg V) (Nat.cast_nonneg M)).mp width
    have V2 : V^2≤M := by exact_mod_cast abs
    exact (show V≤V^2 from by rw [pow_two]; exact Nat.le_mul_of_pos_right V vp).trans V2
  have ⟨va,vb⟩ := mem_product.mp (mem_filter.mp hv).1
  have a : v.1≤M := (mem_range.mp va).le.trans vM
  have z : v.2≤M := ((mem_Ioc.mp vb).2.trans (by omega)).trans vM
  have Mle : M≤N := heightLe δ np
  have deg : n+2+1≤N := by
    rw [degreeEq]
    exact Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n:=degree δ N)).trans_le (degH.1.trans Mle))
  have norm := MainInternalChildLoop.normHeight (sampledForm Q r f xs) v deg
    (by rw [degreeEq]; exact heightPow δ N) a z hc
  have rM : r≤M := by have := (mem_Ioc.mp hr).2; omega
  have h : AuxiliaryExecutedArguments.height Q r v≤N^3 := by
    unfold AuxiliaryExecutedArguments.height
    refine (Nat.sub_le _ _).trans ((Nat.mul_le_mul (rM.trans Mle) (z.trans Mle)).trans ?_)
    rw [pow_succ,pow_two]
    exact Nat.le_mul_of_pos_right _ np
  constructor
  · simpa [AuxiliaryExecutedArguments.rational] using h
  · unfold AuxiliaryExecutedArguments.algebraic
    split
    · exact (Nat.div_le_self _ _).trans norm
    · exact Nat.zero_le _

end Wave3GMainTerminalNorm

#print axioms Wave3GMainTerminalNorm.arguments

#print axioms Wave3GMainTerminalNorm.main_radius_le
