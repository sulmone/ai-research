module

public import RetimedMainFloorOrdinaryCm
public import BitTapePublicLaw
import all RetimedMainFloorOrdinaryCm
import all BitTapePublicLaw
import all LateInternalGatePrices

@[expose] public section

/-! Pay the exact final Main leaf with the chosen floor quota. -/
noncomputable section
namespace RetimedMainFloorRateCm

open Filter Real IntegerInputScales
open BitTape
open BitXCode (T)
open BitYBackend (Rate)
open FifthOwnRationalPopulation (timeTop scaleTop rootScale workScale)
open FifthHighBoxes (E)
open LateInternalGatePrices (genus)
open RetimedMainFloorOverrideCm (delta numericBits rational rational_eq)
open RetimedMainFloorOrdinaryCm (quota rawFare reportFare price fixed)
open BitReachedDescentCharge (perLaunchBudget)
open scoped Topology
open private genusLog from LateInternalGatePrices

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000

abbrev Rate0 (f : ℕ → ℕ) := Rate (X:=fun _=>Unit) 0 (fun N _ => f N)

private theorem log_pow_two (e : ℕ) : log ((2^e : ℕ):ℝ) = E e := by
  simp [E, Real.log_pow]

theorem genus_rate {e : ℕ → ℕ} {l : ℝ}
    (scale : Tendsto (fun N => E (e N)/H N) atTop (𝓝 l)) :
    Rate0 (fun N => genus (2^e N)) := by
  refine ⟨le_rfl, ?_⟩
  intro η hp
  obtain ⟨v, vp, negligible⟩ := LateInternalCutoffCost.negligible (show 0<η/4 by positivity)
  let K := max l 0 + 1
  have kp : 0<K := by dsimp [K]; positivity
  have below : l<K := by
    have z := le_max_left l 0
    dsimp only [K]
    linarith
  have power := BitYSparse.outer_width (show 0<K+1 by positivity)
  filter_upwards [scale.eventually (gt_mem_nhds below), negligible, power,
    timeTop.eventually_gt_atTop 0, timeTop.eventually_ge_atTop (log 2),
    timeTop.eventually_ge_atTop (4*log 2/η), scaleTop.eventually_ge_atTop (K/v)]
    with N band small width Hpos two rounding radius
  intro _
  have upper : E (e N) ≤ K*H N := ((div_lt_iff₀ Hpos).mp band).le
  have height : E (e N+1) ≤ (K+1)*H N := by
    unfold E at upper ⊢
    push_cast
    nlinarith only [upper, two]
  have fits : e N+1 ≤ N.size := by
    apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
    have expBound : ((2^(e N+1):ℕ):ℝ) ≤ (2:ℝ)^N.size :=
      (show ((2^(e N+1):ℕ):ℝ) ≤ exp ((K+1)*H N) from by
        rw [←Real.exp_log (show 0<((2^(e N+1):ℕ):ℝ) by positivity), log_pow_two]
        exact Real.exp_le_exp.mpr height).trans width
    exact_mod_cast expBound
  have relation : K*H N ≤ v*workScale N := by
    have rad := (div_le_iff₀ vp).mp radius
    change K*H N ≤ v*(rootScale N*H N)
    nlinarith only [mul_le_mul_of_nonneg_right rad Hpos.le]
  have gate := genusLog (2^e N)
  have rounding : log 2 ≤ η*H N/4 := by
    have rr := (div_le_iff₀ hp).mp rounding
    nlinarith only [rr]
  have logBound := small (e N) fits (upper.trans relation)
  have debit : log (genus (2^e N):ℝ) ≤ η*H N := by
    linarith only [gate, mul_le_mul_of_nonneg_left logBound (by norm_num : (0:ℝ)≤2001/1000),
      rounding, mul_nonneg hp.le Hpos.le]
  rw [zero_add, ←Real.exp_log (show 0<(genus (2^e N):ℝ) by unfold genus; positivity)]
  exact Real.exp_le_exp.mpr debit

theorem rational_rate : Rate0 (fun N => genus (rational N)) := by
  apply genus_rate (l:=1000)
  have limit := AuxiliaryPrintedScales.alphabetScale delta 1000 (by norm_num [delta, TenScreenSchedule.delta_10])
    (by norm_num)
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N pos
  rw [←rational_eq pos, rational, log_pow_two]

theorem algebraic_rate {B : ℚ} (pos : (0:ℝ)<B) :
    Rate0 (fun N => genus (LatePrivateCutoffs.units B N)) := by
  let e := fun N : ℕ => Wave3GPrivateTenMainInputs.base N B
  have eq (N : ℕ) : 2 ^ e N = LatePrivateCutoffs.units B N := by
    rw [show e N=(LatePrivateCutoffs.units B N).size-1 from rfl, LatePrivateCutoffs.units,
      Nat.size_pow, Nat.add_sub_cancel]
  have limit := (LatePrivateCutoffs.units_limit pos).congr (fun N => by rw [←eq N, log_pow_two])
  exact (genus_rate limit).mono (Eventually.of_forall fun N _ => by
    change genus (LatePrivateCutoffs.units B N) ≤ genus (2^e N)
    rw [eq N])

theorem quota_rate {B : ℚ} (lo : (47/50:ℝ) < B) (hi : (B:ℝ) ≤ 24/25) :
    Rate (X:=fun _=>Unit) (24/25) (fun N _ => quota B N) := by
  have pos : (0:ℝ)<((B-1/100000:ℚ):ℝ) := by push_cast; norm_num; linarith only [lo]
  refine ⟨by norm_num, ?_⟩
  intro η hp
  have lim := LatePrivateCutoffs.units_limit pos
  have small := lim.eventually (gt_mem_nhds (show ((B-1/100000:ℚ):ℝ)<24/25+η by
    push_cast; norm_num; linarith only [hi, hp]))
  filter_upwards [small, timeTop.eventually_gt_atTop 0] with N below time
  intro _
  rw [←Real.exp_log (show 0<(quota B N:ℝ) by unfold quota LatePrivateCutoffs.units; positivity)]
  exact Real.exp_le_exp.mpr ((div_lt_iff₀ time).mp below).le

open BitTape.Trial.Auxiliary (work space exponent ask close route)

private theorem trialWork_rate (entry : T) {U : ℕ → ℕ} (span : Rate0 U) :
    Rate0 (fun N => work (exponent entry ScreenReport.exponent) N (U N)) := by
  have desk : Rate0 (fun N => space (exponent entry ScreenReport.exponent) N (U N)) :=
    ((((Rate.bits.add span).add (Rate.c 2)).pow _).add span).add (Rate.c 200)
  have routeCost := BitTape.Public.fee_rate route (((Rate.c 2).left span).add (Rate.c 20))
  exact (((routeCost.add (BitTape.Public.susp_rate ask (close false) desk)).add
    (BitTape.Public.susp_rate ask (close true) desk)).add (Rate.c 5))

theorem within_launch (entry : T) {U W : ℕ → ℕ} (span : Rate0 U) (stack : Rate0 W)
    {B : ℚ} (lo : (47/50:ℝ)<B) (hi : (B:ℝ)≤24/25) :
    ∀ᶠ N : ℕ in atTop,
      price entry N (U N) (W N) (rational N) (LatePrivateCutoffs.units B N) B +
        fixed entry (W N) ≤ perLaunchBudget N := by
  let b : ℝ := 24/25
  have bp : (0:ℝ)<B := (by norm_num : (0:ℝ)<47/50).trans lo
  have nonneg : 0 ≤ b := by norm_num [b]
  have q : Rate (X:=fun _=>Unit) b (fun N _ => quota B N) := quota_rate lo hi
  have fix : Rate0 (fun N => fixed entry (W N)) := ((stack.add (Rate.c 1)).add (Rate.c 2)).pow _
  have unit : Rate0 (fun N => RetimedMainFloorOrdinaryCm.unit entry N (U N)) :=
    ((Rate.bits.add span).add (Rate.c 2)).pow _
  have raw : Rate0 (fun N => rawFare entry N (U N) (rational N)) :=
    (trialWork_rate entry span).add (unit.left rational_rate)
  have alg : Rate0 (fun N => reportFare entry N (U N) (LatePrivateCutoffs.units B N)) :=
    unit.left (algebraic_rate bp)
  have overhead := (Rate.c 3 : Rate0 (fun _ => 3)).left fix
  have budget := ((fix.widen nonneg).add (((q.add ((Rate.c 1).widen nonneg)).right fix).add
    ((q.right raw).add ((q.right alg).add (q.right overhead))))).add (fix.widen nonneg)
  have proper : Rate (X:=fun _=>Unit) b (fun N _ => price entry N (U N) (W N) (rational N)
      (LatePrivateCutoffs.units B N) B + fixed entry (W N)) := by
    apply budget.mono
    apply Eventually.of_forall
    intro N _
    unfold price BitTape.Private.Source.bill
    simp only [Nat.zero_add,Nat.one_mul]
    rw [show fixed entry (W N)+2*fixed entry (W N)=3*fixed entry (W N) by omega]
    omega
  have same : b+1/2000=1921/2000 := by norm_num [b]
  filter_upwards [proper.bound (1/2000) (by norm_num)] with N cost
  rw [same] at cost
  exact (Nat.cast_le (α:=ℝ)).mp ((cost ()).trans (Nat.le_ceil _))

end RetimedMainFloorRateCm

#print axioms RetimedMainFloorRateCm.within_launch
