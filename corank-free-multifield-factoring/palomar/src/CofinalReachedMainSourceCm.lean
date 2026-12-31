/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainUnmarkedActualRowUnitCm
public import TenScreenNumericCm

@[expose] public section

/-! Factors retained by the ten numeric screens lie below the reached Main
prime. The actual chronological guard supplies the endpoint unit. -/
noncomputable section
namespace CofinalReachedMainSourceCm

open Filter Real
open BitTape.Private.Entry (Setting)
open ConfigurablePrivateScreensCm (Window Charged scan charge advance)
open MainPrivateScreenReports (State initial)
open FifthOwnRationalPopulation (mainRanges workScale workTop)
open FifthWindowCase (topBits)
open scoped Topology

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 3500000

private theorem extracted {Q a : ℕ} (s : State a) (target : ℕ)
    (report : SmallPart.Tree s.remaining)
    (old : ∀ e ∈ s.factors, e.1 < Q) (below : target < Q) :
    ∀ e ∈ (advance s target report).factors, e.1 < Q := by
  intro e he
  change e ∈ s.factors ++ (SmallPart.extract target report).1 at he
  rcases List.mem_append.mp he with saved | fresh
  · exact old e saved
  · exact ((SmallPart.extractSound target report).1 e fresh).2.1.trans_lt below

private theorem charged_factors {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {N a Q : ℕ} {windows : List Window} {start : State a} {coins tail : List Bool}
    {result : Option (State a)} {work : ℕ}
    (paid : Charged rh grh N windows start coins result tail work) :
    (∀ j ∈ windows, j.target < Q) →
    (∀ e ∈ start.factors, e.1 < Q) →
    ∀ out : State a, result = some out → ∀ e ∈ out.factors, e.1 < Q := by
  induction paid with
  | finish s coins =>
    intro _ old out exactResult
    by_cases done : s.remaining = 1
    · rw [ite_eq_left done] at exactResult
      cases exactResult
      exact old
    · rw [ite_eq_right done] at exactResult
      cases exactResult
  | rejected _ _ => intro _ _ _ impossible; cases impossible
  | @next s j rest coins middle tail out work report read pass later ih =>
    intro bounds old
    exact ih (fun w hw => bounds w (List.mem_cons_of_mem _ hw))
      (extracted s j.target report old (bounds j (by simp)))

theorem screen_factors {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {N a Q : ℕ} {windows : List Window} {out : State a}
    {coins tail : List Bool} (positive : 0 < a)
    (read : scan rh grh N windows (initial a positive) coins = some (some out, tail))
    (bounds : ∀ j ∈ windows, j.target < Q) :
    ∀ e ∈ out.factors, e.1 < Q := by
  obtain ⟨_, paid⟩ := charge read
  apply charged_factors paid bounds _ out rfl
  intro e he
  simp [initial] at he

private theorem numeric_target {N : ℕ} (positive : 0 < N) (j : Fin 10) :
    (TenScreenNumericCm.window N j).target ≤ 2^topBits N := by
  change 2^TenScreenNumericCm.bitCut N j ≤ 2^topBits N
  apply Nat.pow_le_pow_right (by decide)
  unfold TenScreenNumericCm.bitCut
  rw [TenScreenNumericCm.topBits_eq positive]
  have ji : j.val + 1 ≤ 10 := by have := j.isLt; omega
  have j2 : (j.val + 1)^2 ≤ 100 := Nat.pow_le_pow_left ji 2
  have coeff : (j.val + 1)^2*8975 ≤ 1150000 := by omega
  calc
    _ ≤ (1150000*topBits N)/1150000 :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ coeff)
    _ = topBits N := by rw [Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]

theorem field_above_top :
    ∀ᶠ N : ℕ in atTop,∀ Q ∈ FifthIncoming.fieldPrimes
      (Wave3GPrivateTenMainInputs.fieldHeight N), 2^topBits N < Q := by
  let M := Wave3GPrivateTenMainInputs.fieldHeight
  filter_upwards [mainRanges,workTop.eventually_ge_atTop (5*log 2),
    workTop.eventually_gt_atTop 0,
    Wave3GPrivateTenMainInputs.field_height_scale.eventually
      (Ioi_mem_nhds (by norm_num : (1:ℝ) < 500/409))]
    with N ranges giant wp height Q hQ
  have hM : 0 < M N := (FifthIncoming.fieldPrimeData hQ).1.pos.trans_le
    (FifthIncoming.fieldPrimeData hQ).2.2
  have upper : log ((2*2^topBits N : ℕ):ℝ) ≤ log (M N:ℝ) := by
    have lower : workScale N < log (M N:ℝ) := by
      simpa only [one_mul] using (lt_div_iff₀ wp).mp height
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by norm_num) (by positivity),log_pow]
    linarith only [lower,giant,ranges.2.1]
  have twice : 2*2^topBits N ≤ M N := by
    exact_mod_cast (log_le_log_iff (by positivity) (Nat.cast_pos.mpr hM)).mp upper
  have interval := (FifthIncoming.fieldPrimeData hQ).2.1
  change 3*M N/4 < Q at interval
  omega

theorem sound_actual :
    ∀ᶠ N : ℕ in atTop,∀ {k : ℕ} (B : ℚ) (a : Setting k N)
      (_geometry : MainHybridParityCm.Geometry a)
      (_rough : MainPrivateGenusLimit.Rough N)
      (_den : IsUnit (a.s.Q : ZMod N))
      (row : PrivateChronological.Row N)
      (_endpoint : PrivateChronological.guard N row.endpoint.a = none)
      (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
      (positive : 0 < row.endpoint.a) (out : State row.endpoint.a)
      (coins tail : List Bool)
      (read : scan rh grh N (List.ofFn (TenScreenNumericCm.window N))
        (initial row.endpoint.a positive) coins = some (some out, tail)),
      MainStreamedDebitCm.SoundSource a.s.Q a.s.r
        (MainHybridReaderCm.source (MainRetimedMarkedReserveCm.plan N B) a)
        (CappedPrivateDescendantSlotCm.Row.fromScreen rh grh row read).factors := by
  filter_upwards [MainUnmarkedActualRowUnitCm.cutoffs,field_above_top,
    eventually_gt_atTop (0:ℕ)] with N roughCutoffs above np k B a geometry rough den
      row endpoint rh grh positive out coins tail read
  obtain ⟨rational,retimed⟩ := roughCutoffs rough
  apply MainUnmarkedActualRowUnitCm.soundSource B a _ geometry rational retimed den
    (PrivateChronological.guard_succeeds.mp endpoint)
  change ∀ e ∈ out.factors, e.1 < a.s.Q
  apply screen_factors positive read
  intro w hw
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
  exact (numeric_target np j).trans_lt (above a.s.Q geometry.Q)

end CofinalReachedMainSourceCm

#print axioms CofinalReachedMainSourceCm.screen_factors
#print axioms CofinalReachedMainSourceCm.field_above_top
#print axioms CofinalReachedMainSourceCm.sound_actual
