module

public import BitTapeCertificate
public import BitTapeDFSChargeGeneral
public import CoppersmithUnaryPeeling
import all BitTapeCertificate
import all BitTapeDFSChargeGeneral

@[expose] public section

/-! Compose the production DFS controller at the Coppersmith coefficient
from a total splitter and a proved growth estimate for that splitter. -/

noncomputable section

namespace OneNorm

open BitTape Filter MeasureTheory
open scoped ENNReal

def initialCoppersmith {A Q : Type} (q : Q) (N : ℕ) : State (Bool ⊕ A) Cell Q :=
  ⟨q, fun i => match i with
    | .inl false => load (bits (BitXHeap.encode N.size N))
    | .inl true => load []
    | .inr _ => load [], 0⟩

def firstCoppersmith {A Q : Type} (M : Machine (Bool ⊕ A) Cell Q)
    (q : Q) (N : ℕ) (w : Stream) (t : ℕ) : Prop :=
  M.stop ((M.next w)^[t] (initialCoppersmith q N)).control = true ∧
    ∀ u < t, M.stop ((M.next w)^[u] (initialCoppersmith q N)).control = false

def answerCoppersmith {A Q : Type} (N : ℕ) (y : State (Bool ⊕ A) Cell Q) : Prop :=
  ∃ ps : List ℕ, ps.prod = N ∧ (∀ q ∈ ps, Nat.Prime q) ∧
    y.tapes (.inl false) = load (bits (BitXHeap.encode N.size N)) ∧
    y.tapes (.inl true) = load (bits (BitZOutput.write ps)) ∧
    (∀ a, y.tapes (.inr a) = load []) ∧
    BitZOutput.decode (BitZOutput.write ps) = some ps

def coppersmithScale (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ (1 / 3 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (2 / 3 : ℝ)

def coppersmithMean (T : ℕ → Stream → ℝ≥0∞) (N : ℕ) : ℝ :=
  ∫ w, (T N w).toReal ∂BitZFair.law

def coppersmithRatio (T : ℕ → Stream → ℝ≥0∞) (N : ℕ) : ℝ :=
  Real.log (max 1 (coppersmithMean T N)) / coppersmithScale N

def coppersmithComposites : Filter ℕ :=
  atTop ⊓ Filter.principal {N : ℕ | 1 < N ∧ ¬Nat.Prime N}

def CoppersmithRun {A Q : Type} (q : Q) (M : Machine (Bool ⊕ A) Cell Q)
    (T : ℕ → Stream → ℝ≥0∞) : Prop :=
  ∀ N : ℕ, 1 < N →
    Measurable (T N) ∧
    (∫⁻ w, T N w ∂BitZFair.law) < ∞ ∧
    Integrable (fun w => (T N w).toReal) BitZFair.law ∧
    1 ≤ coppersmithMean T N ∧
    (∀ w t, firstCoppersmith M q N w t → T N w = t ∧
      answerCoppersmith N ((M.next w)^[t] (initialCoppersmith q N))) ∧
    (∀ w, (¬ ∃ t, firstCoppersmith M q N w t) → T N w = ∞) ∧
    (∀ᵐ w ∂BitZFair.law, ∃ t, firstCoppersmith M q N w t ∧
      answerCoppersmith N ((M.next w)^[t] (initialCoppersmith q N)))

def CoppersmithRate (T : ℕ → Stream → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    coppersmithMean T N ≤ Real.exp ((Coppersmith.C_m + ε) * coppersmithScale N)

/-- The Challenge contract at the Coppersmith coefficient. -/
def CoppersmithStatement : Prop :=
  ∃ (A Q : Type) (q : Q) (M : Machine (Bool ⊕ A) Cell Q) (T : ℕ → Stream → ℝ≥0∞),
    Finite (Bool ⊕ A) ∧ Finite (Option Cell) ∧ Finite Q ∧
    CoppersmithRun q M T ∧
    limsup (coppersmithRatio T) atTop ≤ Coppersmith.C_m ∧
    CoppersmithRate T ∧
    coppersmithComposites.NeBot ∧
    limsup (coppersmithRatio T) coppersmithComposites ≤ Coppersmith.C_m

private theorem coppersmithScale_eventually_pos : ∀ᶠ N in atTop, 0 < coppersmithScale N := by
  filter_upwards [eventually_gt_atTop (⌈Real.exp 1⌉₊)] with N above
  have bigger : Real.exp 1 < (N : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast above)
  have logBigger : 1 < Real.log (N : ℝ) :=
    (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans bigger)).2 bigger
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (Real.log_pos logBigger) _)

private theorem coppersmithComposites_neBot : coppersmithComposites.NeBot := by
  rw [coppersmithComposites, inf_principal_neBot_iff]
  intro s hs
  obtain ⟨a, ha⟩ := eventually_atTop.mp hs
  exact ⟨2 * (a + 2), ha _ (by omega), by omega, Nat.not_prime_mul (by decide) (by omega)⟩

private theorem coppersmithLimsup (T : ℕ → Stream → ℝ≥0∞) (rate : CoppersmithRate T)
    (f : Filter ℕ) [NeBot f] (sub : f ≤ atTop) : limsup (coppersmithRatio T) f ≤ Coppersmith.C_m := by
  have positive := coppersmithScale_eventually_pos.filter_mono sub
  have lower : f.IsCoboundedUnder (· ≤ ·) (coppersmithRatio T) := by
    apply isCoboundedUnder_le_of_eventually_le f (x := (0 : ℝ))
    filter_upwards [positive] with N hN
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hN.le
  have eventuallyRatio (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ N in f, coppersmithRatio T N ≤ Coppersmith.C_m + ε := by
    filter_upwards [positive, (rate ε hε).filter_mono sub] with N hN hmean
    have hmax : max 1 (coppersmithMean T N) ≤
        Real.exp ((Coppersmith.C_m + ε) * coppersmithScale N) := by
      apply max_le _ hmean
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg (by linarith [Coppersmith.C_m_pos]) hN.le)
    have hlog := Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) hmax
    rw [Real.log_exp] at hlog
    exact (div_le_iff₀ hN).mpr hlog
  have upper : f.IsBoundedUnder (· ≤ ·) (coppersmithRatio T) :=
    ⟨Coppersmith.C_m + 1, eventuallyRatio 1 zero_lt_one⟩
  refine (limsup_le_iff' lower upper).2 (fun top ht => ?_)
  simpa using eventuallyRatio (top - Coppersmith.C_m) (sub_pos.mpr ht)

/-- Assemble the two limsup conclusions from the eventual estimate on
one fixed physical controller. -/
theorem coppersmith_of_controller {A Q : Type} (q : Q) (M : Machine (Bool ⊕ A) Cell Q)
    (T : ℕ → Stream → ℝ≥0∞) (tapes : Finite (Bool ⊕ A)) (control : Finite Q)
    (run : CoppersmithRun q M T) (rate : CoppersmithRate T) : CoppersmithStatement := by
  let : coppersmithComposites.NeBot := coppersmithComposites_neBot
  exact ⟨A, Q, q, M, T, tapes, inferInstance, control, run,
    coppersmithLimsup T rate atTop le_rfl, rate, coppersmithComposites_neBot,
    coppersmithLimsup T rate coppersmithComposites inf_le_left⟩

private theorem dfsInitial_eq (B : DFS.Node) (N : ℕ) :
    initialCoppersmith (A := (DFS.program B).Aux)
      (Q := Control (Bool ⊕ (DFS.program B).Aux) Cell (DFS.program B).PC)
      (.inl (DFS.program B).start) N = DFS.initial B N 0 := by
  unfold initialCoppersmith DFS.initial DFS.enterAt enter
  congr 1
  funext i
  rcases i with (_ | _) | _
  all_goals rfl

private def dfsTime (B : DFS.Node) (N : ℕ) : Stream → ℝ≥0∞ :=
  (DFS.controller B).elapsed (DFS.initial B N 0)

private theorem dfsMean_eq (B : DFS.Node) (total : DFS.Total B) {N : ℕ} (large : 1 < N) :
    coppersmithMean (dfsTime B) N = DFS.mean B 0 N := by
  have checked := (total.complete large 0).2.1
  have measured := (DFS.controller B).elapsed_measurable (DFS.initial B N 0)
  have finite : (∫⁻ w, dfsTime B N w ∂BitZFair.law) ≠ ∞ := by
    simpa only [dfsTime, Machine.expected] using checked
  unfold coppersmithMean dfsTime
  rw [integral_toReal measured.aemeasurable (ae_lt_top measured finite)]
  rfl

theorem coppersmith_of_splitter (B : DFS.Node) (total : DFS.Total B)
    (growth : DFS.Growth B Coppersmith.C_m) : CoppersmithStatement := by
  let q : Control (Bool ⊕ (DFS.program B).Aux) Cell (DFS.program B).PC :=
    .inl (DFS.program B).start
  have cert := DFS.certify Coppersmith.C_m_pos.le ⟨total, growth⟩
  refine coppersmith_of_controller q (DFS.controller B) (dfsTime B)
    cert.finite.1 cert.finite.2.2 ?_ ?_
  · intro N large
    have measured := (DFS.controller B).elapsed_measurable (DFS.initial B N 0)
    have finite : (∫⁻ w, dfsTime B N w ∂BitZFair.law) ≠ ∞ := by
      simpa only [dfsTime, Machine.expected] using (cert.time N 0 large).1
    refine ⟨measured, lt_top_iff_ne_top.mpr finite,
      integrable_toReal_of_lintegral_ne_top measured.aemeasurable finite, ?_, ?_, ?_, ?_⟩
    · rw [dfsMean_eq B total large]
      exact (cert.time N 0 large).2
    · intro w t first
      have first' := first
      unfold firstCoppersmith q at first'
      rw [dfsInitial_eq] at first'
      refine ⟨(DFS.controller B).elapsed_eq (DFS.initial B N 0) first'.1 first'.2, ?_⟩
      have halted : (DFS.controller B).Halts w (DFS.initial B N 0)
          (((DFS.controller B).next w)^[t] (DFS.initial B N 0)) t :=
        ⟨first'.1, t, le_rfl, rfl, first'.2⟩
      unfold q
      rw [dfsInitial_eq]
      exact cert.every N 0 large _ _ _ halted
    · intro w never
      apply top_le_iff.mp
      by_contra! finiteRun
      have halt := ((DFS.controller B).elapsed_finite (DFS.initial B N 0) w).mp finiteRun
      apply never
      refine ⟨Nat.find halt, ?_⟩
      unfold firstCoppersmith q
      rw [dfsInitial_eq]
      exact ⟨Nat.find_spec halt, fun u hu => Bool.eq_false_iff.mpr (Nat.find_min halt hu)⟩
    · filter_upwards [cert.returns N 0 large] with w hw
      obtain ⟨state, budget, halt, correct⟩ := hw
      obtain ⟨done, t, _, rfl, early⟩ := halt
      refine ⟨t, ?_, ?_⟩
      · unfold firstCoppersmith q
        rw [dfsInitial_eq]
        exact ⟨done, early⟩
      · unfold q
        rw [dfsInitial_eq]
        exact correct
  · intro ε positive
    filter_upwards [DFS.eventual total growth Coppersmith.C_m_pos.le 0 positive,
      BitZDenominator.scale, eventually_gt_atTop (1 : ℕ)] with N time scale large
    rw [dfsMean_eq B total large, coppersmithScale, ← scale]
    exact time

/-- Use an arbitrary fixed splitter budget. The small-polynomial overhead
is absorbed into the requested exponential slack. -/
theorem coppersmith_of_retry_bound (B : DFS.Node) (success : ℕ → ℝ)
    (positive : ∀ N, 1 < N → 0 < success N) (d : ℕ)
    (clock : ∀ N, 1 < N →
      DFS.RunsNode B N (ENNReal.ofReal (((N.size : ℝ) + 2) ^ d / success N)))
    (reciprocal : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      1 / success N ≤ Real.exp ((Coppersmith.C_m + ε) * IntegerInputScales.H N)) :
    CoppersmithStatement := by
  apply coppersmith_of_splitter B
  · exact fun N large => ⟨_, ENNReal.ofReal_ne_top, clock N large⟩
  · intro ε slack
    filter_upwards [reciprocal (ε / 2) (half_pos slack),
      LateInternalOverhead.polynomial (ε / 2) (2 ^ d) (half_pos slack) (by positivity) d,
      eventually_gt_atTop (1 : ℕ)] with N hprob poly large
    apply (clock N large).mono
    apply ENNReal.ofReal_le_ofReal
    have small : ((N.size : ℝ) + 2) ^ d ≤ Real.exp ((ε / 2) * IntegerInputScales.H N) := by
      refine le_trans ?_ poly
      rw [← mul_pow]
      gcongr
      linarith [show (0 : ℝ) ≤ N.size by positivity]
    calc
      _ = ((N.size : ℝ) + 2) ^ d * (1 / success N) := by ring
      _ ≤ Real.exp ((ε / 2) * IntegerInputScales.H N) *
          Real.exp ((Coppersmith.C_m + ε / 2) * IntegerInputScales.H N) :=
        mul_le_mul small hprob (by positivity [positive N large]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring


/-- Dovetailing may pay a fixed positive weight for each chosen schedule.
Absorbing its reciprocal uses no threshold search in the controller. -/
theorem coppersmith_of_scheduled_success (B : DFS.Node) (success : ℕ → ℝ)
    (positive : ∀ N, 1 < N → 0 < success N) (d : ℕ)
    (clock : ∀ N, 1 < N →
      DFS.RunsNode B N (ENNReal.ofReal (((N.size : ℝ) + 2) ^ d / success N)))
    (schedule : ∀ ε : ℝ, 0 < ε → ∃ weight : ℝ, 0 < weight ∧ ∀ᶠ N : ℕ in atTop,
      weight * Real.exp (-(Coppersmith.C_m + ε) * IntegerInputScales.H N) ≤ success N) :
    CoppersmithStatement := by
  apply coppersmith_of_retry_bound B success positive d clock
  intro ε slack
  obtain ⟨weight, nonzero, reach⟩ := schedule (ε / 2) (half_pos slack)
  filter_upwards [reach,
    LateInternalOverhead.polynomial (ε / 2) (1 / weight) (half_pos slack)
      (one_div_pos.mpr nonzero) 0] with N rate overhead
  rw [pow_zero, mul_one] at overhead
  calc
    _ ≤ 1 / (weight * Real.exp (-(Coppersmith.C_m + ε / 2) * IntegerInputScales.H N)) :=
      one_div_le_one_div_of_le (by positivity) rate
    _ = (1 / weight) * Real.exp ((Coppersmith.C_m + ε / 2) * IntegerInputScales.H N) := by
      rw [neg_mul, Real.exp_neg]
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ Real.exp ((ε / 2) * IntegerInputScales.H N) *
        Real.exp ((Coppersmith.C_m + ε / 2) * IntegerInputScales.H N) :=
      mul_le_mul_of_nonneg_right overhead (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


open Coppersmith CoppersmithUnaryPeeling TenScreenSchedule RelaxedAuxiliaryTree in
/-- The checked finite schedules supply the exponent. The same splitter
must realize their per-schedule acceptance estimates. -/
theorem coppersmith_of_peeling_schedules (B : DFS.Node) (success : ℕ → ℝ)
    (positive : ∀ N, 1 < N → 0 < success N) (d : ℕ)
    (clock : ∀ N, 1 < N →
      DFS.RunsNode B N (ENNReal.ofReal (((N.size : ℝ) + 2) ^ d / success N)))
    (accept : ∀ (base aux margin : ℝ) (steps : List PeelingStepR),
      b_copp < base → base < aux → 0 < margin → steps ≠ [] →
      A_10 < base →
      (∀ j : ℕ, 1 ≤ j → j ≤ 10 →
        base + max (max hi_alg_10 hi_raw_10) (max lo_max_10 (screen10_window j)) < 1897 / 1000) →
      auxTerminalLoss base aux ((3 / 2) * base) + margin ≤ base →
      (((3 / 2) * base) / 2) / auxDenom base aux ((3 / 2) * base) < 2 / 5 →
      PeelingChainValidAt base kappa_u eta_copp margin steps base aux →
      ∀ ξ : ℝ, 0 < ξ → ∃ weight : ℝ, 0 < weight ∧ ∀ᶠ N : ℕ in atTop,
        weight * Real.exp (-(2 * base + ξ) * IntegerInputScales.H N) ≤ success N) :
    CoppersmithStatement := by
  apply coppersmith_of_scheduled_success B success positive d clock
  intro ε slack
  obtain ⟨base, aux, margin, steps, lower, _, rate, strictAux, marginPos, nonempty,
    cap, screens, terminal, split, chain⟩ :=
    exists_corank_free_peeling_schedule_lt_C_m_add_eps (ε / 2) (half_pos slack)
  obtain ⟨weight, wpos, good⟩ :=
    accept base aux margin steps lower strictAux marginPos nonempty cap screens terminal split chain
      (ε / 2) (half_pos slack)
  refine ⟨weight, wpos, ?_⟩
  filter_upwards [good, FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N hit scale
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) wpos.le).trans hit
  exact mul_le_mul_of_nonneg_right (neg_le_neg (by linarith)) scale

end OneNorm

#print axioms OneNorm.coppersmith_of_controller
#print axioms OneNorm.coppersmith_of_splitter
#print axioms OneNorm.coppersmith_of_retry_bound
#print axioms OneNorm.coppersmith_of_scheduled_success
#print axioms OneNorm.coppersmith_of_peeling_schedules
