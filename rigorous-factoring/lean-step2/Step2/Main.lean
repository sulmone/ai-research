import Step2.Hypotheses
import Step2.Controller
import Step2.EpochRead

/-!
# Step 2: the main statement and the reduction

`main_r09` is the frozen top-level statement. Its proof is an assembly of:
* `correct`, `halts_every_tape`, `halts_ae` (Controller.lean; no hypothesis, every epoch family);
* `cost_measurable`, `epoch_finiteRead`, `epoch_bounded` (phase B1; from H11 `finiteRead` only);
* `controller_cost` (phase B2, Controller.lean; generic, every epoch family);
* `epoch_split` and `epoch_cost`, the two epoch milestones. These two still carry `sorry`
  (phase B3–B6, marked `-- PHASE B`).

`main_r09_multitape` (phase B8) is proved from `main_r09` and `MultitapeRefinement`.
-/

namespace Step2.Main

open Step2 Step2.Program Step2.Hyp Filter Topology MeasureTheory


/-- Measurability of the cost (phase B1): every stage reads a bounded tape prefix. -/
theorem cost_measurable (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid) (N : ℕ) :
    Measurable fun ω => ((totalCost (factorR09 S) N ω : ℕ∞) : ENNReal) :=
  cost_measurable_of_finiteRead _ (fr_fastEpoch S hc) N

/-- Epoch milestone 1: a fresh epoch on a large odd composite non-prime-power splits it with
probability bounded below (lines 417–421, 485–496, 2147–2156). -/
theorem epoch_split (S : Stages) (H : Bundle S) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ᶠ a in atTop, 1 < a → ¬ a.Prime → Odd a → perfectRoot a = none →
      ENNReal.ofReal p₀ ≤
        Prog.prob (fastEpoch S a) (fun o => ∃ u, o = some u ∧ 1 < u ∧ u < a ∧ u ∣ a) := by
  sorry -- PHASE B (B4–B6): H03,H04 (+Markov, union) & H01 eq.(8) deletion → favourable field;
        -- H06 + ECM lemma (H01,H02) + H05 → C+1 rows; H08 → separation; Wiedemann 7/16;
        -- H09 → square; H10 → E.5 split ≥ 1/2.

/-- Epoch milestone 2: expected epoch cost fits the step-1 ledger (lines 464–486, 2108–2146). -/
theorem epoch_cost (S : Stages) (H : Bundle S) :
    ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
      Prog.expect (fastEpoch S a) (fun o => (o.bill.total : ENNReal)) ≤
        ENNReal.ofReal (Real.exp ((cR09 + η) * Λ a)) := by
  sorry -- PHASE B (B3). Not derivable yet even with H11 shapeSize/entryCount: stages also need
        -- a fresh-read (cursor-shift) contract and a polynomial cap on probeCap (PHASE-B.md F5, F6).
        -- Plan: per-tag sums; H07 arrivals × screen caps (τ w_h) = Ledger.privateScreen;
        -- H11 per-call caps × request/admission counts; Ledger.fineLedger.maximum.

/-- The fine-grid epoch reads a bounded tape prefix (phase B1, from H11 `finiteRead`). -/
theorem epoch_finiteRead (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid) : ∀ a, (fastEpoch S a).FiniteRead :=
  fr_fastEpoch S hc

/-- Epoch milestone 3 (phase B1): for each fixed input, the epoch's bill from cursor 0 (the
cursor the controller uses) is bounded on every tape. The phase-A form quantified over every
start cursor `i`; that form does not follow from H11, because a stage may read further at a
later cursor. The controller only starts epochs at cursor 0. -/
theorem epoch_bounded (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid) : ∀ a, ∃ B : ℕ, ∀ ω, (fastEpoch S a ω 0).bill.total ≤ B :=
  fun a => (fr_fastEpoch S hc a).bill_bounded 0

/-! ## The main statement -/

/-- **The reduction, with no `sorry`.** The conclusion of `main_r09` follows from H11 alone
(through `finiteRead`) plus the two epoch milestones, taken here as explicit premises.
`main_r09` instantiates the premises with `epoch_split` and `epoch_cost`. -/
theorem main_r09_of_epochs (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid)
    (hsplit : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ᶠ a in atTop, 1 < a → ¬ a.Prime → Odd a → perfectRoot a = none →
      ENNReal.ofReal p₀ ≤
        Prog.prob (fastEpoch S a) (fun o => ∃ u, o = some u ∧ 1 < u ∧ u < a ∧ u ∣ a))
    (hcost : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
      Prog.expect (fastEpoch S a) (fun o => (o.bill.total : ENNReal)) ≤
        ENNReal.ofReal (Real.exp ((cR09 + η) * Λ a))) :
    (∀ N : ℕ, 2 ≤ N → ∀ ω : Tape, ∀ fs : List ℕ,
        output (factorR09 S) N ω = some fs → IsFactorization N fs) ∧
    (∀ N : ℕ, 2 ≤ N → ∀ᵐ ω ∂coinMeasure, Halts (factorR09 S) N ω) ∧
    (∀ N : ℕ, Measurable fun ω => ((totalCost (factorR09 S) N ω : ℕ∞) : ENNReal)) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
        expectedCost (factorR09 S) N ≤ ENNReal.ofReal (Real.exp ((cR09 + η) * Λ N))) :=
  ⟨fun N hN ω fs h => correct _ N hN ω fs h,
   fun N hN => halts_ae _ N hN,
   fun N => cost_measurable S valid hc N,
   controller_cost (factorR09 S) cR09 (by unfold cR09; norm_num)
     (epoch_finiteRead S valid hc) hsplit hcost⟩

/-- **Conditional r09 factoring theorem (step 2).** For the fixed fine-grid program with the
cited stages `S`, under the hypothesis bundle `H` (HYPOTHESES.md H01–H11):
1. on every tape, any output is the complete prime factorization of `N` with multiplicities;
2. the program halts with probability 1;
3. its cost is measurable and its expected bit cost is at most `exp((c + η) Λ(N))`
   eventually, for every `η > 0`, with `c = 21546302153 / 10^10`. -/
theorem main_r09 (S : Stages) (H : Bundle S) :
    (∀ N : ℕ, 2 ≤ N → ∀ ω : Tape, ∀ fs : List ℕ,
        output (factorR09 S) N ω = some fs → IsFactorization N fs) ∧
    (∀ N : ℕ, 2 ≤ N → ∀ᵐ ω ∂coinMeasure, Halts (factorR09 S) N ω) ∧
    (∀ N : ℕ, Measurable fun ω => ((totalCost (factorR09 S) N ω : ℕ∞) : ENNReal)) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
        expectedCost (factorR09 S) N ≤ ENNReal.ofReal (Real.exp ((cR09 + η) * Λ N))) :=
  main_r09_of_epochs S H.valid H.h11 (epoch_split S H) (epoch_cost S H)

/-! ## The multitape corollary (phase B8) -/

/-- The machine configuration after `T` steps depends only on the first `T` coins. -/
theorem runFor_dependsOn (M : MultiTM) (N T : ℕ) : DependsOn (fun ω => M.runFor N ω T) T := by
  induction T with
  | zero => intro ω ω' _; rfl
  | succ T ih =>
    intro ω ω' h
    show M.step (ω T) (M.runFor N ω T) = M.step (ω' T) (M.runFor N ω' T)
    rw [h T (Nat.lt_succ_self T)]
    exact congrArg _ (ih ω ω' fun j hj => h j (by omega))

theorem measurable_time (M : MultiTM) (N : ℕ) :
    Measurable fun ω => ((M.time N ω : ℕ∞) : ENNReal) := by
  classical
  have heq : (fun ω => ((M.time N ω : ℕ∞) : ENNReal)) = fun ω =>
      ⨅ T, (if M.halt (M.runFor N ω T).q then (T : ENNReal) else ⊤) := by
    funext ω
    unfold MultiTM.time
    by_cases hh : ∃ T, M.halt (M.runFor N ω T).q
    · rw [dif_pos hh]
      apply le_antisymm
      · apply le_iInf
        intro T
        split_ifs with hT
        · simpa using Nat.find_min' hh hT
        · exact le_top
      · exact iInf_le_of_le (Nat.find hh) (by rw [if_pos (Nat.find_spec hh)]; simp)
    · rw [dif_neg hh, ENat.toENNReal_top]
      symm
      rw [iInf_eq_top]
      intro T
      rw [if_neg fun hT => hh ⟨T, hT⟩]
  rw [heq]
  refine Measurable.iInf fun T => ?_
  refine DependsOn.measurable (n := T) ?_
  intro ω ω' h
  simp only [runFor_dependsOn M N T ω ω' h]

/-- **Cost transfer (phase B8)**, for every epoch family: a measurable cost with expected
value `exp((c + η) Λ)` and a `MultitapeRefinement` give expected machine time
`exp((c + η) Λ)`. -/
theorem multitape_transfer (E : EpochFamily) (c : ℝ) (hc : 0 ≤ c) (R : MultitapeRefinement E)
    (hmeas : ∀ N : ℕ, Measurable fun ω => ((totalCost E N ω : ℕ∞) : ENNReal))
    (hcost : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
        expectedCost E N ≤ ENNReal.ofReal (Real.exp ((c + η) * Λ N))) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∫⁻ ω, ((R.M.time N ω : ℕ∞) : ENNReal) ∂coinMeasure ≤
        ENNReal.ofReal (Real.exp ((c + η) * Λ N)) := by
  intro η hη
  have hmain := hcost (η / 2) (half_pos hη)
  filter_upwards [hmain, poly_le_exp_Λ (2 * R.c * 2 ^ R.k) R.k (half_pos hη),
    eventually_ge_atTop 16] with N hN hpoly h16
  set C : ℕ := R.c * (bitLen N + 1) ^ R.k with hCdef
  -- machine time on coupled coins is at most `C (1 + cost)` on every tape
  have hpt : ∀ ω, ((R.M.time N (R.φ ω) : ℕ∞) : ENNReal) ≤
      (C : ENNReal) * (1 + ((totalCost E N ω : ℕ∞) : ENNReal)) := by
    intro ω
    classical
    have hh := halts_every_tape E N (by omega) ω
    have hout : output E N ω = some (ctrlRun E N ω (Nat.find hh)).1.out := by
      unfold output; rw [dif_pos hh]
    obtain ⟨T, hT, hTle, -⟩ := R.simulate N (by omega) ω _ hout
    have htime : R.M.time N (R.φ ω) ≤ (T : ℕ∞) := by
      unfold MultiTM.time
      have hex : ∃ T, R.M.halt (R.M.runFor N (R.φ ω) T).q := ⟨T, hT⟩
      rw [dif_pos hex]
      exact_mod_cast Nat.find_min' hex hT
    have h1 : ((R.M.time N (R.φ ω) : ℕ∞) : ENNReal) ≤ ((T : ℕ∞) : ENNReal) :=
      ENat.toENNReal_le.mpr htime
    refine le_trans h1 (le_trans (ENat.toENNReal_le.mpr hTle) (le_of_eq ?_))
    rw [ENat.toENNReal_mul, ENat.toENNReal_add]
    simp [hCdef]
  rw [← R.coupling.lintegral_comp (measurable_time R.M N)]
  have hcostm := hmeas N
  calc ∫⁻ ω, ((R.M.time N (R.φ ω) : ℕ∞) : ENNReal) ∂coinMeasure
      ≤ ∫⁻ ω, (C : ENNReal) * (1 + ((totalCost E N ω : ℕ∞) : ENNReal)) ∂coinMeasure :=
        lintegral_mono hpt
    _ = (C : ENNReal) * (1 + expectedCost E N) := by
        rw [lintegral_const_mul _ (hcostm.const_add 1),
          lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        rfl
    _ ≤ (C : ENNReal) * (1 + ENNReal.ofReal (Real.exp ((c + η / 2) * Λ N))) := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp ((c + η) * Λ N)) := by
        have hΛ : 0 ≤ Λ N := Λ_nonneg (by omega)
        have hc0 : 0 ≤ c := hc
        set e := Real.exp ((c + η / 2) * Λ N)
        have he1 : 1 ≤ e := Real.one_le_exp (mul_nonneg (by linarith) hΛ)
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        have hCle : (C : ℝ) ≤ R.c * 2 ^ R.k * (Real.log N + 1) ^ R.k := by
          rw [hCdef]
          push_cast
          have hb := bitLen_le_log (N := N) (by omega)
          calc (R.c : ℝ) * ((bitLen N : ℝ) + 1) ^ R.k ≤ R.c * (2 * (Real.log N + 1)) ^ R.k := by
                gcongr; linarith
            _ = R.c * 2 ^ R.k * (Real.log N + 1) ^ R.k := by rw [mul_pow]; ring
        calc (C : ℝ) * (1 + e) ≤ (C : ℝ) * (2 * e) := by gcongr; linarith
          _ = 2 * (C : ℝ) * e := by ring
          _ ≤ (2 * R.c * 2 ^ R.k) * (Real.log N + 1) ^ R.k * e :=
              mul_le_mul_of_nonneg_right (by linarith [hCle]) (by positivity)
          _ ≤ Real.exp (η / 2 * Λ N) * e := by gcongr
          _ = Real.exp ((c + η) * Λ N) := by
              rw [← Real.exp_add]; ring_nf

/-- The same bound for the leaderboard's multitape model, given the one cost-transfer
hypothesis. -/
theorem main_r09_multitape (S : Stages) (H : Bundle S) (R : MultitapeRefinement (factorR09 S)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∫⁻ ω, ((R.M.time N ω : ℕ∞) : ENNReal) ∂coinMeasure ≤
        ENNReal.ofReal (Real.exp ((cR09 + η) * Λ N)) :=
  multitape_transfer _ cR09 (by unfold cR09; norm_num) R (main_r09 S H).2.2.1 (main_r09 S H).2.2.2

end Step2.Main
