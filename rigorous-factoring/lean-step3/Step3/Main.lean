import Step3.Hypotheses

/-!
# Step 3 (r44), phase A: the main statement and the reduction skeleton

`main_r44` is the frozen top-level statement. Its proof is sorry-free *as an assembly*; the
reduction lemmas it uses carry the phase-B `sorry`s, each marked `-- PHASE B`.

Proved here in full, with no hypothesis and for every epoch family (the r09 proofs, verbatim:
the controller of (112) is unchanged in r44):
* `correct`: on every tape, any output is the complete prime factorization;
* `halts_every_tape`, `halts_ae`: every run halts on every tape.

Proved from the cost contracts alone: `epoch_cost` (expectation) from `epoch_cost_tape`
(a per-tape bound). In r44 every loop, every test and every timer has an integer cap written
in the program ((116), (119)), so the epoch cost is bounded **on every tape**; no probabilistic
hypothesis enters the cost side. The probabilistic rows H03′–H09, H12–H14 enter only
`epoch_split`.
-/

namespace Step3.Main

open Step3 Step3.Program Step3.Hyp Filter Topology MeasureTheory

/-! ## Correctness on every tape (proved, no hypotheses) -/

/-- Controller invariant: pending cofactors times outputs is `N`; outputs are prime. -/
def Inv (N : ℕ) (s : Ctrl) : Prop :=
  (s.work.map Node.a).prod * s.out.prod = N ∧ ∀ p ∈ s.out, p.Prime

theorem inv_splitHead {N a t u : ℕ} {rest : List Node} {out : List ℕ} (hu : u ∣ a)
    (h : Inv N ⟨⟨a, t⟩ :: rest, out⟩) :
    Inv N (Ctrl.splitHead ⟨⟨a, t⟩ :: rest, out⟩ rest u a) := by
  obtain ⟨hprod, hprime⟩ := h
  refine ⟨?_, hprime⟩
  simp only [Ctrl.splitHead, List.map_cons, List.prod_cons] at hprod ⊢
  rw [← hprod, ← mul_assoc u, Nat.mul_div_cancel' hu]

theorem perfectRoot_dvd {a r : ℕ} (h : perfectRoot a = some r) : r ∣ a := by
  classical
  unfold perfectRoot at h
  split_ifs at h with hex
  · cases h
    obtain ⟨-, e, he, hre⟩ := Nat.find_spec hex
    have hd : Nat.find hex ∣ Nat.find hex ^ e := dvd_pow_self _ (by omega)
    rwa [hre] at hd

theorem ctrlStep_inv (E : EpochFamily) (ω : Tape) (k N : ℕ) (hN : 0 < N) (s : Ctrl)
    (h : Inv N s) : Inv N (ctrlStep E ω k s).1 := by
  rcases s with ⟨work, out⟩
  cases work with
  | nil => simpa [ctrlStep] using h
  | cons nd rest =>
    rcases nd with ⟨a, t⟩
    have hprod := h.1
    have hprime := h.2
    simp only [List.map_cons, List.prod_cons] at hprod
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hprod
      omega
    simp only [ctrlStep]
    by_cases h1 : a ≤ 1
    · -- a = 1: drop it
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
      have : a = 1 := by omega
      subst this
      exact ⟨by simpa using hprod, hprime⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : a.Prime
    · -- a prime: output it
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      refine ⟨?_, ?_⟩
      · simp only [List.prod_cons]
        rw [← hprod]; ring
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact h2
        · exact hprime p hp
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    split
    · next r hr => exact inv_splitHead (perfectRoot_dvd hr) h
    · by_cases h3 : 1 < t ∧ t < a ∧ t ∣ a
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; exact inv_splitHead h3.2.2 h
      rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
      split
      · next u hu =>
        by_cases h4 : 1 < u ∧ u < a ∧ u ∣ a
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]; exact inv_splitHead h4.2.2 h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]; exact ⟨by simpa using hprod, hprime⟩
      · exact ⟨by simpa using hprod, hprime⟩

theorem ctrlRun_inv (E : EpochFamily) (N : ℕ) (hN : 0 < N) (ω : Tape) (k : ℕ) :
    Inv N (ctrlRun E N ω k).1 := by
  induction k with
  | zero => exact ⟨by simp [ctrlRun], by simp [ctrlRun]⟩
  | succ k ih => exact ctrlStep_inv E ω k N hN _ ih

/-- **Correctness on every tape**, for every epoch family (no hypotheses). -/
theorem correct (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) (ω : Tape) (fs : List ℕ)
    (h : output E N ω = some fs) : IsFactorization N fs := by
  classical
  unfold output at h
  split_ifs at h with hh
  cases h
  obtain ⟨hprod, hprime⟩ := ctrlRun_inv E N (by omega) ω (Nat.find hh)
  have hw := Nat.find_spec hh
  rw [hw] at hprod
  exact ⟨by simpa using hprod, hprime⟩

/-! ## All-tape termination (proved, no hypotheses) -/

/-- Node invariant: cofactor and trial divisor at least 2, divisor at most the cofactor, and at
most the least prime factor of a composite cofactor. -/
def NodeOK (nd : Node) : Prop :=
  2 ≤ nd.a ∧ 2 ≤ nd.t ∧ nd.t ≤ nd.a ∧ (¬ nd.a.Prime → nd.t ≤ nd.a.minFac)

/-- Potential: `Σ (a² + 1 − t)` over pending nodes. -/
def pot (w : List Node) : ℕ := (w.map fun nd => nd.a * nd.a + 1 - nd.t).sum

theorem nodeOK_fresh {u : ℕ} (hu : 2 ≤ u) : NodeOK ⟨u, 2⟩ :=
  ⟨hu, le_rfl, hu, fun _ => (Nat.minFac_prime (show u ≠ 1 by omega)).two_le⟩

theorem split_ok {a t u : ℕ} (ht : t ≤ a) (h1 : 1 < u) (h2 : u < a) (h3 : u ∣ a) :
    NodeOK ⟨u, 2⟩ ∧ NodeOK ⟨a / u, 2⟩ ∧
      (u * u + 1 - 2) + ((a / u) * (a / u) + 1 - 2) < a * a + 1 - t := by
  obtain ⟨v, rfl⟩ := h3
  have hdiv : u * v / u = v := Nat.mul_div_cancel_left v (by omega)
  rw [hdiv]
  have hv : 2 ≤ v := by
    rcases Nat.lt_or_ge v 2 with hv | hv
    · interval_cases v <;> omega
    · exact hv
  refine ⟨nodeOK_fresh (by omega), nodeOK_fresh hv, ?_⟩
  have hU : 4 ≤ u * u := by nlinarith
  have hV : 4 ≤ v * v := by nlinarith
  have key : u * u + v * v + u * v + 1 ≤ (u * v) * (u * v) := by nlinarith
  generalize (u * v) * (u * v) = D at *
  generalize u * u = A at *
  generalize v * v = B at *
  generalize u * v = C at *
  omega

theorem perfectRoot_spec {a r : ℕ} (h : perfectRoot a = some r) : 1 < r ∧ r < a ∧ r ∣ a := by
  classical
  unfold perfectRoot at h
  split_ifs at h with hex
  cases h
  obtain ⟨hr, e, he, hre⟩ := Nat.find_spec hex
  refine ⟨by omega, ?_, ?_⟩
  · have hp : Nat.find hex ^ 1 < Nat.find hex ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_one, hre] at hp
    exact hp
  · have hd : Nat.find hex ∣ Nat.find hex ^ e := dvd_pow_self _ (by omega)
    rwa [hre] at hd

theorem pot_cons (nd : Node) (w : List Node) : pot (nd :: w) = (nd.a * nd.a + 1 - nd.t) + pot w := by
  simp [pot]

theorem ctrlStep_pot (E : EpochFamily) (ω : Tape) (k : ℕ) (s : Ctrl)
    (hok : ∀ nd ∈ s.work, NodeOK nd) (hne : s.work ≠ []) :
    (∀ nd ∈ (ctrlStep E ω k s).1.work, NodeOK nd) ∧ pot (ctrlStep E ω k s).1.work < pot s.work := by
  rcases s with ⟨work, out⟩
  cases work with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    rcases nd with ⟨a, t⟩
    have hnd : NodeOK ⟨a, t⟩ := hok _ (by simp)
    have hrest : ∀ x ∈ rest, NodeOK x := fun x hx => hok x (by simp [hx])
    obtain ⟨ha2, ht2, hta, hmin⟩ := hnd
    dsimp only at ha2 ht2 hta hmin
    have hpos : 0 < a * a + 1 - t := by
      have : t ≤ a * a := le_trans hta (Nat.le_mul_self a)
      omega
    -- the common shape of a verified split
    have splitCase : ∀ u, 1 < u → u < a → u ∣ a →
        (∀ x ∈ (Ctrl.splitHead ⟨⟨a, t⟩ :: rest, out⟩ rest u a).work, NodeOK x) ∧
        pot (Ctrl.splitHead ⟨⟨a, t⟩ :: rest, out⟩ rest u a).work < pot (⟨a, t⟩ :: rest) := by
      intro u h1 h2 h3
      obtain ⟨o1, o2, hlt⟩ := split_ok hta h1 h2 h3
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Ctrl.splitHead, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact o1
        · exact o2
        · exact hrest x hx
      · simp only [Ctrl.splitHead, pot_cons]
        omega
    have dropCase : (∀ x ∈ rest, NodeOK x) ∧ pot rest < pot (⟨a, t⟩ :: rest) := by
      refine ⟨hrest, ?_⟩
      rw [pot_cons]; dsimp only; omega
    simp only [ctrlStep]
    by_cases h1 : a ≤ 1
    · omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : a.Prime
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact dropCase
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    split
    · next r hr =>
      obtain ⟨r1, r2, r3⟩ := perfectRoot_spec hr
      exact splitCase r r1 r2 r3
    · by_cases h3 : 1 < t ∧ t < a ∧ t ∣ a
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
        exact splitCase t h3.1 h3.2.1 h3.2.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
      -- the trial divisor advances: it stays at most the least prime factor
      have hmf : t ≤ a.minFac := hmin h2
      have hlt : t < a.minFac := by
        rcases Nat.lt_or_ge t a.minFac with h | h
        · exact h
        · exfalso
          have heq : t = a.minFac := le_antisymm hmf h
          apply h3
          refine ⟨by rw [heq]; exact (Nat.minFac_prime (by omega)).one_lt, ?_, by rw [heq]; exact Nat.minFac_dvd a⟩
          rw [heq]
          exact (Nat.not_prime_iff_minFac_lt ha2).mp h2
      have advance : (∀ x ∈ (⟨a, t + 1⟩ :: rest : List Node), NodeOK x) ∧
          pot (⟨a, t + 1⟩ :: rest) < pot (⟨a, t⟩ :: rest) := by
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · refine ⟨ha2, show 2 ≤ t + 1 by omega, show t + 1 ≤ a from ?_, fun _ => hlt⟩
            have := Nat.minFac_le (show 0 < a by omega)
            omega
          · exact hrest x hx
        · simp only [pot_cons]
          have : t + 1 ≤ a * a := by
            have := Nat.minFac_le (show 0 < a by omega)
            nlinarith
          omega
      split
      · next u hu =>
        by_cases h4 : 1 < u ∧ u < a ∧ u ∣ a
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]
          exact splitCase u h4.1 h4.2.1 h4.2.2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
          exact advance
      · exact advance

/-- **All-tape termination**, for every epoch family (no hypotheses): the potential
`Σ (a² + 1 − t)` strictly decreases at every step while work remains. -/
theorem halts_every_tape (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) (ω : Tape) : Halts E N ω := by
  by_contra hne
  have hall : ∀ k, (ctrlRun E N ω k).1.work ≠ [] := fun k hk => hne ⟨k, hk⟩
  have hdec : ∀ k, (∀ nd ∈ (ctrlRun E N ω k).1.work, NodeOK nd) ∧
      pot (ctrlRun E N ω k).1.work + k ≤ pot [⟨N, 2⟩] := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, by simp [ctrlRun]⟩
      intro nd hnd
      simp only [ctrlRun, List.mem_cons, List.not_mem_nil, or_false] at hnd
      subst hnd
      exact nodeOK_fresh hN
    | succ k ih =>
      obtain ⟨hok, hle⟩ := ih
      obtain ⟨hok', hlt⟩ := ctrlStep_pot E ω k _ hok (hall k)
      exact ⟨hok', by simp only [ctrlRun]; omega⟩
  have := (hdec (pot [⟨N, 2⟩] + 1)).2
  omega

theorem halts_ae (E : EpochFamily) (N : ℕ) (hN : 2 ≤ N) :
    ∀ᵐ ω ∂coinMeasure, Halts E N ω :=
  Filter.Eventually.of_forall fun ω => halts_every_tape E N hN ω

/-! ## Reduction lemmas (PHASE B) -/

/-- Measurability of the cost: every stage reads a bounded tape prefix. -/
theorem cost_measurable (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid) (N : ℕ) :
    Measurable fun ω => ((totalCost (factorR44 S) N ω : ℕ∞) : ENNReal) := by
  sorry -- PHASE B: cylinder sets; ctrlRun step k depends on finitely many coordinates.

/-- **Root fibre of the concrete private draw** (E.5; replaces r09's hypothesis H10). The draw
law is invariant under multiplying the root by any square root of unity mod `a`: the root is
uniform on the units of `[1, a)` and the public part depends only on `root² mod a`. -/
theorem rootFibre_draw (a : ℕ) (ha : 2 ≤ a) (ζ : ℕ) (hζ : Nat.Coprime ζ a) (hζ2 : ζ ^ 2 % a = 1 % a)
    (pub : ShapePublic) (r : ℕ) (hr : r < a) :
    Prog.prob (drawShape a) (fun x => x = .ok ⟨pub, r⟩) =
      Prog.prob (drawShape a) (fun x => x = .ok ⟨pub, (ζ * r) % a⟩) := by
  sorry -- PHASE B: r ↦ ζ r mod a is a bijection of the accepted roots; (ζ r)² ≡ r².

/-- **Factor exits are proper (release 2.1.0).** On every tape and from every cursor, the r44
epoch returns `none` or a proper divisor `1 < u < a`, `u ∣ a`. In particular it cannot end with
`some 1` (a trivial small-batch exit) or with `.split 1` (a trivial bank or field exit). -/
theorem properExit_spec {a u : ℕ} {o : Option ℕ} (h : properExit a o = some u) :
    1 < u ∧ u < a ∧ u ∣ a := by
  cases o with
  | none => simp [properExit] at h
  | some v =>
    by_cases hv : 1 < v ∧ v < a ∧ v ∣ a
    · simp only [properExit, if_pos hv, Option.some.injEq] at h
      exact h ▸ hv
    · simp [properExit, if_neg hv] at h

theorem fastEpoch_exit_proper (S : Stages) (a : ℕ) (ω : Tape) (i u : ℕ)
    (h : (fastEpoch S a ω i).val = some u) : 1 < u ∧ u < a ∧ u ∣ a := by
  apply properExit_spec (o := (fastEpochCore S a ω i).val)
  exact h

theorem fastEpoch_not_one (S : Stages) (a : ℕ) (ω : Tape) (i : ℕ) :
    (fastEpoch S a ω i).val ≠ some 1 := fun h =>
  absurd (fastEpoch_exit_proper S a ω i 1 h).1 (lt_irrefl 1)

/-- Epoch milestone 1: a fresh epoch on a large odd composite non-prime-power splits it with
probability bounded below (H.3 batch on non-hard inputs; descent, kernel and E.5 on hard ones). -/
theorem epoch_split (S : Stages) (H : Bundle S) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ᶠ a in atTop, 1 < a → ¬ a.Prime → Odd a → perfectRoot a = none →
      ENNReal.ofReal p₀ ≤
        Prog.prob (fastEpoch S a) (fun o => ∃ u, o = some u ∧ 1 < u ∧ u < a ∧ u ∣ a) := by
  sorry -- PHASE B: non-hard a: H12. Hard a: H03′ (+ (29)) → favourable field; H04 + eq. (8)
        -- from H01 → 11/16 supply; H14 bank; H06′ + ECM lemma (H01, H02) → counted draws;
        -- H13 → both timers pass (n slices); H07′ + Markov → no cap overflow; H05 → rows;
        -- H08 → separation; Wiedemann 7/16; H09 → square; rootFibre_draw → E.5 ≥ 1/2.

/-- Epoch milestone 2, per tape: every r44 epoch costs at most `exp((c + η)Λ)` on every tape,
eventually. Uses the concrete caps (draws `R_s`, invocation caps (116), slices (119), elliptic
caps), the cost contracts of H11 and the imported ledger `Round44.roundMaximum`. -/
theorem epoch_cost_tape (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid) :
    ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop, ∀ ω i,
      ((fastEpoch S a ω i).bill.total : ℝ) ≤ Real.exp ((c44 + η) * Λ a) := by
  sorry -- PHASE B: per-tag sums; tag t pays ≤ invCap_t × price_t = L[row_t] by
        -- `Round44.allFirstBands`/`allSecondBands` and (119); contracts × capped counts;
        -- `rowVal_le_c44` (from `Round44.roundMaximum`); 98 + 8 tags absorb a constant.

/-- Epoch milestone 2: the expected epoch cost (proved from the per-tape bound). -/
theorem epoch_cost (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid) :
    ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
      Prog.expect (fastEpoch S a) (fun o => (o.bill.total : ENNReal)) ≤
        ENNReal.ofReal (Real.exp ((c44 + η) * Λ a)) := by
  intro η hη
  filter_upwards [epoch_cost_tape S valid hc η hη] with a ha
  unfold Prog.expect
  calc ∫⁻ ω, ((fastEpoch S a ω 0).bill.total : ENNReal) ∂coinMeasure
      ≤ ∫⁻ _ω, ENNReal.ofReal (Real.exp ((c44 + η) * Λ a)) ∂coinMeasure := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (ha ω 0)
    _ = ENNReal.ofReal (Real.exp ((c44 + η) * Λ a)) := by simp [lintegral_const]

/-- Epoch milestone 3: every epoch is bounded on every tape for each fixed input. -/
theorem epoch_bounded (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid) : ∀ a, ∃ B : ℕ, ∀ ω i, (fastEpoch S a ω i).bill.total ≤ B := by
  sorry -- PHASE B: caps R_s, Q_pr, invocation caps, n slices of sliceLen, fuel; H11.finite,
        -- H11.costSlice.

/-- Generic capped-epoch theorem (r09 statement verbatim): fresh epochs on disjoint slices,
persistent trial division and verified recursion turn the epoch milestones into the bound. -/
theorem controller_cost (E : EpochFamily) (c : ℝ)
    (hread : ∀ a, (E a).FiniteRead)
    (hbdd : ∀ a, ∃ B : ℕ, ∀ ω i, (E a ω i).bill.total ≤ B)
    (hsplit : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ᶠ a in atTop, 1 < a → ¬ a.Prime → Odd a → perfectRoot a = none →
      ENNReal.ofReal p₀ ≤ Prog.prob (E a) (fun o => ∃ u, o = some u ∧ 1 < u ∧ u < a ∧ u ∣ a))
    (hcost : ∀ η : ℝ, 0 < η → ∀ᶠ a in atTop,
      Prog.expect (E a) (fun o => (o.bill.total : ENNReal)) ≤ ENNReal.ofReal (Real.exp ((c + η) * Λ a))) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      expectedCost E N ≤ ENNReal.ofReal (Real.exp ((c + η) * Λ N)) := by
  sorry -- PHASE B: (112): geometric tail per node; ≤ 2⌊log₂N⌋−1 nodes; Λ eventually monotone;
        -- poly(n) control charges absorbed by exp(ηΛ); finite small-cofactor range by hbdd.

/-- The r44 epoch reads a bounded tape prefix. -/
theorem epoch_finiteRead (S : Stages) (valid : ℕ → FieldData → PublicRow → Prop)
    (hc : StageContracts S valid) : ∀ a, (fastEpoch S a).FiniteRead := by
  sorry -- PHASE B: composition of finite-read programs; bits/coin read one position each.

/-! ## The main statement -/

/-- **Conditional r44 factoring theorem (paper Theorem 1, case r44).** For the fixed r44
program with the cited stages `S`, under the hypothesis bundle `H` (HYPOTHESES.md):
1. on every tape, any output is the complete prime factorization of `N` with multiplicities;
2. the program halts with probability 1 (in fact on every tape, `halts_every_tape`);
3. its cost is measurable and its expected bit cost is at most `exp((c + η) Λ(N))`
   eventually, for every `η > 0`, with `c = 19431417 / 10^7`. -/
theorem main_r44 (S : Stages) (H : Bundle S) :
    (∀ N : ℕ, 2 ≤ N → ∀ ω : Tape, ∀ fs : List ℕ,
        output (factorR44 S) N ω = some fs → IsFactorization N fs) ∧
    (∀ N : ℕ, 2 ≤ N → ∀ᵐ ω ∂coinMeasure, Halts (factorR44 S) N ω) ∧
    (∀ N : ℕ, Measurable fun ω => ((totalCost (factorR44 S) N ω : ℕ∞) : ENNReal)) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
        expectedCost (factorR44 S) N ≤ ENNReal.ofReal (Real.exp ((c44 + η) * Λ N))) :=
  ⟨fun N hN ω fs h => correct _ N hN ω fs h,
   fun N hN => halts_ae _ N hN,
   fun N => cost_measurable S H.valid H.h11 N,
   controller_cost (factorR44 S) c44 (epoch_finiteRead S H.valid H.h11)
     (epoch_bounded S H.valid H.h11) (epoch_split S H) (epoch_cost S H.valid H.h11)⟩

/-- The same bound for the multitape model, given the one cost-transfer hypothesis. -/
theorem main_r44_multitape (S : Stages) (H : Bundle S) (R : MultitapeRefinement (factorR44 S)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∫⁻ ω, ((R.M.time N ω : ℕ∞) : ENNReal) ∂coinMeasure ≤
        ENNReal.ofReal (Real.exp ((c44 + η) * Λ N)) := by
  sorry -- PHASE B: coupling φ is measure preserving; time ≤ c(n+1)^k(1+cost) on halting tapes;
        -- absorb c(n+1)^k into exp(ηΛ/2) and apply main_r44 at η/2.

end Step3.Main
