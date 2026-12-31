/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ConfigurablePrivateScreensCm

@[expose] public section

/-! The physical ten-screen controller accepts every supplied norm whose
reached reports are safe and whose verified prime factors fill the windows.
The probabilistic supply of norms and safe reports is a separate premise. -/
noncomputable section
namespace ConfigurablePrivateSupplyCm

open BitTape
open BitTape.ScreenReport (readGate)
open ConfigurablePrivateScreensCm (Window scan advance packet answer block)
open MainPrivateScreenReports (State factor_support)
open SmallFactorStreamedTrials (ret thenRead)
open PrivateWindowCountCm (member tally)

set_option autoImplicit false

variable {N a : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}

private theorem smallPrime {p : ℕ} (prime : p.Prime) : SmallPart.Prime p :=
  ⟨prime.two_le, fun _ _ => prime.dvd_mul.mp⟩

private theorem rough_advance (s : State a) (j : Window) (report : SmallPart.Tree s.remaining)
    (safe : SmallPart.safe j.target report) :
    SmallPart.Rough j.target (advance s j.target report).remaining :=
  (SmallPart.completeIff _ _).mpr safe

private theorem verified_mem (s : State a) {q target : ℕ} (prime : q.Prime) (divides : q ∣ a)
    (within : q ≤ target) (rough : SmallPart.Rough target s.remaining) :
    q ∈ (s.factors.map Prod.fst).toFinset := by
  rw [List.mem_toFinset, factor_support _ s.valid prime]
  exact (prime.dvd_mul.mp (s.product.symm ▸ divides)).resolve_right
    (rough q (smallPrime prime) within)

/-- The quota uses distinct verified prime labels, not multiplicities. -/
def Filled (a : ℕ) (j : Window) : Prop :=
  ∃ primes : Finset ℕ, j.quota ≤ primes.card ∧
    ∀ p ∈ primes, p.Prime ∧ p ∣ a ∧ p ≤ j.target ∧ member j.lower j.upper p = true

theorem window_pass (s : State a) (j : Window) (report : SmallPart.Tree s.remaining)
    (safe : SmallPart.safe j.target report) (filled : Filled a j) :
    j.passed (advance s j.target report) = true := by
  obtain ⟨primes, many, checked⟩ := filled
  apply decide_eq_true
  apply many.trans (Finset.card_le_card _)
  intro p found
  obtain ⟨prime, divides, size, band⟩ := checked p found
  exact Finset.mem_filter.mpr
    ⟨verified_mem _ prime divides size (rough_advance s j report safe), band⟩

/-- This trace uses the exact reached fair suffix at every screen. -/
inductive SafeTrace (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) {a : ℕ} :
    List Window → State a → List Bool → State a → List Bool → Prop where
  | done (s : State a) (coins : List Bool) : SafeTrace rh grh N [] s coins s coins
  | visit {j : Window} {rest : List Window} {s out : State a} {coins middle tail : List Bool}
      {report : SmallPart.Tree s.remaining}
      (read : readGate rh grh true (j.job N s.remaining) s.remaining_pos coins = some (report, middle))
      (safe : SmallPart.safe j.target report)
      (later : SafeTrace rh grh N rest (advance s j.target report) middle out tail) :
      SafeTrace rh grh N (j :: rest) s coins out tail

theorem SafeTrace.rough_last {windows : List Window} {s out : State a} {coins tail : List Bool}
    (trace : SafeTrace rh grh N windows s coins out tail) (last : Window)
    (endWindow : windows.getLast? = some last) : SmallPart.Rough last.target out.remaining := by
  induction trace with
  | done => cases endWindow
  | @visit j rest s out coins middle tail report _ safe later ih =>
    cases rest with
    | nil =>
      have equal : j = last := Option.some.inj endWindow
      subst last
      cases later
      exact rough_advance s j report safe
    | cons next rest =>
      exact ih endWindow

private theorem exhausted {s : State a} {target : ℕ} (rough : SmallPart.Rough target s.remaining)
    (every : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ target) : s.remaining = 1 := by
  by_contra notOne
  let p := s.remaining.minFac
  have prime : p.Prime := Nat.minFac_prime notOne
  have pDvd := Nat.minFac_dvd s.remaining
  have restDvd : s.remaining ∣ a :=
    ⟨SmallPart.value s.factors, by rw [Nat.mul_comm]; exact s.product.symm⟩
  exact rough p (smallPrime prime) (every p prime (pDvd.trans restDvd)) pDvd

theorem SafeTrace.scan_success {windows : List Window} {s out : State a} {coins tail : List Bool}
    (trace : SafeTrace rh grh N windows s coins out tail) (filled : ∀ j ∈ windows, Filled a j)
    (complete : out.remaining = 1) : scan rh grh N windows s coins = some (some out, tail) := by
  induction trace with
  | done s coins => simp [scan, complete, ret]
  | @visit j rest s out coins middle tail report read safe later ih =>
    have pass := window_pass s j report safe (filled j List.mem_cons_self)
    simp only [scan, thenRead, read, pass, ite_true]
    exact ih (fun w mem => filled w (List.mem_cons_of_mem _ mem)) complete

theorem routed_factors {out : State a} {windows : List Window}
    (every : ∀ p : ℕ, p.Prime → p ∣ a → ∃ j ∈ windows, member j.lower j.upper p = true) :
    ∀ factor ∈ out.factors, ∃ j ∈ windows, member j.lower j.upper factor.1 = true := by
  intro factor mem
  have has : factor.1 ∈ out.primes :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨factor, mem, rfl⟩)
  obtain ⟨prime, divides⟩ := out.prime_dvd has
  exact every _ prime divides

/-- For ten mounted windows, route a complete factor record whenever
the independent reached-safe-report and norm-supply conditions hold. -/
theorem ten_supplied_exec (windows : Fin 10 → Window) (s : State a) (fit : a ≤ N)
    {coins tail : List Bool} {out : State a}
    (trace : SafeTrace rh grh N (List.ofFn windows) s coins out tail)
    (filled : ∀ j ∈ List.ofFn windows, Filled a j)
    (last : Window) (endWindow : (List.ofFn windows).getLast? = some last)
    (bounded : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ last.target)
    (covered : ∀ p : ℕ, p.Prime → p ∣ a →
      ∃ j ∈ List.ofFn windows, member j.lower j.upper p = true) :
    ∃ used work, coins = used ++ tail ∧
      block.Exec (TreeIO.state (packet N s (List.ofFn windows)) true) (TreeIO.state (answer (some out)) false)
        used (work + 1) ∧
      SmallPart.value out.factors = a ∧
      ∀ factor ∈ out.factors, ∃ j ∈ List.ofFn windows, member j.lower j.upper factor.1 = true := by
  have done := exhausted (trace.rough_last last endWindow) bounded
  have read := trace.scan_success filled done
  obtain ⟨used, work, consumed, ran, _⟩ := ConfigurablePrivateScreensCm.ten_exec windows s fit read
  exact ⟨used, work, consumed, ran, by simpa only [done, mul_one] using out.product,
    routed_factors covered⟩

end ConfigurablePrivateSupplyCm

#print axioms ConfigurablePrivateSupplyCm.ten_supplied_exec
