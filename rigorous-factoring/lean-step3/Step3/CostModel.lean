import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Round44

/-!
# Step 3 (r44), phase A: cost model

Copied from the r09 interface (`lean-step2/Step2/CostModel.lean`) with three changes:
* the ledger tags are indices into the kernel-checked r44 ledger list `Round44.charges`
  (98 rows, imported from `lean-margins-r41-r44`), not step 1's r09 rows;
* two sub-leading tags are added (`lattice`, `verify`);
* the constant is `c44 = 19431417/10^7 = Round44.cap`.
The tape, the coin measure, `Prog`, the controller, `Halts`, `output`, `totalCost` and
`expectedCost` are unchanged, so the r09 correctness and termination proofs apply verbatim.

Semantics: a program is a **pure function of an infinite fair coin tape** (`Tape := ℕ → Bool`).
This is the tape model recommended by two of the three committee designs (Astra, Carbon).

* `Prog α` reads tape bits from a cursor and returns a value, the new cursor and a *bill*.
  Every `Prog` is total and reads finitely many bits: all loops inside an epoch are capped.
* A bill is a list of `(ChargeTag, ℕ)` entries. Each tag names an r44 ledger row
  (`Round44.charges` index) or a sub-leading charge (coefficient 0 in the ledger, i.e. `exp(o(Λ))`).
  Charges are explicit natural numbers written into the program text; they are *not*
  computed from the Lean code. `MultitapeRefinement` (Hypotheses.lean) is the single place
  where the charges are tied to a machine model.
* The unbounded part (fresh epochs, persistent trial division, verified recursion) is the
  controller `ctrlRun`. It is indexed by a step counter `k`; step `k` reads only the disjoint
  sub-tape `slice ω k`. Halting is the proposition `Halts`, **not** a typing artifact
  (Fable's warning): `ctrlRun` is defined for every `k` whether or not the work list empties.
* Expected cost is the lower Lebesgue integral of the halting cost (`⊤` on non-halting tapes)
  against the product coin measure. Because the lower integral of a non-measurable function
  can undershoot, the main theorem states measurability of the cost separately.
-/

namespace Step3

open MeasureTheory

/-! ## Tapes and the coin measure -/

/-- An infinite fair coin tape. -/
abbrev Tape := ℕ → Bool

/-- The fair coin on `Bool`. -/
noncomputable def fairCoin : Measure Bool := (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

/-- The product measure on tapes: independent fair bits. -/
noncomputable def coinMeasure : Measure Tape := Measure.infinitePi (fun _ : ℕ => fairCoin)

instance : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

/-- Disjoint sub-tapes. Controller step `k` reads only coordinates `Nat.pair k i`. -/
def slice (ω : Tape) (k : ℕ) : Tape := fun i => ω (Nat.pair k i)

/-! ## Charges -/

/-- Charges that the ledger treats as `exp(o(Λ))` (coefficient 0). -/
inductive SubTag
  /-- Controller: primality, perfect powers, trial divisor, verification of proposed divisors. -/
  | control
  /-- Epoch setup: schedules, degenerate-range guards (supplement lines 171–174). -/
  | setup
  /-- One H.1 field draw with its acceptance tests (lines 165–174). -/
  | fieldDraw
  /-- Short-probe construction, H.22–H.26 (lines 1063–1066: coefficient 0). -/
  | probeConstruction
  /-- Wiedemann random vectors and scans outside the `dependence` row. -/
  | kernelSetup
  /-- Final E.5 gcd. -/
  | finalGcd
  /-- Public rectangle recovery: planar Gauss reduction and the rectangle tests (§48, (117)). -/
  | lattice
  /-- Exact division, size gates and the complete verification of a coordinate (§§47–48). -/
  | verify
  deriving DecidableEq, Repr

/-- A charge tag: an index into the r44 ledger list `Round44.charges`, or a sub-leading charge. -/
inductive ChargeTag
  | row (r : Fin Round44.charges.length)
  | sub (s : SubTag)

/-- A bill: the list of charges incurred, in order. -/
abbrev Bill := List (ChargeTag × ℕ)

/-- Total bit cost of a bill. -/
def Bill.total (b : Bill) : ℕ := (b.map Prod.snd).sum

open Classical in
/-- The part of a bill charged to rows satisfying `p`. -/
noncomputable def Bill.part (p : ChargeTag → Prop) (b : Bill) : ℕ :=
  ((b.filter (fun e => decide (p e.1))).map Prod.snd).sum

open Classical in
/-- Number of bill entries (calls) whose tag satisfies `p`. Used to count stage arrivals. -/
noncomputable def Bill.calls (p : ChargeTag → Prop) (b : Bill) : ℕ :=
  (b.filter (fun e => decide (p e.1))).length

/-! ## Capped tape programs -/

/-- Result of running a program from a cursor. -/
structure Out (α : Type) where
  val : α
  pos : ℕ
  bill : Bill

/-- A capped randomized program: a pure function of the tape and a start cursor. -/
def Prog (α : Type) : Type := Tape → ℕ → Out α

namespace Prog

def pure' {α : Type} (a : α) : Prog α := fun _ i => ⟨a, i, []⟩

def bind' {α β : Type} (p : Prog α) (f : α → Prog β) : Prog β := fun ω i =>
  let r := p ω i
  let s := f r.val ω r.pos
  ⟨s.val, s.pos, r.bill ++ s.bill⟩

instance : Monad Prog where
  pure := pure'
  bind := bind'

/-- One fresh fair bit. -/
def coin : Prog Bool := fun ω i => ⟨ω i, i + 1, []⟩

/-- `k` fresh bits read most significant first, as a natural number below `2^k`. -/
def bits : ℕ → Prog ℕ
  | 0 => pure 0
  | k + 1 => do
    let b ← coin
    let r ← bits k
    pure ((if b then 2 ^ k else 0) + r)

/-- Charge `c` bit operations to tag `t`. -/
def charge (t : ChargeTag) (c : ℕ) : Prog Unit := fun _ i => ⟨(), i, [(t, c)]⟩

/-- Repeat `body` at most `cap` times until it returns `some`. Exhaustion returns `none`. -/
def repeatCap {β : Type} : ℕ → Prog (Option β) → Prog (Option β)
  | 0, _ => pure none
  | k + 1, body => do
    match ← body with
    | some b => pure (some b)
    | none => repeatCap k body

/-- Probability that the value returned from cursor 0 satisfies `Q`.
Because a program reads only fresh bits from its cursor onward, this is also its law
conditional on any history (shift invariance of `coinMeasure`; a phase-B lemma). -/
noncomputable def prob {α : Type} (p : Prog α) (Q : α → Prop) : ENNReal :=
  coinMeasure {ω | Q (p ω 0).val}

/-- Expectation of a function of the full output, from cursor 0. -/
noncomputable def expect {α : Type} (p : Prog α) (f : Out α → ENNReal) : ENNReal :=
  ∫⁻ ω, f (p ω 0) ∂coinMeasure

/-- The program reads a bounded prefix of the tape: from each cursor its whole output is a
function of the first `n` coordinates. Every capped program has this property. -/
def FiniteRead {α : Type} (p : Prog α) : Prop :=
  ∀ i, ∃ n, ∀ ω ω' : Tape, (∀ j < n, ω j = ω' j) → p ω i = p ω' i

end Prog

/-! ## Stage results with early proper-factor exits -/

/-- Stage outcome: a proposed proper divisor (an early gcd exit), a failure, or a value. -/
inductive Res (α : Type)
  | split (u : ℕ)
  | fail
  | ok (a : α)

namespace Res

def isOk {α : Type} : Res α → Prop
  | ok _ => True
  | _ => False

/-- Sequencing of stages: early exits and failures propagate. -/
def andThen {α β : Type} (p : Prog (Res α)) (f : α → Prog (Res β)) : Prog (Res β) := do
  match ← p with
  | split u => pure (split u)
  | fail => pure fail
  | ok a => f a

end Res

/-! ## The controller: fresh epochs, persistent trial division, verified recursion -/

/-- Bit length, as in step 1 (`bit(u) = 1 + ⌊log₂ u⌋`). -/
def bitLen (a : ℕ) : ℕ := a.log2 + 1

/-- The controller's fixed polynomial charge per step: deterministic primality, perfect-power
detection, one trial division and the verification of a proposed divisor. -/
def controlCharge (a : ℕ) : ℕ := (bitLen a + 1) ^ 12

open Classical in
/-- Least `r ≥ 2` with `r ^ e = a` for some `e ≥ 2`, if `a` is a perfect power. -/
noncomputable def perfectRoot (a : ℕ) : Option ℕ :=
  if h : ∃ r, 2 ≤ r ∧ ∃ e, 2 ≤ e ∧ r ^ e = a then some (Nat.find h) else none

/-- A recursion node: a cofactor and its persistent trial divisor (next divisor to test). -/
structure Node where
  a : ℕ
  t : ℕ

/-- Controller state: pending nodes and certified prime outputs (with multiplicity). -/
structure Ctrl where
  work : List Node
  out : List ℕ

/-- An epoch family: for each cofactor, a capped tape program that proposes a divisor. -/
abbrev EpochFamily := ℕ → Prog (Option ℕ)

/-- Replace the head node by the two parts of a verified split. -/
def Ctrl.splitHead (s : Ctrl) (rest : List Node) (u a : ℕ) : Ctrl :=
  ⟨⟨u, 2⟩ :: ⟨a / u, 2⟩ :: rest, s.out⟩

open Classical in
/-- One controller step on sub-tape `slice ω k`. Every proposed divisor is verified, so the
outputs are certified primes on every tape whatever the epoch does. -/
noncomputable def ctrlStep (E : EpochFamily) (ω : Tape) (k : ℕ) (s : Ctrl) : Ctrl × Bill :=
  match s.work with
  | [] => (s, [])
  | ⟨a, t⟩ :: rest =>
    let c : Bill := [(.sub .control, controlCharge a)]
    if a ≤ 1 then (⟨rest, s.out⟩, c)
    else if a.Prime then (⟨rest, a :: s.out⟩, c)
    else match perfectRoot a with
      | some r => (s.splitHead rest r a, c)
      | none =>
        if 1 < t ∧ t < a ∧ t ∣ a then (s.splitHead rest t a, c)
        else
          let r := E a (slice ω k) 0
          let next : Ctrl := ⟨⟨a, t + 1⟩ :: rest, s.out⟩
          match r.val with
          | some u =>
            if 1 < u ∧ u < a ∧ u ∣ a then (s.splitHead rest u a, c ++ r.bill)
            else (next, c ++ r.bill)
          | none => (next, c ++ r.bill)

/-- Controller state and cumulative cost after `k` steps on input `N`. -/
noncomputable def ctrlRun (E : EpochFamily) (N : ℕ) (ω : Tape) : ℕ → Ctrl × ℕ
  | 0 => (⟨[⟨N, 2⟩], []⟩, 0)
  | k + 1 =>
    let prev := ctrlRun E N ω k
    let nxt := ctrlStep E ω k prev.1
    (nxt.1, prev.2 + nxt.2.total)

/-- The run halts: the work list empties after finitely many steps. -/
def Halts (E : EpochFamily) (N : ℕ) (ω : Tape) : Prop :=
  ∃ k, (ctrlRun E N ω k).1.work = []

open Classical in
/-- Output on halting tapes; `none` on non-halting tapes. -/
noncomputable def output (E : EpochFamily) (N : ℕ) (ω : Tape) : Option (List ℕ) :=
  if h : Halts E N ω then some (ctrlRun E N ω (Nat.find h)).1.out else none

open Classical in
/-- Total bit cost: the cumulative charge at the halting step, `⊤` if the run never halts. -/
noncomputable def totalCost (E : EpochFamily) (N : ℕ) (ω : Tape) : ℕ∞ :=
  if h : Halts E N ω then ((ctrlRun E N ω (Nat.find h)).2 : ℕ∞) else ⊤

/-- Expected bit cost over the program's own coins. -/
noncomputable def expectedCost (E : EpochFamily) (N : ℕ) : ENNReal :=
  ∫⁻ ω, ((totalCost E N ω : ℕ∞) : ENNReal) ∂coinMeasure

/-! ## The L-function scale and the constant -/

/-- `Λ(N) = (log N)^{1/3} (log log N)^{2/3}`. -/
noncomputable def Λ (N : ℕ) : ℝ :=
  Real.log N ^ (1 / 3 : ℝ) * Real.log (Real.log N) ^ (2 / 3 : ℝ)

/-- The claimed r44 coefficient `c = 19431417 / 10^7` (paper Theorem 1, `\cBestExact`). -/
noncomputable def c44 : ℝ := 19431417 / 10 ^ 7

theorem c44_eq_cap : c44 = (Round44.cap : ℝ) := by
  unfold c44 Round44.cap; push_cast; ring

/-- The value of ledger row `i` as a real number. -/
noncomputable def rowVal (i : Fin Round44.charges.length) : ℝ := ((Round44.charges.get i : ℚ) : ℝ)

/-- Every r44 ledger row is at most the cap (from the kernel-checked `Round44.roundMaximum`). -/
theorem charges_le_cap : ∀ q ∈ Round44.charges, q ≤ Round44.cap :=
  (List.max?_eq_some_iff.mp Round44.roundMaximum.1).2

theorem rowVal_le_c44 (i : Fin Round44.charges.length) : rowVal i ≤ c44 := by
  rw [c44_eq_cap, rowVal]
  exact_mod_cast charges_le_cap _ (List.get_mem _ _)

/-- A list of naturals is the complete prime factorization of `N`, with multiplicities. -/
def IsFactorization (N : ℕ) (fs : List ℕ) : Prop :=
  fs.prod = N ∧ ∀ p ∈ fs, p.Prime

end Step3
