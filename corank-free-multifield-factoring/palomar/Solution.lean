/- SPDX-License-Identifier: Apache-2.0 AND MIT -/
/- OneNorm statement/interface adapted from Adam Brown's CompleteFactorisation20261216,
   Copyright (c) 2026 Adam Brown (MIT; see LICENSE-MIT); unconditional closure proof
   licensed under Apache-2.0 (see ../LICENSE and ../NOTICE). -/
module

public import FinalComposition
import all FinalComposition

@[expose] public section

noncomputable section

open BitTape MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace OneNorm

/-- A one marks each following data bit. -/
def tagged : BitXHeap.Word → BitXHeap.Word :=
  List.foldr (fun b rest => true :: b :: rest) []

/-- Zero in tag position ends one factor. -/
def emit (p : ℕ) : BitXHeap.Word :=
  tagged (BitXHeap.encode p.size p) ++ [false]

/-- Concatenate the codes of all factors, retaining multiplicity. -/
def write (ps : List ℕ) : BitXHeap.Word :=
  ps.flatMap emit

/-- Countably many coin outcomes. -/
abbrev Bits := ℕ → Bool

/-- One fair bit. -/
def coin : Measure Bool := bernoulliMeasure false true ⟨1/2, by constructor <;> norm_num⟩

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

/-- The product law of independent fair bits. -/
def law : Measure Bits := Measure.infinitePi (fun _ : ℕ => coin)

/-- The logarithmic scale in the subexponential bound. -/
def scale (N : ℕ) : ℝ :=
  (Real.log (N : ℝ)) ^ (1/3 : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (2/3 : ℝ)

/-- Composite numbers tending to infinity. -/
def compositeAtTop : Filter ℕ :=
  atTop ⊓ Filter.principal {N : ℕ | 1 < N ∧ ¬Nat.Prime N}

variable {A Q : Type}

/-- Input and output are the two Boolean ports. The other indices are work tapes. -/
def initial (q : Q) (N : ℕ) : State (Bool ⊕ A) Cell Q :=
  ⟨q, fun i => match i with
    | .inl false => load (bits (BitXHeap.encode N.size N))
    | .inl true => load []
    | .inr _ => load [], 0⟩

/-- The first halt occurs exactly at transition count t. -/
def first (M : Machine (Bool ⊕ A) Cell Q) (q : Q) (N : ℕ) (w : Stream) (t : ℕ) : Prop :=
  M.stop ((M.next w)^[t] (initial q N)).control = true ∧
    ∀ u < t, M.stop ((M.next w)^[u] (initial q N)).control = false

/-- The input is restored, the output decodes to the complete list of prime
factors and the work tapes are blank. No ordering of the list is required. -/
def answer (N : ℕ) (y : State (Bool ⊕ A) Cell Q) : Prop :=
  ∃ ps : List ℕ, ps.prod = N ∧ (∀ q ∈ ps, Nat.Prime q) ∧
    y.tapes (.inl false) = load (bits (BitXHeap.encode N.size N)) ∧
    y.tapes (.inl true) = load (bits (write ps)) ∧
    (∀ a, y.tapes (.inr a) = load []) ∧
    BitZOutput.decode (write ps) = some ps

private theorem tagged_eq (w : BitXHeap.Word) : tagged w = BitYBatch.tagged w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change true :: b :: tagged bs = true :: b :: BitYBatch.tagged bs
    rw [ih]

private theorem emit_eq (p : ℕ) : emit p = BitZOutput.emit p := by
  simp only [emit, BitZOutput.emit, tagged_eq]

private theorem write_eq (ps : List ℕ) : write ps = BitZOutput.write ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change emit p ++ write ps = BitZOutput.emit p ++ BitZOutput.write ps
    rw [emit_eq, ih]

private theorem law_eq : law = BitZFair.law := by
  change Measure.infinitePi (fun _ : ℕ => coin) = Measure.infinitePi (fun _ : ℕ => BitZFair.coin)
  congr 1

private theorem scale_eq : scale = UnconditionalChallenge.scale := rfl

private theorem compositeAtTop_eq : compositeAtTop = UnconditionalChallenge.compositeAtTop := rfl

private theorem initial_eq {A Q : Type} (q : Q) (N : ℕ) :
    initial (A := A) q N = UnconditionalChallenge.initial q N := rfl

private theorem first_eq {A Q : Type} (M : Machine (Bool ⊕ A) Cell Q) (q : Q) (N : ℕ)
    (w : Stream) (t : ℕ) : first M q N w t = UnconditionalChallenge.first M q N w t := rfl

private theorem answer_eq {A Q : Type} (N : ℕ) (y : State (Bool ⊕ A) Cell Q) :
    answer N y = UnconditionalChallenge.answer N y := by
  apply propext
  simp only [answer, UnconditionalChallenge.answer, write_eq]

/-- One finite machine works for every binary integer above one. Every halt
is correct and each fixed input halts almost surely. The two time clauses
determine elapsed time on every stream, including infinite runs. The same
machine attains the all-input, eventual and composite-input upper bounds. -/
theorem completeFactorisation :
    ∃ (A Q : Type) (q : Q) (M : Machine (Bool ⊕ A) Cell Q) (T : ℕ → Stream → ℝ≥0∞),
    let mean := fun N => ∫ w, (T N w).toReal ∂law
    let ratio := fun N => Real.log (max 1 (mean N)) / scale N
    let C := ((92 + 26 * Real.sqrt 13) / 27 : ℝ) ^ (1/3 : ℝ)
    Finite (Bool ⊕ A) ∧ Finite (Option Cell) ∧ Finite Q ∧
    (∀ N : ℕ, 1 < N →
      Measurable (T N) ∧
      (∫⁻ w, T N w ∂law) < ∞ ∧
      Integrable (fun w => (T N w).toReal) law ∧
      1 ≤ mean N ∧
      (∀ w t, first M q N w t → T N w = t ∧
        answer N ((M.next w)^[t] (initial q N))) ∧
      (∀ w, (¬ ∃ t, first M q N w t) → T N w = ∞) ∧
      (∀ᵐ w ∂law, ∃ t, first M q N w t ∧
        answer N ((M.next w)^[t] (initial q N)))) ∧
    limsup ratio atTop ≤ C ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, mean N ≤ Real.exp ((C + ε) * scale N)) ∧
    compositeAtTop.NeBot ∧ limsup ratio compositeAtTop ≤ C := by
  obtain ⟨A, Q, q, M, T, h⟩ := completeFactorisation_coppersmith_unconditional
  refine ⟨A, Q, q, M, T, ?_⟩
  simpa only [law_eq, scale_eq, compositeAtTop_eq, initial_eq, first_eq, answer_eq] using h

end OneNorm
