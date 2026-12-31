/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ConfigurablePrivateScreensCm
public import BitTapeFairPrefix
import all BitTapeFairPrefix

@[expose] public section

/-! The ten-screen controller follows one finite fair reader. Each
reached composite report consumes a prefix before the next residual is
screened. The resulting acceptance event is a finite cylinder event. -/
noncomputable section
namespace ConfigurablePrivateScreenReaderCm

open BitTape
open FairStoppedSuffix (Reader)
open SmallFactorStreamedTrials (read_bind thenRead)
open MainPrivateScreenReports (State)
open ConfigurablePrivateScreensCm (Window advance scan block packet answer Charged)

set_option autoImplicit false

variable {a : ℕ}

def reportReader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (j : Window) (s : State a) : Reader (SmallPart.Tree s.remaining) :=
  ReachedFastGateDraft.combinedReader rh grh NativeLiteralPrimeTest.test N N.size
    j.base j.target N.size s.remaining s.remaining_pos

theorem report_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N : ℕ) (j : Window) (s : State a) :
    (reportReader rh grh N j s).read =
      ScreenReport.readGate rh grh true (j.job N s.remaining) s.remaining_pos :=
  BitScreenArithmeticGate.combined_agrees rh grh NativeLiteralPrimeTest.test N N.size
    j.base j.target N.size s.remaining s.remaining_pos

def reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ) :
    List Window → State a → Reader (Option (State a))
  | [], s => .done (if s.remaining = 1 then some s else none)
  | j :: rest, s => (reportReader rh grh N j s).bind fun report =>
      let next := advance s j.target report
      if j.passed next then reader rh grh N rest next else .done none

theorem scan_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ)
    (windows : List Window) (s : State a) :
    (reader rh grh N windows s).read = scan rh grh N windows s := by
  induction windows generalizing s with
  | nil => rfl
  | cons j rest ih =>
    rw [reader, read_bind, report_eq, scan]
    congr 1
    funext report
    dsimp only
    split
    · exact ih _
    · rfl

private theorem complete {α : Type} (t : Reader α) (coins : List Bool) (fit : t.depth ≤ coins.length) :
    ∃ returned tail, t.read coins = some (returned, tail) := by
  induction t generalizing coins with
  | done a => exact ⟨a, coins, rfl⟩
  | draw left right ihLeft ihRight =>
    cases coins with
    | nil =>
      change max left.depth right.depth + 1 ≤ 0 at fit
      omega
    | cons b tail =>
      change max left.depth right.depth + 1 ≤ tail.length + 1 at fit
      have ll := (le_max_left _ _).trans (Nat.le_of_succ_le_succ fit)
      have rr := (le_max_right _ _).trans (Nat.le_of_succ_le_succ fit)
      cases b
      · exact ihLeft tail ll
      · exact ihRight tail rr

def accepted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ)
    (windows : Fin 10 → Window) (s : State a) : Set Stream :=
  {w | let t := reader rh grh N (List.ofFn windows) s
       ∃ out tail, t.read (List.ofFn (BitZFair.cut t.depth w)) = some (some out, tail)}

theorem accepted_measurable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ)
    (windows : Fin 10 → Window) (s : State a) :
    MeasurableSet (accepted rh grh N windows s) := by
  let t := reader rh grh N (List.ofFn windows) s
  have exactCut : Fair.Determined t.depth (accepted rh grh N windows s) := by
    intro w v same hit
    obtain ⟨out, tail, read⟩ := hit
    have cut : BitZFair.cut t.depth w = BitZFair.cut t.depth v := by
      funext i
      exact same i.val i.isLt
    exact ⟨out, tail, cut ▸ read⟩
  exact exactCut.measurable

/-- Run the real ten-screen tape on its reached fair prefix, with the
acceptance event read at the exact final physical reply. -/
theorem stream_exec (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N : ℕ)
    (windows : Fin 10 → Window) (s : State a) (fit : a ≤ N) (w : Stream) :
    ∃ (used : List Bool) (out : Option (State a)) (work : ℕ), block.Exec (TreeIO.state (packet N s (List.ofFn windows)) true)
      (TreeIO.state (answer out) false) used (work + 1) ∧
      Draw.Covers w 0 used ∧ (out.isSome = true ↔ w ∈ accepted rh grh N windows s) := by
  let t := reader rh grh N (List.ofFn windows) s
  let coins := List.ofFn (BitZFair.cut t.depth w)
  obtain ⟨out, tail, read⟩ := complete t coins (by simp [coins])
  have logical : scan rh grh N (List.ofFn windows) s coins = some (out, tail) := by
    simpa only [t, scan_eq] using read
  obtain ⟨used, work, split, ran, _⟩ := ConfigurablePrivateScreensCm.ten_exec windows s fit logical
  have coverage : Draw.Covers w 0 coins := by
    change Draw.Covers w 0 (List.ofFn (BitZFair.cut t.depth w))
    rw [Fair.covers_ofFn]
    congr 1
    funext i
    simp [Fair.drop]
  have exactPrefix : Draw.Covers w 0 (used ++ tail) := split ▸ coverage
  refine ⟨used, out, work, ran, (Draw.covers_append.mp exactPrefix).1, ?_⟩
  constructor
  · intro success
    cases out with
    | none => cases success
    | some a => exact ⟨a, tail, read⟩
  · rintro ⟨result, rest, hit⟩
    have same : out = some result := congrArg Prod.fst (Option.some.inj (read.symm.trans hit))
    simp [same]

end ConfigurablePrivateScreenReaderCm

#print axioms ConfigurablePrivateScreenReaderCm.scan_eq
#print axioms ConfigurablePrivateScreenReaderCm.stream_exec
