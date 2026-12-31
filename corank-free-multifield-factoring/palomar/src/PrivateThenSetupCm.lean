/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OriginalScheduledPrivateCm
public import PrivateEarlyDispatchCm
public import ExactPlannedCompactSetupCm
public import ExpandedRadixRecoveryCm

public section

/-! Collect private rows before the shared-address and field draw.
Both stages read the same plan index on the original Compact tapes. -/
noncomputable section
namespace PrivateThenSetupCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query)
open FreshSetupBootCm (Knobs)
open ExpandedRadixRecoveryCm (drawSub overlay overlay_at)

set_option maxRecDepth 29500
set_option maxHeartbeats 4900000

abbrev Private := PlannedPrivateEntryCm.Tape
abbrev Setup := PlannedCompactSetupCm.Tape
abbrev Tape := Private ⊕ Setup

@[expose] def withPrivate (q : Query) (K : Knobs) (a b : ℕ) (positive : 0 < b)
    (bounded : a ≤ 3*b) (next : T) : ProbePlanNumbersCm.Query :=
  ⟨q.N, q.positive, K, a, b, positive, bounded, .pair (PrivatePlanInputCm.rates q) next⟩

@[expose] def probeCutoff (a b : ℕ) := T.pair (num a) (num b)

theorem plan_agrees (q : Query) (K : Knobs) (a b : ℕ) (positive : 0 < b)
    (bounded : a ≤ 3*b) (next : T) :
    PlannedCompactSetupCm.schedulePlan (withPrivate q K a b positive bounded next) =
      PlannedPrivateEntryCm.plan q K.tail (probeCutoff a b) next := by rfl

@[expose] def setupPort : Setup → Tape
  | .inl (.inl (.inl i)) => .inl (PlannedPrivateEntryCm.compactPort i)
  | i => .inr i

@[expose] def privateLink : Link Private Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

@[expose] def setupLink : Link Setup Tape where
  toSlot i := some (setupPort i)
  fromSlot
    | .inl (.inl (.inr i)) => some (.inl (.inl (.inl i)))
    | .inl _ | .inr (.inl (.inl (.inl _))) => none
    | .inr i => some i
  forward := by rintro (((_ | _) | _) | _) j h <;> cases h <;> rfl
  backward := by rintro (((_ | _) | _) | (((_ | _) | _) | _)) i h <;> cases h <;> rfl

@[expose] def bank (p : Store Private Cell) (s : Store Setup Cell) : Store Tape Cell := Sum.elim p s

@[expose] def input (N k : ℕ) : Store Tape Cell :=
  bank (OriginalScheduledPrivateCm.blank (BoundedBatchCm.input N k)) (fun _ => [])

@[expose] def ready (view : View Tape Cell) : Bool :=
  let p := fun i => view (.inl i)
  !PrivateEarlyDispatchCm.found p && NumericPrivateEntryCm.completed p

private def idle := (Order.Control.one (fun (_ : View Private Cell) _ => .stay)).draw

def front := privateLink.drawSub PlannedPrivateEntryCm.block
@[expose] def opening (stage : Draw.Block Setup) := setupLink.drawSub stage
def failed := privateLink.drawSub (PrivateEarlyDispatchCm.finish idle)
def block (stage : Draw.Block Setup) := front.seq (Draw.Block.choose ready (opening stage) failed)

def mainBlock := block PlannedCompactSetupCm.block
def auxiliaryBlock := block ExactPlannedCompactSetupCm.block

theorem setup_input (q : ProbePlanNumbersCm.Query) (padding : ℕ)
    (p : Store Private Cell)
    (original : ∀ i, p (PlannedPrivateEntryCm.compactPort i) =
      BoundedBatchCm.input q.N (PlannedCompactSetupCm.index q padding) i) :
    ∀ i, PlannedCompactSetupCm.begin q padding i = bank p (fun _ => []) (setupPort i) := by
  rintro (((i | fieldState) | mid) | (saved | extra))
  · exact (original i).symm
  · rcases fieldState with (_ | (_ | probeSide))
    · rfl
    · rfl
    · cases probeSide <;> rfl
  · cases mid <;> rfl
  · cases saved; rfl
  · cases extra <;> rfl

theorem continued (stage : Draw.Block Setup) (q : Query) (K : Knobs) (a b : ℕ) (positive : 0 < b)
    (bounded : a ≤ 3*b) (rest : T) (padding : ℕ)
    {p : Store Private Cell} {s : Store Setup Cell}
    {w : Stream} {privateBits setupBits : List Bool} {privateWork setupWork : ℕ}
    (collect : PlannedPrivateEntryCm.block.Exec
      (PlannedPrivateEntryCm.start q K.tail (probeCutoff a b) rest padding) p privateBits privateWork)
    (ordinary : PrivateEarlyDispatchCm.found (peek p) = false)
    (complete : NumericPrivateEntryCm.completed (peek p) = true)
    (original : ∀ i, p (PlannedPrivateEntryCm.compactPort i) =
      BoundedBatchCm.input q.N
        (PlannedCompactSetupCm.index (withPrivate q K a b positive bounded rest) padding) i)
    (openFields : stage.Exec
      (PlannedCompactSetupCm.begin (withPrivate q K a b positive bounded rest) padding) s setupBits setupWork)
    (first : Draw.Covers w 0 privateBits)
    (second : Draw.Covers (Fair.drop privateBits.length w) 0 setupBits) :
    let config := withPrivate q K a b positive bounded rest
    let base := bank p (fun _ => [])
    (block stage).Exec (input q.N (PlannedCompactSetupCm.index config padding))
      (overlay setupLink base s) (privateBits ++ setupBits) (privateWork + 1 + (setupWork + 2)) ∧
    Draw.Covers w 0 (privateBits ++ setupBits) ∧
    ∀ i, overlay setupLink base s (setupPort i) = s i := by
  intro config base
  have entered : PlannedPrivateEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (BoundedBatchCm.input q.N (PlannedCompactSetupCm.index config padding)))
      p privateBits privateWork := by
    simpa only [OriginalScheduledPrivateCm.original, config, PlannedCompactSetupCm.index, plan_agrees] using collect
  have left := privateLink.drawRun entered
    (m := input q.N (PlannedCompactSetupCm.index config padding)) (s := base)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have right := drawSub setupLink setupPort (fun _ => rfl) (m := base) openFields
    (setup_input config padding p original)
  have branch : ready (peek base) = true := by
    change !PrivateEarlyDispatchCm.found (peek p) && NumericPrivateEntryCm.completed (peek p) = true
    rw [ordinary, complete]
    rfl
  have fresh : Draw.Covers w privateBits.length setupBits := by
    simpa only [Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp second)
  exact ⟨left.seq (Draw.Block.choose_yes (D := failed) (cond := ready) branch right),
    Draw.covers_append.mpr ⟨first, by simpa only [Nat.zero_add] using fresh⟩,
    fun i => overlay_at setupLink base s (i := i) rfl⟩

end PrivateThenSetupCm

#print axioms PrivateThenSetupCm.continued
