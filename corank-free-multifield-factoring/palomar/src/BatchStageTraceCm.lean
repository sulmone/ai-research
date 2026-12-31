module

public import BitTapeChoice
public import BitTapeDrawSubcall
public import BitTapeSweep
public import BitTapeFairCylinder
import all BitTapeChoice
import all BitTapeDrawSubcall
import all BitTapeSweep
import all BitTapeFairCylinder

public section

namespace BatchStageTraceCm

open BitTape

inductive Phase where
  | setup | cascade | auxiliary | sparse | reconstruction
  deriving DecidableEq

@[expose] instance : Fintype Phase :=
  ⟨{.setup, .cascade, .auxiliary, .sparse, .reconstruction}, by intro i; cases i <;> simp⟩

structure Stage (I : Type) where
  phase : Phase
  body : Draw.Block I
  passed : View I Cell → Bool

abbrev Tape (I : Type) := Phase ⊕ I

@[expose] def store {I : Type} (failed : Option Phase) (s : Store I Cell) : Store (Tape I) Cell
  | .inl phase => if failed = some phase then [.bit true] else []
  | .inr i => s i

private def workLink (I : Type) : Link I (Tape I) where
  toSlot i := some (.inr i)
  fromSlot | .inl _ => none | .inr i => some i
  forward := by intro i _ h; cases h; rfl
  backward := by rintro (_ | j) i h <;> cases h; rfl

private def tagLink (I : Type) [DecidableEq I] (phase : Phase) : Link Unit (Tape I) where
  toSlot _ := some (.inl phase)
  fromSlot i := if i = .inl phase then some () else none
  forward := by intro _ j h; cases h; simp
  backward := by intro j i h; split at h <;> cases h; simp_all

private def tagRule : Rule Unit Cell Bool
  | false, _ => (true, fun _ => .push (.bit true))
  | true, _ => (true, fun _ => .stay)

private theorem tagStops : Stopped tagRule true := fun _ => rfl

private def stamp {I : Type} [DecidableEq I] (phase : Phase) :=
  (tagLink I phase).call tagRule false true tagStops

private theorem stamp_exec {I : Type} [DecidableEq I] (phase : Phase) (s : Store I Cell) :
    (stamp phase).Exec (store none s) (store (some phase) s) 1 := by
  have one : Runs tagRule false (fun _ => []) true (fun _ => [.bit true]) 1 :=
    Runs.one rfl (fun _ => rfl)
  refine (tagLink I phase).invoke tagStops one (fun _ => rfl)
    (by intro _; simp [tagLink, Link.get, store]) ?_
  intro j untouched
  cases j with
  | inr _ => rfl
  | inl p =>
    have different : p ≠ phase := by
      intro equal
      subst p
      simp [tagLink] at untouched
    have reverse : phase ≠ p := Ne.symm different
    simp [store, reverse]

/-- Inspect each physical stage's flag. The first rejection stamps its own
phase tape and skips every later stage. -/
def run {I : Type} [Fintype I] [DecidableEq I] : List (Stage I) → Draw.Block (Tape I)
  | [] => (Sweep.program (fun _ => true)).draw
  | stage :: rest =>
    ((workLink I).drawSub stage.body).seq
      (Draw.Block.choose (fun view => stage.passed (fun i => view (.inr i)))
        (run rest) (stamp stage.phase).draw)

/-- A trace records the exact consumed prefix and the reached guard,
including the store at the first failed stage. -/
inductive Trace {I : Type} :
    List (Stage I) → Store I Cell → Stream → Store I Cell → List Bool → ℕ → Option Phase → Prop where
  | finished (m : Store I Cell) (w : Stream) : Trace [] m w m [] 1 none
  | rejected {stage : Stage I} {rest m s w coins work}
      (paid : stage.body.Exec m s coins work) (covers : Draw.Covers w 0 coins)
      (guard : stage.passed (peek s) = false) :
      Trace (stage :: rest) m w s coins (work + 1 + (1 + 2)) (some stage.phase)
  | passed {stage : Stage I} {rest m s t w coins tail work extra phase}
      (paid : stage.body.Exec m s coins work) (covers : Draw.Covers w 0 coins)
      (guard : stage.passed (peek s) = true)
      (after : Trace rest s (Fair.drop coins.length w) t tail extra phase) :
      Trace (stage :: rest) m w t (coins ++ tail) (work + 1 + (extra + 2)) phase

theorem Trace.covers {I : Type} {stages : List (Stage I)} {m s w coins work failure}
    (trace : Trace stages m w s coins work failure) : Draw.Covers w 0 coins := by
  induction trace with
  | finished => trivial
  | rejected _ covers _ => exact covers
  | passed _ covers _ _ ih =>
    exact Draw.covers_append.mpr ⟨covers, by
      simpa using (Fair.covers_drop _ _ _ _).mp ih⟩

theorem Trace.exec {I : Type} [Fintype I] [DecidableEq I] {stages : List (Stage I)}
    {m s w coins work failure} (trace : Trace stages m w s coins work failure) :
    (run stages).Exec (store none m) (store failure s) coins work := by
  induction trace with
  | finished m w =>
    have h := Sweep.exec (fun _ : Tape I => true) (store none m) 0 (by simp)
    change (Sweep.program (fun _ : Tape I => true)).Exec (store none m) (store none m) 1 at h
    exact h.draw
  | @rejected stage rest m s w coins work paid covers guard =>
    have first := (workLink I).drawRun paid (m := store none m) (s := store none s)
      (fun _ => rfl) (fun _ => rfl)
      (by
      intro j h
      cases j with
      | inl _ => rfl
      | inr _ => cases h)
    have failure := Draw.Block.choose_no
      (cond := fun view => stage.passed (fun i => view (.inr i))) (P := run rest)
      (by exact guard) (stamp_exec stage.phase s).draw
    simpa only [run, List.append_nil] using first.seq failure
  | @passed stage rest m s t w coins tail work extra phase paid covers guard after ih =>
    have first := (workLink I).drawRun paid (m := store none m) (s := store none s)
      (fun _ => rfl) (fun _ => rfl)
      (by
      intro j h
      cases j with
      | inl _ => rfl
      | inr _ => cases h)
    have next := Draw.Block.choose_yes
      (cond := fun view => stage.passed (fun i => view (.inr i))) (D := (stamp stage.phase).draw)
      (by exact guard) ih
    exact first.seq next

theorem Trace.last_passed {I : Type} (before : List (Stage I)) (last : Stage I)
    {m s w coins work} (trace : Trace (before ++ [last]) m w s coins work none) :
    last.passed (peek s) = true := by
  induction before generalizing m w coins work with
  | nil =>
    cases trace with
    | passed _ _ guard tail =>
      cases tail
      exact guard
  | cons head rest ih =>
    cases trace with
    | passed _ _ _ tail => exact ih tail

end BatchStageTraceCm

#print axioms BatchStageTraceCm.Trace.exec
#print axioms BatchStageTraceCm.Trace.last_passed
