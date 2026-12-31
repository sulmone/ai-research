module

public import Wave3GSetupLossCm
public import Wave3GAuxOneSlotAndProbeCm
public import CofinalPrivateOversampleAdmissionCm

@[expose] public section

noncomputable section
namespace Wave3GConcretePhaseChronologyCm

set_option autoImplicit false

open FairStoppedSuffix FairStoppedSuffix.Reader
open CofinalIdealWinningFloorCm (readEvent)

/-! ### 1. Depth of a bind -/

theorem reader_depth_bind {α β : Type*} (s : FairStoppedSuffix.Reader α)
    (f : α → FairStoppedSuffix.Reader β) (k : ℕ)
    (hf : ∀ a, (f a).depth ≤ k) :
    (s.bind f).depth ≤ s.depth + k := by
  induction s with
  | done a =>
    simp only [Reader.bind, Reader.depth]
    have := hf a
    omega
  | draw l r ihl ihr =>
    simp only [Reader.bind, Reader.depth]
    have hl := ihl
    have hr := ihr
    omega

/-! ### 2. Depth of a bind into `done` -/

theorem reader_depth_bind_done {α β : Type*} (s : FairStoppedSuffix.Reader α)
    (g : α → β) :
    (s.bind fun a => .done (g a)).depth = s.depth := by
  induction s with
  | done a => rfl
  | draw l r ihl ihr =>
    simp only [Reader.bind, Reader.depth, ihl, ihr]

/-! ### 3. Read of a bind -/

theorem reader_read_bind_iff {α β : Type*} (s : FairStoppedSuffix.Reader α)
    (f : α → FairStoppedSuffix.Reader β) (bits : List Bool) (b : β)
    (tail : List Bool) :
    (s.bind f).read bits = some (b, tail) ↔
      ∃ a mid, s.read bits = some (a, mid) ∧ (f a).read mid = some (b, tail) := by
  induction s generalizing bits with
  | done a =>
    simp only [Reader.bind, Reader.read]
    constructor
    · intro h
      exact ⟨a, bits, rfl, h⟩
    · rintro ⟨a', mid, h1, h2⟩
      simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact h2
  | draw l r ihl ihr =>
    cases bits with
    | nil =>
      simp [Reader.bind, Reader.read]
    | cons bit rest =>
      cases bit with
      | false =>
        simp only [Reader.bind, Reader.read]
        exact ihl rest
      | true =>
        simp only [Reader.bind, Reader.read]
        exact ihr rest

/-! ### 4. Read-event composition -/

theorem readEvent_bind_done {α β : Type*} (s : FairStoppedSuffix.Reader α)
    (step : α → FairStoppedSuffix.Reader β)
    (admitA : α → Prop) (badB : α → β → Prop)
    (bits : List Bool) :
    readEvent (s.bind fun a => (step a).bind fun b => .done (admitA a ∧ badB a b))
      (fun p => p) bits ↔
      ∃ a mid b rest, s.read bits = some (a, mid) ∧
        (step a).read mid = some (b, rest) ∧ admitA a ∧ badB a b := by
  unfold readEvent
  constructor
  · rintro ⟨p, tail, hread, hp⟩
    rw [reader_read_bind_iff] at hread
    obtain ⟨a, mid, hs, hstep⟩ := hread
    rw [reader_read_bind_iff] at hstep
    obtain ⟨b, rest, hb, hdone⟩ := hstep
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
    obtain ⟨rfl, rfl⟩ := hdone
    exact ⟨a, mid, b, rest, hs, hb, hp.1, hp.2⟩
  · rintro ⟨a, mid, b, rest, hs, hb, ha, hbad⟩
    refine ⟨admitA a ∧ badB a b, rest, ?_, ⟨ha, hbad⟩⟩
    rw [reader_read_bind_iff]
    refine ⟨a, mid, hs, ?_⟩
    rw [reader_read_bind_iff]
    exact ⟨b, rest, hb, rfl⟩

end Wave3GConcretePhaseChronologyCm
