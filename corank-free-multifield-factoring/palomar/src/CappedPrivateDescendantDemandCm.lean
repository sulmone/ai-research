/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CappedPrivateDescendantBatchCm
public import BandLowerDependenciesCm

public section

/-! Open the descendant receipts as the first band's numbered
Survey requests. Receipt ordinals match the capped private rows. -/
noncomputable section
namespace CappedPrivateDescendantDemandCm

open BitTape BitXCode BitYCost
open BitTape.Packing
open TreeIO (width tape)
open MainInternalChildLoop (Outcome)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (Trial)

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1700000

variable {N : ℕ}

abbrev Record (N : ℕ) := ℕ × Outcome N Records

@[expose] def frame (lo hi : ℕ) (r : Record N) : T :=
  PrivateDescendantTagsCm.output lo hi r.1 r.2

@[expose] def requests (lo hi : ℕ) (rows : List (Record N)) : List (List ℕ) :=
  rows.map (fun r => PrivateDescendantTagsCm.keys lo hi r.2)

/-- The actual output frames retain the same ordinals that identified
their inputs on the capped private prefix. -/
theorem recorded {field ctx : T} {lo hi Q r C W : ℕ} {src : Trial N}
    {i : ℕ} {rows : List (CappedPrivateDescendantSlotCm.Row N)} {receipts : List T}
    {coins tail : List Bool} {work : ℕ}
    (trace : CappedPrivateDescendantWalkCm.Trace field ctx lo hi Q r C W src i rows receipts coins tail work) :
    ∃ tagged : List (Record N),
      receipts = tagged.map (frame lo hi) ∧ tagged.map Prod.fst = List.range' i rows.length := by
  induction trace with
  | done => exact ⟨[], rfl, rfl⟩
  | @next i row rest receipts coins middle tail o later fits reached next ih =>
    obtain ⟨tags, printed, numbered⟩ := ih
    refine ⟨(i, CappedPrivateDescendantSlotCm.result Q r row o) :: tags, ?_, ?_⟩
    · simp only [List.map_cons, ← printed]
      rfl
    · simp only [List.map_cons, numbered, List.length_cons, List.range'_succ]

private def project : T := .pair T.arg.snd.snd .nil

private theorem project_run (lo hi : ℕ) (r : Record N) :
    Call project (.pair .nil (frame lo hi r))
      (BitYPrivate.listTree num (PrivateDescendantTagsCm.keys lo hi r.2)) 10 := by
  apply Call.body
  exact Within.arg.right.right.mono (show _ ≤ 10 by decide)

def survey := Wire.walk (Survey.solver project).code

@[expose] def info (lo hi : ℕ) (rows : List (Record N)) : Survey.Before.Info :=
  ⟨rows.length, Survey.largest (requests lo hi rows), .nil⟩

def price (limit : ℕ) (rows : List (Record N)) :=
  Walk.price (Survey.solver project).code ((Survey.solver project).fee (Survey.cap limit)) rows.length

/-- Read the ordered receipt frames and write the binary Survey
requests used by the first band. Empty rows keep their positions. -/
theorem run (lo hi : ℕ) (rows : List (Record N)) (limit : ℕ)
    (room : 10 ≤ limit) (count : rows.length.size ≤ limit)
    (fits : ∀ r ∈ rows, width (frame lo hi r) ≤ limit ∧ Survey.wr (PrivateDescendantTagsCm.keys lo hi r.2) ≤ limit) :
    survey.Exec
      (Once.bank (tape (Survey.state .nil 0 0)) (batch (frame lo hi) rows))
      (Once.bank (tape (info lo hi rows).h) (Survey.records (requests lo hi rows) 0)) (price limit rows) := by
  have start : width (.nil : T) ≤ limit := (show width (.nil : T) ≤ 10 by decide).trans room
  have run := Survey.run (p := project) (ctx := .nil) (M := limit) (i := 0) (d := 0)
    (frame lo hi) (fun r : Record N => PrivateDescendantTagsCm.keys lo hi r.2) rows
    start (by simpa only [Nat.zero_add] using count) (Nat.zero_le _)
    (fun r hr => ⟨(fits r hr).1, (fits r hr).2, 10, room, project_run lo hi r⟩)
  rw [Nat.zero_add, Nat.zero_max] at run
  exact Wire.walk_run run

end CappedPrivateDescendantDemandCm

#print axioms CappedPrivateDescendantDemandCm.recorded
#print axioms CappedPrivateDescendantDemandCm.run
