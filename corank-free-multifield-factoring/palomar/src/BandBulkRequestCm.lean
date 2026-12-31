/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandShellRequestsCm
public import BandCandidateReportsCm

public section

/-! Read one field-tagged shell address. Its prime and slope retarget
the existing bulk strip. The decoder checks the saved field identity
before entering the original Pass-1 candidate and report routine. -/
noncomputable section
namespace BandBulkRequestCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYSource.Rank (Request)
open BandShellRequestsCm (Label)

variable {N : ℕ}

@[expose] noncomputable def retarget (R : Request N) (label : Label) : Request N :=
  { R with
    s := { R.s with q := label.prime, slope := label.slope }
    params := { R.params with p := label.prime } }

theorem targets (R : Request N) (label : Label) :
    (retarget R label).s.q = label.prime ∧ (retarget R label).s.slope = label.slope ∧
      (retarget R label).params.p = label.prime ∧ (retarget R label).F = R.F :=
  ⟨rfl, rfl, rfl, rfl⟩

@[expose] noncomputable def input (field : ℕ) (ctx : T) (R : Request N) (label : Label) : T :=
  .pair (Trial.request (.pair (num field) ctx) R) label.tree

@[expose] noncomputable def ready (field : ℕ) (ctx : T) (R : Request N) (label : Label) : T :=
  if field = label.field then Trial.request (.pair (num field) ctx) (retarget R label) else .nil

private noncomputable def body : T :=
  let template := T.arg.fst
  let label := T.arg.snd
  let matched := T.app (.app eqCode template.fst.fst) label.fst
  let strip := template.snd.fst
  let degree := template.snd.snd.fst
  let params := template.snd.snd.snd
  let prime := label.snd.fst
  let slope := label.snd.snd
  let newStrip := T.mk prime (.mk strip.snd.fst (.mk strip.snd.snd.fst
    (.mk strip.snd.snd.snd.fst (.mk strip.snd.snd.snd.snd.fst slope))))
  let newParams := T.mk params.fst (.mk prime params.snd.snd)
  let job := T.mk template.fst (.mk newStrip (.mk degree newParams))
  .branch matched (.literal (.pair .nil (.bit false))) (.mk job (.literal (.bit true)))

private noncomputable def program := T.pair body .nil

@[expose] def visits (field : ℕ) (label : Label) := 76 * min field.size label.field.size + 500

private theorem decode_run (field : ℕ) (ctx : T) (R : Request N) (label : Label) :
    Call program (input field ctx R label)
      (.pair (ready field ctx R label) (.bit (decide (field = label.field)))) (visits field label) := by
  apply Call.body
  let env := TreeIO.frame body (input field ctx R label) .nil
  have a : Within .arg env (input field ctx R label) 2 := Within.arg
  have test := BitYPre.eq_apply a.left.left.left a.right.left
  by_cases good : field = label.field
  · rw [decide_eq_true good] at test
    simp only [ready, ite_eq_left good, decide_eq_true good]
    let p := a.right.right.left
    let s := a.right.right.right
    let strip := a.left.right.left
    let params := a.left.right.right.right
    have newStrip := p.mk (strip.right.left.mk (strip.right.right.left.mk
      (strip.right.right.right.left.mk (strip.right.right.right.right.left.mk s))))
    have newParams := params.left.mk (p.mk params.right.right)
    have job := a.left.left.mk (newStrip.mk (a.left.right.right.left.mk newParams))
    exact (test.yes (job.mk Within.literal)).mono (j := visits field label) (by unfold visits; omega)
  · rw [decide_eq_false good] at test
    simp only [ready, good, ite_false, decide_false]
    exact (test.no Within.literal).mono (j := visits field label) (by unfold visits; omega)

noncomputable def prepare := TreeIO.body program

noncomputable def prepareFee (field : ℕ) (ctx : T) (R : Request N) (label : Label) :=
  TreeIO.bill program (input field ctx R label) (ready field ctx R label)
    (decide (field = label.field)) (visits field label)

theorem decoded (field : ℕ) (ctx : T) (R : Request N) (label : Label) :
    prepare.Exec (state (input field ctx R label) true)
      (state (ready field ctx R label) (decide (field = label.field)))
      (prepareFee field ctx R label) := TreeIO.one (decode_run field ctx R label)

noncomputable def block (entry : T) : Draw.Block Pair.Port :=
  prepare.draw.seq ((BandCandidateArchiveCm.block entry true).again .second)

theorem wrong_field (entry : T) (field : ℕ) (ctx : T) (R : Request N) (label : Label)
    (different : field ≠ label.field) :
    (block entry).Exec (state (input field ctx R label) true) (state .nil false) []
      (prepareFee field ctx R label + 1 + 1) := by
  have stage := (decoded field ctx R label).draw
  simp only [ready, different, ite_false, decide_false] at stage
  exact stage.seq (Suspend.bypass (P := BandCandidateArchiveCm.block entry true) (y := .nil))

/-- The exact queued label determines the rational strip and the
modular-root check for the caller's reached bulk archive run. -/
theorem dispatch {entry : T} {field : ℕ} {ctx out : T} {R : Request N} {label : Label}
    {coins : List Bool} {work : ℕ} (matched : field = label.field)
    (ran : (BandCandidateArchiveCm.block entry true).Exec
      (state (Trial.request (.pair (num field) ctx) (retarget R label)) true) (state out false) coins work) :
    (block entry).Exec (state (input field ctx R label) true) (state out false) coins
      (prepareFee field ctx R label + 1 + (work + 2 + 1)) := by
  subst field
  have stage := (decoded label.field ctx R label).draw
  simp only [ready, decide_true] at stage
  simpa only [block, List.nil_append] using stage.seq (Suspend.once ran)

theorem emitted_target (r : BandShellRequestsCm.Request) (R : Request N) {label : Label}
    (mem : label ∈ BandShellRequestsCm.labels r) :
    ∃ p ∈ BandShellRequestsCm.selected r,
      label.field = r.archive.field ∧ (retarget R label).s.q = p ∧
      (retarget R label).s.slope = (BandShellRequestsCm.address r p).slope := by
  obtain ⟨p, h, rfl⟩ := BandShellRequestsCm.emitted r mem
  exact ⟨p, h, rfl, rfl, rfl⟩

/-- The source's admitted shell root is reused in the bulk strip.
Any occupied bulk point at that same slope meets the numerical
marked-root and divisibility checks. -/
theorem issued_bulk_guard (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (r : BandShellRequestsCm.Request) (R : Request N) (threshold p : ℕ)
    (reported : BitPrivatePointInput.acceptTest threshold (FieldIncidences.norm R.F r.archive.point)
      r.archive.algebraic.factors = true)
    (selected : p ∈ BandShellRequestsCm.selected r) (sourceUnit : r.archive.point.2.Coprime p)
    (s : ZMod p) (representative : s.val = (BandShellRequestsCm.address r p).slope)
    (v : ℕ × ℕ)
    (inside : v ∈ FifthChildRationalPopulation.rawBox p R.s.M R.s.V R.s.Q R.s.r s) :
    let target := retarget R (BandShellRequestsCm.address r p)
    (BandCandidateReportsCm.anchorJob target v).matched = true ∧
      (BandCandidateReportsCm.anchorJob target v).job.valid = true := by
  obtain ⟨prime, _, _, root⟩ := BandShellRequestsCm.admitted rh grh R.F r reported selected sourceUnit
  exact BandCandidateReportsCm.bulk_parent _ s representative prime inside root

end BandBulkRequestCm

#print axioms BandBulkRequestCm.decoded
#print axioms BandBulkRequestCm.wrong_field
#print axioms BandBulkRequestCm.dispatch
#print axioms BandBulkRequestCm.issued_bulk_guard
