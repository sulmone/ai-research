/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DeterministicBandCandidateCm

public section

/-! Census one physical rank and retain its rational report. The
algebraic test can use this same rational carrier across the group. -/
noncomputable section
namespace BandRationalCarrierCm

open BitTape BitXCode BitYCost
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open TreeIO (state)
open BandCandidateCm (retainedValue splitJobs metadata)

set_option maxRecDepth 29000
set_option maxHeartbeats 4900000

private def extract : T :=
  .pair ((T.arg.fst.fst).mk (.literal (.bit true))) .nil

private def finishBody : T :=
  let answer := T.arg.fst
  let label := T.arg.snd.snd
  .branch answer.fst (.literal (.pair .nil (.bit false)))
    ((label.mk answer.snd).mk (.literal (.bit false)))

private def finish : T := .pair finishBody .nil

def screen := Suspend.step extract finish BandParentCm.block

def block (entry : T) (bulk : Bool) :=
  (DeterministicBandCandidateCm.prepare entry bulk).draw.seq (screen.again .second)

@[expose] def carrier (labelData : T) (rat : Report) := T.pair labelData (ScreenReport.output rat)

private theorem extracted (rat alg labelData : T) :
    Call extract (.pair (.pair rat alg) labelData) (.pair rat (.bit true)) 8 :=
  Call.body ((Within.arg.left.left.mk Within.literal).mono (by decide))

private theorem finalized (rat alg labelData : T) (report : Report) (accepted : Bool) :
    Call finish (.pair (BandCandidateArchiveCm.reply accepted report) (.pair (.pair rat alg) labelData))
      (.pair (if accepted then carrier labelData report else .nil) (.bit false)) 20 := by
  apply Call.body
  let ρ := TreeIO.frame finishBody (.pair (BandCandidateArchiveCm.reply accepted report) (.pair (.pair rat alg) labelData)) .nil
  have x : Within .arg ρ (.pair (BandCandidateArchiveCm.reply accepted report) (.pair (.pair rat alg) labelData)) 2 :=
    Within.arg
  cases accepted
  · exact (x.left.left.no Within.literal).mono (by decide)
  · exact (x.left.left.yes ((x.right.right.mk x.left.right).mk Within.literal)).mono (by decide)

theorem reached {N : ℕ} {entry ctx : T} {R : Request N} {limit field i reportWork : ℕ}
    {coins : List Bool} {report : Report} {accepted : Bool} (bulk : Bool)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit) (rank : i.size≤BitYSource.Rank.width R.s)
    (got : Trial.got R i=true)
    (run : BandParentCm.block.Exec (state (splitJobs bulk R (R.job i).v).left true)
      (state (BandCandidateArchiveCm.reply accepted report) false) coins reportWork) :
    ∃ cost, (block entry bulk).Exec (state (Trial.drawn (.pair (num field) ctx) R i) true)
      (state (if accepted then carrier (metadata bulk field R i) report else .nil) false) coins cost := by
  have mounted := DeterministicBandCandidateCm.mounted bulk ready rank
  simp only [retainedValue,got,ite_true] at mounted
  let jobs := splitJobs bulk R (R.job i).v
  let labelData := metadata bulk field R i
  have shaped : T.pair jobs.left jobs.right = jobs := by
    simp only [jobs,splitJobs]
    rfl
  have selected := Suspend.go (extracted jobs.left jobs.right labelData) run
    (finalized jobs.left jobs.right labelData report accepted)
  rw [shaped] at selected
  exact ⟨_,by simpa only [block,screen,labelData,List.nil_append] using mounted.draw.seq (Suspend.once selected)⟩

theorem padding {N : ℕ} {entry ctx : T} {R : Request N} {limit field i : ℕ}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size≤BitYSource.Rank.width R.s) (bad : Trial.got R i=false) :
    (block entry bulk).Exec (state (Trial.drawn (.pair (num field) ctx) R i) true) (state .nil false) []
      (DeterministicBandCandidateCm.price entry ctx bulk R i field limit+1+1) := by
  have mounted := DeterministicBandCandidateCm.mounted bulk ready rank
  simp only [retainedValue,bad,Bool.false_eq_true,ite_false] at mounted
  simpa only [block,List.nil_append] using mounted.draw.seq (Suspend.bypass (P:=screen) (y:=.nil))

end BandRationalCarrierCm

#print axioms BandRationalCarrierCm.reached
