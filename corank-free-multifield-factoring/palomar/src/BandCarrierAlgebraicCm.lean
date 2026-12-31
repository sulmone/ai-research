/- SPDX-License-Identifier: Apache-2.0 -/
module

public import DeterministicBandCandidateCm

public section

/-! Reuse a paid rational report at a known carrier point. Run only
the full algebraic screen on the reached resident field. -/
noncomputable section
namespace BandCarrierAlgebraicCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open BandCandidateCm (splitJobs retainedValue metadata)

set_option maxRecDepth 29500
set_option maxHeartbeats 4700000

private def openRank : T := .pair (T.arg.fst.mk (.literal (.bit true))) .nil

private def keepRankBody : T :=
  let made := T.arg.fst
  let rational := T.arg.snd.snd
  let next := made.fst.snd.mk (made.snd.mk rational)
  .branch made (.literal (.pair .nil (.bit false))) (next.mk (.literal (.bit true)))

private def keepRank : T := .pair keepRankBody .nil

private def openAlg : T := .pair (T.arg.fst.mk (.literal (.bit true))) .nil

private def finishBody : T :=
  let report := T.arg.fst
  let old := T.arg.snd.snd
  let output := old.fst.mk (old.snd.fst.mk report.snd.fst)
  .branch report.fst (.literal (.pair .nil (.bit false))) (output.mk (.literal (.bit false)))

private def finish : T := .pair finishBody .nil

def prepare (entry : T) :=
  Suspend.step openRank keepRank ((DeterministicBandCandidateCm.prepare entry false).seq (Block.clear .second)).draw

def screen := Suspend.step openAlg finish BandScreenCm.block

def block (entry : T) := (prepare entry).seq (screen.again .second)

@[expose] def input {N : ℕ} (field : ℕ) (ctx : T) (R : Request N) (i : ℕ) (rat : Report) : T :=
  .pair (Trial.drawn (.pair (num field) ctx) R i) (ScreenReport.output rat)

private theorem opener (a b : T) : Call openRank (.pair a b) (.pair a (.bit true)) 5 :=
  Call.body ((Within.arg.left.mk Within.literal).mono (by decide))

private theorem preserved (a b labelData rational drawn : T) :
    Call keepRank (.pair (.pair (.pair a b) labelData) (.pair drawn rational))
      (.pair (.pair b (.pair labelData rational)) (.bit true)) 25 := by
  apply Call.body
  let ρ := TreeIO.frame keepRankBody (.pair (.pair (.pair a b) labelData) (.pair drawn rational)) .nil
  have x : Within .arg ρ (.pair (.pair (.pair a b) labelData) (.pair drawn rational)) 2 := Within.arg
  exact (x.left.yes ((x.left.left.right.mk (x.left.right.mk x.right.right)).mk Within.literal)).mono (by decide)

private theorem stored (a labelData : T) (rat alg : Report) (accepted : Bool) :
    Call finish (.pair (BandCandidateArchiveCm.reply accepted alg) (.pair a (.pair labelData (ScreenReport.output rat))))
      (.pair (if accepted then BandCandidateArchiveCm.row labelData rat alg else .nil) (.bit false)) 25 := by
  apply Call.body
  let ρ := TreeIO.frame finishBody
    (.pair (BandCandidateArchiveCm.reply accepted alg) (.pair a (.pair labelData (ScreenReport.output rat)))) .nil
  have x : Within .arg ρ
    (.pair (BandCandidateArchiveCm.reply accepted alg) (.pair a (.pair labelData (ScreenReport.output rat)))) 2 := Within.arg
  cases accepted
  · exact (x.left.left.no Within.literal).mono (by decide)
  · exact (x.left.left.yes ((x.right.right.left.mk (x.right.right.right.left.mk x.left.right.left)).mk
      Within.literal)).mono (by decide)

theorem reached {N : ℕ} {entry ctx : T} {R : Request N} {limit field i work : ℕ}
    {coins : List Bool} {rat alg : Report} {accepted : Bool}
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (rank : i.size≤BitYSource.Rank.width R.s) (good : Trial.got R i = true)
    (actual : BandScreenCm.block.Exec (state (splitJobs false R (R.job i).v).right true)
      (state (BandCandidateArchiveCm.reply accepted alg) false) coins work) :
    ∃ cost, (block entry).Exec (state (input field ctx R i rat) true)
      (state (if accepted then BandCandidateArchiveCm.row (metadata false field R i) rat alg else .nil) false)
      coins cost := by
  let drawn := Trial.drawn (.pair (num field) ctx) R i
  let jobs := splitJobs false R (R.job i).v
  let labelData := metadata false field R i
  have rankRun := DeterministicBandCandidateCm.mounted false ready rank
  simp only [retainedValue, good, ite_true] at rankRun
  have shape : T.pair jobs.left jobs.right = jobs := by simp only [jobs,splitJobs]; rfl
  have committed := preserved jobs.left jobs.right labelData (ScreenReport.output rat) drawn
  rw [shape] at committed
  have sealed : (Block.clear Pair.Port.second).Exec (state (.pair jobs labelData) true)
      (state (.pair jobs labelData) false) 3 :=
    Block.clear_exec _ (a:=[.bit true]) rfl rfl (by intro p off; cases p <;> first | rfl | exact (off rfl).elim)
  have readyAlg := Suspend.go (opener drawn (ScreenReport.output rat)) (rankRun.seq sealed).draw committed
  have algRun := Suspend.go (opener jobs.right (.pair labelData (ScreenReport.output rat))) actual
    (stored jobs.right labelData rat alg accepted)
  exact ⟨_,by simpa only [block,prepare,screen,input,drawn,labelData,openAlg,openRank,List.nil_append]
    using readyAlg.seq (Suspend.once algRun)⟩

end BandCarrierAlgebraicCm

#print axioms BandCarrierAlgebraicCm.reached
