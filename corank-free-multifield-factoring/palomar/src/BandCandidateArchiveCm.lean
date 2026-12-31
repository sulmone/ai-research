/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandCandidateReportsCm
public import BandCandidateStreamCm
public import MaterializedLedgerDecode
public import BitTapeRadix
public import BitTapeOrder
import all BitTapeRadix
import all BitTapeOrder

public section

/-! Keep the reached field and point while calling the two screens.
Only a pair of complete factor reports produces an archive row. -/
noncomputable section
namespace BandCandidateArchiveCm

open BitTape BitXCode BitYCost
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open TreeIO (state tape)

@[expose] noncomputable def row (metadata : T) (rat alg : Report) : T :=
  .pair metadata (.pair (BitYPrivate.factorsTree rat.factors) (BitYPrivate.factorsTree alg.factors))

@[expose] noncomputable def reply (accepted : Bool) (r : Report) : T :=
  .pair (.bit accepted) (ScreenReport.output r)

private noncomputable def openCode : T := .pair (.mk T.arg.fst (.literal (.bit true))) .nil

private noncomputable def commitBody : T :=
  let r := T.arg.fst.fst
  let a := T.arg.fst.snd
  let metadata := T.arg.snd.snd
  let stop := T.literal (.pair .nil (.bit false))
  let data := T.mk metadata (.mk r.snd.fst a.snd.fst)
  .branch r.fst stop (.branch a.fst stop (.mk data (.literal (.bit false))))

private noncomputable def commitCode : T := .pair commitBody .nil

private theorem open_run (jobs metadata : T) :
    Call openCode (.pair jobs metadata) (.pair jobs (.bit true)) 5 :=
  Call.body (Within.mk Within.arg.left Within.literal)

private theorem commit_yes (jobs metadata : T) (rat alg : Report) :
    Call commitCode (.pair (.pair (reply true rat) (reply true alg)) (.pair jobs metadata))
      (.pair (row metadata rat alg) (.bit false)) 45 := by
  apply Call.body
  let rho := TreeIO.frame commitBody
    (.pair (.pair (reply true rat) (reply true alg)) (.pair jobs metadata)) .nil
  have a : Within .arg rho (.pair (.pair (reply true rat) (reply true alg)) (.pair jobs metadata)) 2 :=
    Within.arg
  exact (a.left.left.left.yes (a.left.right.left.yes
    ((a.right.right.mk (a.left.left.right.left.mk a.left.right.right.left)).mk Within.literal))).mono
    (by decide)

private theorem commit_no_rat (jobs metadata : T) (rat : Report) :
    Call commitCode (.pair (reply false rat) (.pair jobs metadata)) (.pair .nil (.bit false)) 45 := by
  apply Call.body
  let rho := TreeIO.frame commitBody (.pair (reply false rat) (.pair jobs metadata)) .nil
  have a : Within .arg rho (.pair (reply false rat) (.pair jobs metadata)) 2 := Within.arg
  exact (a.left.left.fst.no Within.literal).mono (by decide)

private theorem commit_no_alg (jobs metadata : T) (rat alg : Report) :
    Call commitCode (.pair (.pair (reply true rat) (reply false alg)) (.pair jobs metadata))
      (.pair .nil (.bit false)) 45 := by
  apply Call.body
  let rho := TreeIO.frame commitBody
    (.pair (.pair (reply true rat) (reply false alg)) (.pair jobs metadata)) .nil
  have a : Within .arg rho (.pair (.pair (reply true rat) (reply false alg)) (.pair jobs metadata)) 2 :=
    Within.arg
  exact (a.left.left.left.yes (a.left.right.left.no Within.literal)).mono (by decide)

noncomputable def screen (bulk : Bool) : Draw.Block Pair.Port :=
  Suspend.step openCode commitCode (BandCandidateCm.screen bulk)

theorem recorded (bulk : Bool) {jobs metadata : T} {rat alg : Report} {coins : List Bool} {work : ℕ}
    (ran : (BandCandidateCm.screen bulk).Exec (state jobs true)
      (state (.pair (reply true rat) (reply true alg)) false) coins work) :
    ∃ price, (screen bulk).Exec (state (.pair jobs metadata) true)
      (state (row metadata rat alg) false) coins price :=
  ⟨_, Suspend.go (open_run jobs metadata) ran (commit_yes jobs metadata rat alg)⟩

theorem discarded_rat (bulk : Bool) {jobs metadata : T} {rat : Report} {coins : List Bool} {work : ℕ}
    (ran : (BandCandidateCm.screen bulk).Exec (state jobs true) (state (reply false rat) false) coins work) :
    ∃ price, (screen bulk).Exec (state (.pair jobs metadata) true) (state .nil false) coins price :=
  ⟨_, Suspend.go (open_run jobs metadata) ran (commit_no_rat jobs metadata rat)⟩

theorem discarded_alg (bulk : Bool) {jobs metadata : T} {rat alg : Report}
    {coins : List Bool} {work : ℕ}
    (ran : (BandCandidateCm.screen bulk).Exec (state jobs true)
      (state (.pair (reply true rat) (reply false alg)) false) coins work) :
    ∃ price, (screen bulk).Exec (state (.pair jobs metadata) true) (state .nil false) coins price :=
  ⟨_, Suspend.go (open_run jobs metadata) ran (commit_no_alg jobs metadata rat alg)⟩

noncomputable def block (entry : T) (bulk : Bool) : Draw.Block Pair.Port :=
  (BandCandidateCm.archiveGenerator entry bulk).seq ((screen bulk).again .second)

theorem reached {N limit i field work : ℕ} {R : Request N} {entry ctx : T}
    {bits tail screenCoins : List Bool} {rat alg : Report}
    (bulk : Bool) (ready : Trial.Ok entry (.pair (num field) ctx) R limit)
    (valid : Trial.got R i = true)
    (hit : BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope bits =
      some (i, screenCoins ++ tail))
    (ran : (BandCandidateCm.screen bulk).Exec (state (BandCandidateCm.splitJobs bulk R (R.job i).v) true)
      (state (.pair (reply true rat) (reply true alg)) false) screenCoins work) :
    ∃ used price, bits = (used ++ screenCoins) ++ tail ∧
      (block entry bulk).Exec (state (Trial.request (.pair (num field) ctx) R) true)
        (state (row (BandCandidateCm.metadata bulk field R i) rat alg) false) (used ++ screenCoins) price := by
  obtain ⟨used, _, exactTail, draw⟩ := BandCandidateCm.archive_draw bulk ready hit
  simp only [BandCandidateCm.retainedValue, valid, ite_true] at draw
  obtain ⟨_, arch⟩ := recorded (metadata := BandCandidateCm.metadata bulk field R i) bulk ran
  exact ⟨used, _, by rw [exactTail, List.append_assoc], draw.seq (Suspend.once arch)⟩

private theorem yes_reply (r : BandScreenCm.Request) (report : Report)
    (test : BitPrivatePointInput.acceptTest r.cutoff r.cofactor report.factors = true) :
    BandScreenCm.result r report = reply true report := by
  simp only [BandScreenCm.result, reply, test]

open BandCandidateReportsCm (rationalJob algebraicJob anchorJob input) in
/-- A reached source rank and the two successful Brown reads generate
one archive with their exact factors and no extra draws. -/
theorem source_from_reports {N limit i field : ℕ} {R : Request N} {entry ctx : T}
    {bits afterRank afterRat tail : List Bool} {rat alg : Report}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit) (good : Trial.got R i = true)
    (hit : BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope bits =
      some (i, afterRank))
    (valid : (rationalJob false R (R.job i).v).valid = true)
    (ratRead : input (rationalJob false R (R.job i).v).quotient rh grh afterRank = some (rat, afterRat))
    (algRead : input (algebraicJob R (R.job i).v) rh grh afterRat = some (alg, tail))
    (ratGood : BitPrivatePointInput.acceptTest (rationalJob false R (R.job i).v).quotient.cutoff
      (rationalJob false R (R.job i).v).quotient.cofactor rat.factors = true)
    (algGood : BitPrivatePointInput.acceptTest (algebraicJob R (R.job i).v).cutoff
      (algebraicJob R (R.job i).v).cofactor alg.factors = true) :
    ∃ coins price, bits = coins ++ tail ∧
      (block entry false).Exec (state (Trial.request (.pair (num field) ctx) R) true)
        (state (row (BandCandidateCm.metadata false field R i) rat alg) false) coins price := by
  obtain ⟨suffix, work, split, run⟩ := BandCandidateReportsCm.source_reports
    rh grh R (R.job i).v valid ratRead algRead ratGood
  rw [yes_reply _ rat ratGood, yes_reply _ alg algGood] at run
  rw [split] at hit
  obtain ⟨used, price, exactTail, ran⟩ := reached false ready good hit run
  exact ⟨used ++ suffix, price, exactTail, ran⟩

open BandCandidateReportsCm (rationalJob anchorJob input) in
/-- The bulk archive keeps the same point and the factors of the two
supplied reports after the actual marked algebraic guard. -/
theorem bulk_from_reports {N limit i field : ℕ} {R : Request N} {entry ctx : T}
    {bits afterRank afterRat tail : List Bool} {rat alg : Report}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ready : Trial.Ok entry (.pair (num field) ctx) R limit) (good : Trial.got R i = true)
    (hit : BitPrivateRankInput.rankInput R.s.q R.s.M R.s.V R.s.Q R.s.r R.s.slope bits =
      some (i, afterRank))
    (matched : (anchorJob R (R.job i).v).matched = true)
    (valid : (anchorJob R (R.job i).v).job.valid = true)
    (ratRead : input (rationalJob true R (R.job i).v).quotient rh grh afterRank = some (rat, afterRat))
    (algRead : input (anchorJob R (R.job i).v).job.quotient rh grh afterRat = some (alg, tail))
    (ratGood : BitPrivatePointInput.acceptTest (rationalJob true R (R.job i).v).quotient.cutoff
      (rationalJob true R (R.job i).v).quotient.cofactor rat.factors = true)
    (algGood : BitPrivatePointInput.acceptTest (anchorJob R (R.job i).v).job.quotient.cutoff
      (anchorJob R (R.job i).v).job.quotient.cofactor alg.factors = true) :
    ∃ coins price, bits = coins ++ tail ∧
      (block entry true).Exec (state (Trial.request (.pair (num field) ctx) R) true)
        (state (row (BandCandidateCm.metadata true field R i) rat alg) false) coins price := by
  obtain ⟨suffix, work, split, run⟩ := BandCandidateReportsCm.bulk_reports
    rh grh R (R.job i).v matched valid ratRead algRead ratGood
  rw [yes_reply _ rat ratGood, yes_reply _ alg algGood] at run
  rw [split] at hit
  obtain ⟨used, price, exactTail, ran⟩ := reached true ready good hit run
  exact ⟨used ++ suffix, price, exactTail, ran⟩

/-- The caller supplies the active demand's index. This uses the same
payload codec as the materialized witness ledger. -/
@[expose] def witness (key : ℕ) (archive : T) : BitTape.Row :=
  (key, MaterializedLedgerDecode.encodePayload (tape archive))

theorem witness_frame (w key : ℕ) (archive : T) :
    BitTape.input w [witness key archive] = MaterializedLedgerDecode.frame w [(key, tape archive)] := by rfl

@[expose] def table (w : ℕ) (archives : List (ℕ × T)) : List BitTape.Row :=
  radix w (archives.map fun (key, archive) => witness key archive)

/-- Turn serialized keyed archive rows into the ordered values tape for
the band merge, preserving every supplied row. Coverage is separate. -/
theorem sort_table (w : ℕ) (archives : List (ℕ × T))
    (fits : ∀ a ∈ archives, a.1 < 2 ^ w) :
    let rows := archives.map fun (key, archive) => witness key archive
    SparseSequentialJoin.Ordered (table w archives) ∧
      (table w archives).Perm rows ∧
      Runs StableRadix.rule .start (StableRadix.store (BitTape.input w rows) [] [])
        .done (StableRadix.store (BitTape.output w (table w archives)) [] [])
        (w * (3 * (BitTape.input w rows).length + 3) + 1) := by
  intro rows
  have bound : ∀ a ∈ rows, a.1 < 2 ^ w := by
    intro a present
    obtain ⟨⟨key, archive⟩, fromList, exactRow⟩ := List.mem_map.mp present
    subst a
    exact fits (key, archive) fromList
  exact ⟨radix_pairwise bound, radix_perm _ _, StableRadix.runs_sharp _ _⟩

end BandCandidateArchiveCm

#print axioms BandCandidateArchiveCm.reached
#print axioms BandCandidateArchiveCm.discarded_rat
#print axioms BandCandidateArchiveCm.discarded_alg
#print axioms BandCandidateArchiveCm.witness_frame
#print axioms BandCandidateArchiveCm.sort_table
#print axioms BandCandidateArchiveCm.source_from_reports
#print axioms BandCandidateArchiveCm.bulk_from_reports
