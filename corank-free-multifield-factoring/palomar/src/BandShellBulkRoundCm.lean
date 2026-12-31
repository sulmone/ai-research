/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandBulkRequestCm

public section

/-! Keep the original bulk template while emitting a source shell.
Dispatch exactly the next serialized shell address, and preserve
the unread queue beside the bulk reply. -/
noncomputable section
namespace BandShellBulkRoundCm

open BitTape BitXCode BitYCost
open TreeIO (state)
open BitYProbeCount (packList)
open BandShellRequestsCm (Label input labels)

private noncomputable def openSource : T := .pair (.mk T.arg.fst (.literal (.bit true))) .nil
private noncomputable def saveQueue : T :=
  .pair (.mk (.mk T.arg.snd.snd T.arg.fst) (.literal (.bit true))) .nil

noncomputable def release :=
  Suspend.step openSource saveQueue BandShellRequestsCm.block.draw

theorem released (r : BandShellRequestsCm.Request) (template : T) :
    ∃ fee, release.Exec (state (.pair (input r) template) true)
      (state (.pair template (packList ((labels r).map Label.tree))) true) [] fee := by
  let requests := packList ((labels r).map Label.tree)
  have openRun : Call openSource (.pair (input r) template) (.pair (input r) (.bit true)) 5 :=
    Call.body (Within.arg.left.mk Within.literal)
  have closeRun : Call saveQueue (.pair requests (.pair (input r) template))
      (.pair (.pair template requests) (.bit true)) 11 :=
    Call.body (((Within.arg.right.right.mk Within.arg.left).mk Within.literal).mono (by decide))
  exact ⟨_, Suspend.go openRun (BandShellRequestsCm.physical r).draw closeRun⟩

private noncomputable def openQueue : T :=
  .pair (.branch T.arg.snd (.literal (.pair .nil (.bit false)))
    (.mk (.mk T.arg.fst T.arg.snd.fst) (.literal (.bit true)))) .nil

private noncomputable def saveTail : T :=
  .pair (.mk (.mk T.arg.fst (.snd (.snd (.snd .arg)))) (.literal (.bit false))) .nil

noncomputable def next (entry : T) := Suspend.step openQueue saveTail (BandBulkRequestCm.block entry)

@[expose] noncomputable def pending (template : T) (labels : List Label) : T :=
  .pair template (packList (labels.map Label.tree))

/-- On a nonempty queue, the bulk guard sees the stored head label
verbatim. Any bulk result, including rejection, preserves the tail. -/
theorem next_exec {entry template out : T} {label : Label} (tail : List Label)
    {coins : List Bool} {work : ℕ}
    (ran : (BandBulkRequestCm.block entry).Exec (state (.pair template label.tree) true)
      (state out false) coins work) :
    ∃ price, (next entry).Exec (state (pending template (label :: tail)) true)
      (state (.pair out (packList (tail.map Label.tree))) false) coins price := by
  let old := pending template (label :: tail)
  have prepare : Call openQueue old (.pair (.pair template label.tree) (.bit true)) 16 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame openQueue.left old .nil) old 2 := Within.arg
    exact (a.right.yes ((a.left.mk a.right.left).mk Within.literal)).mono (by decide)
  have commit : Call saveTail (.pair out old)
      (.pair (.pair out (packList (tail.map Label.tree))) (.bit false)) 12 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame saveTail.left (.pair out old) .nil) (.pair out old) 2 := Within.arg
    exact ((a.left.mk a.right.right.right).mk Within.literal).mono (by decide)
  exact ⟨_, Suspend.go prepare ran commit⟩

theorem empty_exec (entry template : T) :
    ∃ price, (next entry).Exec (state (pending template []) true) (state (.pair .nil .nil) false) [] price := by
  let old := pending template []
  have prepare : Call openQueue old (.pair .nil (.bit false)) 16 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame openQueue.left old .nil) old 2 := Within.arg
    exact (a.right.no Within.literal).mono (by decide)
  have commit : Call saveTail (.pair .nil old) (.pair (.pair .nil .nil) (.bit false)) 12 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame saveTail.left (.pair .nil old) .nil) (.pair .nil old) 2 := Within.arg
    exact ((a.left.mk a.right.right.snd).mk Within.literal).mono (by decide)
  exact ⟨_, Suspend.idle (BandBulkRequestCm.block entry) prepare commit⟩

noncomputable def block (entry : T) := release.seq (next entry)

/-- A reached source archive and a reached bulk run compose on the
actual generated queue. The head is supplied by the source report
and not fitted to the later bulk result. -/
theorem source_to_bulk (r : BandShellRequestsCm.Request) {entry template out : T}
    {label : Label} {tail : List Label} (head : labels r = label :: tail)
    {coins : List Bool} {work : ℕ}
    (bulk : (BandBulkRequestCm.block entry).Exec (state (.pair template label.tree) true)
      (state out false) coins work) :
    ∃ price, (block entry).Exec (state (.pair (input r) template) true)
      (state (.pair out (packList (tail.map Label.tree))) false) coins price := by
  obtain ⟨_, source⟩ := released r template
  obtain ⟨_, first⟩ := next_exec tail bulk
  rw [head] at source
  exact ⟨_, by simpa only [block, List.nil_append] using source.seq first⟩

open BitYSource.Rank (Request)
open BandCandidateReportsCm (rationalJob anchorJob)
open FifthPrintedGateWiring (Report)

/-- The source's emitted label retargets the actual bulk report reads.
This receipt is conditional on the reached rank and completed reports. -/
theorem source_to_reports {N field i limit : ℕ} {entry ctx : T}
    (shell : BandShellRequestsCm.Request) (R : Request N) {label : Label} {tail : List Label}
    {bits afterRank afterRat leftover : List Bool} {rat alg : Report}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (head : labels shell = label :: tail) (sameField : field = label.field)
    (ok : Trial.Ok entry (.pair (num field) ctx) (BandBulkRequestCm.retarget R label) limit)
    (good : Trial.got (BandBulkRequestCm.retarget R label) i = true)
    (hit : BitPrivateRankInput.rankInput label.prime R.s.M R.s.V R.s.Q R.s.r label.slope bits =
      some (i, afterRank))
    (matched : (anchorJob (BandBulkRequestCm.retarget R label) ((BandBulkRequestCm.retarget R label).job i).v).matched =
      true)
    (valid : (anchorJob (BandBulkRequestCm.retarget R label) ((BandBulkRequestCm.retarget R label).job i).v).job.valid =
      true)
    (ratRead : BandCandidateReportsCm.input
      (rationalJob true (BandBulkRequestCm.retarget R label) ((BandBulkRequestCm.retarget R label).job i).v).quotient
      rh grh afterRank = some (rat, afterRat))
    (algRead : BandCandidateReportsCm.input
      (anchorJob (BandBulkRequestCm.retarget R label) ((BandBulkRequestCm.retarget R label).job i).v).job.quotient
      rh grh afterRat = some (alg, leftover))
    (ratGood : let j := (rationalJob true (BandBulkRequestCm.retarget R label)
      ((BandBulkRequestCm.retarget R label).job i).v).quotient
      BitPrivatePointInput.acceptTest j.cutoff j.cofactor rat.factors = true)
    (algGood : let j := (anchorJob (BandBulkRequestCm.retarget R label)
      ((BandBulkRequestCm.retarget R label).job i).v).job.quotient
      BitPrivatePointInput.acceptTest j.cutoff j.cofactor alg.factors = true) :
    let target := BandBulkRequestCm.retarget R label
    let archive := BandCandidateArchiveCm.row (BandCandidateCm.metadata true field target i) rat alg
    ∃ used price, bits = used ++ leftover ∧
      (block entry).Exec
        (state (.pair (input shell) (Trial.request (.pair (num field) ctx) R)) true)
        (state (.pair archive (packList (tail.map Label.tree))) false) used price := by
  intro target archive
  obtain ⟨used, work, exactTail, ran⟩ := BandCandidateArchiveCm.bulk_from_reports
    rh grh ok good hit matched valid ratRead algRead ratGood algGood
  have issued := BandBulkRequestCm.dispatch (R := R) sameField ran
  obtain ⟨price, full⟩ := source_to_bulk shell head issued
  exact ⟨used, price, exactTail, full⟩

private noncomputable def keepSource : T :=
  let archive := T.arg.fst
  let config := T.arg.snd.snd
  .pair (.branch archive (.literal (.pair .nil (.bit false)))
    (.mk (.mk (.mk config.fst archive) config.snd) (.literal (.bit true)))) .nil

noncomputable def collectSource (P : Draw.Block Pair.Port) := Suspend.step openSource keepSource P

@[expose] noncomputable def config (r : BandShellRequestsCm.Request) (template : T) : T :=
  .pair (BandLowerDependenciesCm.bounds r.lower r.upper) template

theorem collect_hit {P : Draw.Block Pair.Port} {origin : T} (r : BandShellRequestsCm.Request)
    (template : T) {coins : List Bool} {work : ℕ}
    (ran : P.Exec (state origin true) (state r.archive.tree false) coins work) :
    ∃ price, (collectSource P).Exec (state (.pair origin (config r template)) true)
      (state (.pair (input r) template) true) coins price := by
  let old := T.pair origin (config r template)
  have openRun : Call openSource old (.pair origin (.bit true)) 5 :=
    Call.body (Within.arg.left.mk Within.literal)
  have store : Call keepSource (.pair r.archive.tree old) (.pair (.pair (input r) template) (.bit true)) 25 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame keepSource.left (.pair r.archive.tree old) .nil)
        (.pair r.archive.tree old) 2 := Within.arg
    have saved := ((a.right.right.left.mk a.left).mk a.right.right.right).mk
      (Within.literal (y := T.bit true))
    exact (a.left.yes saved).mono (by decide)
  exact ⟨_, Suspend.go openRun ran store⟩

theorem collect_miss {P : Draw.Block Pair.Port} {origin : T} (r : BandShellRequestsCm.Request)
    (template : T) {coins : List Bool} {work : ℕ}
    (ran : P.Exec (state origin true) (state .nil false) coins work) :
    ∃ price, (collectSource P).Exec (state (.pair origin (config r template)) true)
      (state .nil false) coins price := by
  let old := T.pair origin (config r template)
  have openRun : Call openSource old (.pair origin (.bit true)) 5 :=
    Call.body (Within.arg.left.mk Within.literal)
  have store : Call keepSource (.pair .nil old) (.pair .nil (.bit false)) 25 := by
    apply Call.body
    have a : Within .arg (TreeIO.frame keepSource.left (.pair .nil old) .nil) (.pair .nil old) 2 :=
      Within.arg
    exact (a.left.no Within.literal).mono (by decide)
  exact ⟨_, Suspend.go openRun ran store⟩

noncomputable def cascade (source : Draw.Block Pair.Port) (bulkEntry : T) :=
  (collectSource source).seq ((block bulkEntry).again .second)

/-- Join a reached source screen, the exact emitted head label, and
the reached bulk run on one physical tape. The two read prefixes
occur in source-then-bulk order. -/
theorem source_run_to_bulk {source : Draw.Block Pair.Port} {origin bulkEntry template out : T}
    (r : BandShellRequestsCm.Request) {label : Label} {tail : List Label}
    (head : labels r = label :: tail)
    {sourceCoins bulkCoins : List Bool} {sourceWork bulkWork : ℕ}
    (sourceRun : source.Exec (state origin true) (state r.archive.tree false) sourceCoins sourceWork)
    (bulkRun : (BandBulkRequestCm.block bulkEntry).Exec (state (.pair template label.tree) true)
      (state out false) bulkCoins bulkWork) :
    ∃ price, (cascade source bulkEntry).Exec (state (.pair origin (config r template)) true)
      (state (.pair out (packList (tail.map Label.tree))) false) (sourceCoins ++ bulkCoins) price := by
  obtain ⟨_, archived⟩ := collect_hit r template sourceRun
  obtain ⟨_, bulk⟩ := source_to_bulk r head bulkRun
  exact ⟨_, archived.seq (Suspend.once bulk)⟩

theorem source_failure {source : Draw.Block Pair.Port} {origin bulkEntry template : T}
    (r : BandShellRequestsCm.Request) {coins : List Bool} {work : ℕ}
    (sourceRun : source.Exec (state origin true) (state .nil false) coins work) :
    ∃ price, (cascade source bulkEntry).Exec (state (.pair origin (config r template)) true)
      (state .nil false) coins price := by
  obtain ⟨_, rejected⟩ := collect_miss r template sourceRun
  exact ⟨_, by simpa only [cascade, List.append_nil] using
    (rejected.seq (Suspend.bypass (P := block bulkEntry) (y := .nil)))⟩

end BandShellBulkRoundCm

#print axioms BandShellBulkRoundCm.source_to_bulk
#print axioms BandShellBulkRoundCm.empty_exec
#print axioms BandShellBulkRoundCm.source_to_reports
#print axioms BandShellBulkRoundCm.source_run_to_bulk
#print axioms BandShellBulkRoundCm.source_failure
