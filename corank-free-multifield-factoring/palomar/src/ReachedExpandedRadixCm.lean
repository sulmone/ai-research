/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpandedRadixRecoveryCm

@[expose] public section

/-! Transfer the exact expanded solve packet and canonical return
through the reached completion mask. -/
noncomputable section
namespace ReachedExpandedRadixCm

open BitTape BitTape.PreHit.Main BitTape.Packing BitXCode
open BitSparseCost (canonical)
open SparseSolverField (width)
open ExpandedLedgerSurveyCm (Record rows row frame cost sortedRows)
open ExpandedRadixRecoveryCm (OrderedLedger counted liveRecovery reverseFrames)
open PrivateRadixQueriesCm (Cap PrivateRow primes keys)
open PrivateCompletionMaskCm (Certificate)

set_option maxHeartbeats 1400000
set_option maxRecDepth 29000

def sparsePacket (rs : List Record) (n : ℕ) (stream : Stream) (cursor : ℕ) :=
  let A := rows rs
  let r := Fintype.card (Fin A.length)
  let c := Fintype.card (Fin (LatePublicSparseErasure.keys id A).length)
  Packet.sample n.log2 r c (width r) stream cursor

def sparseCoins (rs : List Record) (n : ℕ) (stream : Stream) (cursor : ℕ) :=
  LiteralSparsePacket.write (sparsePacket rs n stream cursor)

def sparseAnswer (rs : List Record) {n : ℕ} (positive : 0 < n) (fit : n ≤ (rows rs).length)
    (stream : Stream) (cursor : ℕ) :=
  let pattern := LedgerWiedemannCm.rowPattern (rows rs) (sortedRows rs)
  let packet := sparsePacket rs n stream cursor
  let mark := PrivatePrefixSparseCm.mark pattern positive fit packet.1
  let seed := AutoField.seed mark
  let vectors := Law.seeds seed pattern ((), packet.2)
  (canonical seed pattern mark vectors).reply

def answerAt : ExpandedSparseCm.Tape := .inl CorrectedPrefixSolveCm.answer
def statusAt : ExpandedSparseCm.Tape := .inl CorrectedPrefixSolveCm.status

theorem solve (rs : List Record) {n : ℕ} (positive : 0 < n) (fit : n ≤ (rows rs).length)
    (limit : ℕ) (context : 0 < limit) (countFit : rs.length.size ≤ limit)
    (localFits : ∀ req ∈ rs, TreeIO.width (frame req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ cost req ≤ limit)
    (stream : Stream) (cursor : ℕ) :
    let bits := sparseCoins rs n stream cursor
    let ans := sparseAnswer rs positive fit stream cursor
    ∃ reached, ExpandedSparseCm.block.Exec (ExpandedSparseCm.start rs n) reached bits
      (ExpandedSparseCm.price rs n limit) ∧
      Draw.Covers stream cursor bits ∧
      reached answerAt = Validate.binary (MaterializedRecordEncoder.width (rows rs)) ans ∧
      reached statusAt = [.bit ans.isSome] := by
  obtain ⟨after, ran, fair, answer, status⟩ :=
    ExpandedSparseCm.run rs n limit positive fit context countFit localFits stream cursor
  exact ⟨after, ran, fair, answer, status⟩

structure MaskFits {valid : ℕ → T → Prop} (rs : List PrivateRow)
    (certified : List (PrivateCompletionDictionaryCm.ReachedTag valid)) (w M : ℕ) : Prop where
  room : 0 < M
  count : rs.length.size ≤ M
  fit : ∀ r ∈ rs, TreeIO.width (PrivateCompletionMaskCm.record r) ≤ M ∧
    Survey.wr (primes r) ≤ M ∧ PrivateRadixQueriesCm.projectFee r ≤ M
  rowWidth : Survey.largest (rs.map primes) ≤ w
  numericWidth : w ≤ M
  keyFit : ∀ k ∈ keys (rs.map primes) 0, k < 2^w
  ticketFit : (keys (rs.map primes) 0).length ≤ 2^w
  certFit : ∀ c ∈ PrivateCompletionDictionaryCm.records certified,
    PrivateRadixQueriesCm.primeKey c.1 < 2^w ∧ TreeIO.width (PrivateCompletionDictionaryCm.record c) ≤ M

def price (rs : List PrivateRow) (certs : List Certificate) (frames : List Record)
    (w M q limit fee : ℕ) :=
  InstalledPrivateRadixMaskCm.bound w M certs rs + 1 + ExpandedRadixRecoveryCm.gateWork rs certs q + 1 +
    ((ExpandedSignedLedgerAppendCm.stream frames).length + 1 + 1 +
      (ExpandedSparseCm.price frames (counted rs certs).length limit + 1 + fee) + 2)

theorem run {valid : ℕ → T → Prop} (m : Store Cap Cell) (rs : List PrivateRow)
    (certified : List (PrivateCompletionDictionaryCm.ReachedTag valid)) (w M q limit N : ℕ)
    {qs : List CorrectedPrivateSurveyCm.Public}
    (order : OrderedLedger (counted rs (PrivateCompletionDictionaryCm.records certified)) qs)
    (scratch : ReachedRecoverStageCm.Scratch) (p : Store ExpandedRecoveryCm.Pub Cell)
    (f : Store ExpandedRecoveryCm.Itinerary Cell)
    (archive : m (.inl PrivateArchiveCapMountCm.ledger) =
      (PrivateArchiveCapCm.stream (rs.map FullPrivateParityCm.augmented)).reverse)
    (minimum : m (.inr .minimum) = Compact.bin q) (maskFit : MaskFits rs certified w M)
    (positiveQuota : 0 < q) (enough : q ≤ (counted rs (PrivateCompletionDictionaryCm.records certified)).length)
    (context : 0 < limit) (countFit : order.frames.length.size ≤ limit)
    (localFits : ∀ req ∈ order.frames, TreeIO.width (frame req) ≤ limit ∧
      Survey.wr (row req) ≤ limit ∧ cost req ≤ limit)
    (stream : Stream) (cursor : ℕ)
    (recover :
      let n := (counted rs (PrivateCompletionDictionaryCm.records certified)).length
      let ans := sparseAnswer order.frames (Nat.lt_of_lt_of_le positiveQuota enough) order.fit stream cursor
      ∀ reached : Store ExpandedSparseCm.Tape Cell,
        ExpandedSparseCm.block.Exec (ExpandedSparseCm.start order.frames n) reached
          (sparseCoins order.frames n stream cursor) (ExpandedSparseCm.price order.frames n limit) →
        reached answerAt = Validate.binary (MaterializedRecordEncoder.width (rows order.frames)) ans →
        reached statusAt = [.bit ans.isSome] →
        ∃ out fee result, (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block).Exec
          (ExpandedRecoveryCm.recoveryInput reached (ReachedRecoverStageCm.initial N scratch) p f)
          out [] fee ∧ ∀ i, out (.inl i) = Compact.output N result i) :
    let certs := PrivateCompletionDictionaryCm.records certified
    let n := (counted rs certs).length
    let bits := sparseCoins order.frames n stream cursor
    let ans := sparseAnswer order.frames (Nat.lt_of_lt_of_le positiveQuota enough) order.fit stream cursor
    ∃ reached out recovery fee result,
      ExpandedSparseCm.block.Exec (ExpandedSparseCm.start order.frames n) reached bits
        (ExpandedSparseCm.price order.frames n limit) ∧
      reached answerAt = Validate.binary (MaterializedRecordEncoder.width (rows order.frames)) ans ∧
      reached statusAt = [.bit ans.isSome] ∧
      (ReachedRecoverStageCm.afterRational RationalFromSolvedCm.block).Exec
        (ExpandedRecoveryCm.recoveryInput reached (ReachedRecoverStageCm.initial N scratch) p f)
        recovery [] fee ∧
      ExpandedRadixRecoveryCm.block.Exec
        (ExpandedRadixRecoveryCm.start m w certs (reverseFrames order.frames)
          (ReachedRecoverStageCm.initial N scratch) p f) out bits
        (price rs certs order.frames w M q limit fee) ∧
      Draw.Covers stream cursor bits ∧
      ∀ i, out (ExpandedRadixRecoveryCm.publicSlot i) = Compact.output N result i := by
  intro certs n bits ans
  have positive := Nat.lt_of_lt_of_le positiveQuota enough
  obtain ⟨reached, solved, fair, value, status⟩ :=
    solve order.frames positive order.fit limit context countFit localFits stream cursor
  obtain ⟨recovery, fee, result, recovered, output⟩ := recover reached solved value status
  have joined := ExpandedRecoveryCm.run solved recovered
  obtain ⟨last, masked, exactMask⟩ := InstalledPrivateRadixMaskCm.exec m rs certified w M archive
    maskFit.room maskFit.count maskFit.fit maskFit.rowWidth maskFit.numericWidth maskFit.keyFit
    maskFit.ticketFit maskFit.certFit
  have maskBits := exactMask.trans (RadixCompletionRecoveryCm.entry_mask rs certs).symm
  have ran := ExpandedRadixRecoveryCm.with_mask m rs certs w last q order
    (ReachedRecoverStageCm.initial N scratch) p f archive minimum masked maskBits enough joined
  exact ⟨reached, _, recovery, fee, result, solved, value, status, recovered, ran.1, fair,
    fun i => (ran.2 i).trans (output i)⟩

end ReachedExpandedRadixCm

#print axioms ReachedExpandedRadixCm.solve
#print axioms ReachedExpandedRadixCm.run
