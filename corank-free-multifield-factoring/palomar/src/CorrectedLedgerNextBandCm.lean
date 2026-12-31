/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ArchiveDrivenBandCm
public import CorrectedPublicLowerDemandCm

public section

/-! Feed the next band directly from the public ledger emitted by the
previous completed-target scan. Decode its chronological copy and
keep the previous ledger tape for the final matrix. -/
noncomputable section
namespace CorrectedLedgerNextBandCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)

set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

abbrev Prior := CorrectedBandTargetQueueCm.Port
abbrev Next := BandDemandTargetMountCm.Port
abbrev Port := Prior ⊕ (Next ⊕ Unit)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (prior : Store Prior Cell) (future : Store Next Cell) (scratch : List Cell) : Store Port Cell :=
  Sum.elim prior (Sum.elim future (fun _ => scratch))

@[expose] def previousLedger : Prior := .inl (.inr ())
private def copyFrom : Port := .inl previousLedger
private def copyTo : Port := .inr (.inr ())
private def requests : Port := .inr (.inl (.inl CascadeTerminalWireCm.resultRequests))

private def copy := Block.copy copyFrom copyTo (by nofun)

private def flushLink : Link Bool Port where
  toSlot | false => some copyTo | true => some requests
  fromSlot | .inr (.inr _) => some false | .inr (.inl (.inl (.inl (.inl .requests)))) => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_ | ((((p | _) | _) | _) | u)) j h
    · cases h
    · cases p <;> cases h; rfl
    · cases h
    · cases h
    · cases h
    · cases u; cases h; rfl

private def nextLink : Link Next Port where
  toSlot i := some (.inr (.inl i))
  fromSlot | .inr (.inl i) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | (_ | _)) j h <;> cases h; rfl

private def flush := flushLink.subcall PrivateRowChronologyCm.flush

def block :=
  (copy.seq flush).draw.seq (nextLink.drawSub (ArchiveDrivenBandCm.driven CorrectedPublicLowerDemandCm.block))

@[expose] def prepared (c : Store AnchorBandBody.Tape Cell) (lower upper : ℕ) (incoming : List Cell) :
    Store BandDemandTargetMountCm.Cascade Cell :=
  BandLowerDependenciesCm.bank c (tape (Survey.state (BandLowerDependenciesCm.bounds lower upper) 0 0))
    [] incoming

def generated (c : Store AnchorBandBody.Tape Cell) (lower upper : ℕ) (rows : List Public) :
    Store BandDemandTargetMountCm.Cascade Cell :=
  let ws := CorrectedPublicLowerDemandCm.requests lower upper rows
  let w := AnchorBandBody.codeWidth ws
  BandLowerDependenciesCm.bank c (tape (CorrectedPublicLowerDemandCm.info lower upper rows).h)
    (tape (num w)) (Emit.stream w ws 0)

def fee (band : Window) (lower upper limit : ℕ) (rows : List Public) (work : ℕ) :=
  let size := (CorrectedArchiveLedgerAppendCm.stream rows).length
  let rs := CorrectedPublicLowerDemandCm.requests lower upper rows
  (3 * size + 4 + 1 + (size + 1)) + 1 + (CorrectedPublicLowerDemandCm.price lower upper rows limit + 1 +
    (BandDemandTargetMountCm.price band rs + 1 + (work + 1)))

theorem continued (prior : Store Prior Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (band : Window)
    (lower upper limit : ℕ) (rows : List Public)
    (stored : prior previousLedger = (CorrectedArchiveLedgerAppendCm.stream rows).reverse)
    (contextFits : TreeIO.width (BandLowerDependenciesCm.bounds lower upper) ≤ limit)
    (countFits : rows.length.size ≤ limit)
    (localFits : ∀ r ∈ rows, TreeIO.width (CorrectedPublicLowerDemandCm.frame r) ≤ limit ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels lower upper r) ≤ limit ∧
      CorrectedPublicLowerDemandCm.quote lower upper r ≤ limit)
    {stream : Stream} {old new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : CorrectedBandAllLabelsCm.Trace s is stream
      (windows band (keys (CorrectedPublicLowerDemandCm.requests lower upper rows))) old new report coins work) :
    let rs := CorrectedPublicLowerDemandCm.requests lower upper rows
    report.length = (keys rs).length ∧ Draw.Covers stream 0 coins ∧
      block.Exec
        (bank prior (BandDemandTargetMountCm.bank (prepared c lower upper [])
          (CorrectedBandTargetQueueCm.input s is [] (CorrectedArchiveLedgerAppendCm.stream old).reverse)
          (suffix band) [] []) [])
        (bank prior (BandDemandTargetMountCm.bank (generated c lower upper rows)
          (CorrectedBandTargetQueueCm.input s is [] (CorrectedArchiveLedgerAppendCm.stream new).reverse)
          (suffix band) [] []) [])
        coins (fee band lower upper limit rows work) := by
  intro rs
  let archive := CorrectedArchiveLedgerAppendCm.stream rows
  let q := CorrectedBandTargetQueueCm.input s is [] (CorrectedArchiveLedgerAppendCm.stream old).reverse
  let emptied := BandDemandTargetMountCm.bank (prepared c lower upper []) q (suffix band) [] []
  let staged := BandDemandTargetMountCm.bank (prepared c lower upper archive) q (suffix band) [] []
  have a : copy.Exec (bank prior emptied []) (bank prior emptied archive.reverse) (3 * archive.length + 4) := by
    have copied : copy.Exec (bank prior emptied []) (bank prior emptied archive.reverse) (3 * archive.reverse.length + 4) :=
      Block.copy_exec copyFrom copyTo (by nofun) stored rfl rfl (by
        rintro (_ | (_ | u)) h
        · rfl
        · rfl
        · cases u
          exact (h rfl).elim)
    simpa only [List.length_reverse] using copied
  have b := flushLink.subrun (PrivateRowChronologyCm.flush_exec archive [])
    (m := bank prior emptied archive.reverse) (s := bank prior staged [])
    (by intro i; cases i <;> rfl)
    (by
      intro i
      cases i
      · rfl
      · change archive ++ [] = archive
        exact List.append_nil _)
    (by
      rintro (_ | ((((p | _) | _) | (_ | extra)) | u)) h
      · rfl
      · cases p <;> first | rfl | cases h
      · rfl
      · rfl
      · rfl
      · cases extra <;> rfl
      · cases u
        cases h)
  have release := CorrectedPublicLowerDemandCm.release c lower upper rows limit contextFits countFits localFits
  rw [CorrectedPublicLowerDemandCm.chronological] at release
  obtain ⟨all, fair, ran⟩ := ArchiveDrivenBandCm.routed release s is band rs rfl rfl trace
  let finished := BandDemandTargetMountCm.bank (generated c lower upper rows)
    (CorrectedBandTargetQueueCm.input s is [] (CorrectedArchiveLedgerAppendCm.stream new).reverse)
    (suffix band) [] []
  have run := nextLink.drawRun ran (m := bank prior staged []) (s := bank prior finished [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | u)) h
      · rfl
      · cases h
      · cases u; rfl)
  exact ⟨all, fair, by simpa only [block, flush, fee, archive, rs, emptied, finished, q, List.nil_append]
    using ((a.seq b).draw.seq run)⟩

end CorrectedLedgerNextBandCm

#print axioms CorrectedLedgerNextBandCm.continued
