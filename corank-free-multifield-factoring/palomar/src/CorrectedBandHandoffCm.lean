/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedLedgerNextBandCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedLedgerNextBandCm
public import ArchiveDrivenBandCm
import all ArchiveDrivenBandCm

public section

/-! Prepare the next band's actual numerical queue from reached
corrected archives before using any draws from that band. -/
noncomputable section
namespace CorrectedBandHandoffCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)
open CorrectedLedgerNextBandCm (Prior Port bank previousLedger prepared generated)
open private copyFrom copyTo copy flushLink flush nextLink from CorrectedLedgerNextBandCm
open private archiveLink from ArchiveDrivenBandCm

set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

local instance : DecidableEq Port := Classical.decEq _

private def route := archiveLink.subcall CorrectedPublicLowerDemandCm.block

def block := (copy.seq flush).seq (nextLink.subcall (route.seq BandDemandTargetMountCm.prepare))

@[expose] def fee (band : Window) (lower upper limit : ℕ) (rows : List Public) :=
  let size := (CorrectedArchiveLedgerAppendCm.stream rows).length
  let rs := CorrectedPublicLowerDemandCm.requests lower upper rows
  (3 * size + 4 + 1 + (size + 1)) + 1 +
    (CorrectedPublicLowerDemandCm.price lower upper rows limit + 1 + BandDemandTargetMountCm.price band rs)

theorem ready (prior : Store Prior Cell) (c : Store AnchorBandBody.Tape Cell)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (band : Window)
    (lower upper limit : ℕ) (rows : List Public) (ledger : List Cell)
    (stored : prior previousLedger = (CorrectedArchiveLedgerAppendCm.stream rows).reverse)
    (contextFits : TreeIO.width (BandLowerDependenciesCm.bounds lower upper) ≤ limit)
    (countFits : rows.length.size ≤ limit)
    (localFits : ∀ r ∈ rows, TreeIO.width (CorrectedPublicLowerDemandCm.frame r) ≤ limit ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels lower upper r) ≤ limit ∧
      CorrectedPublicLowerDemandCm.quote lower upper r ≤ limit) :
    let rs := CorrectedPublicLowerDemandCm.requests lower upper rows
    block.Exec
      (bank prior (BandDemandTargetMountCm.bank (prepared c lower upper [])
        (CorrectedBandTargetQueueCm.input s is [] ledger) (suffix band) [] []) [])
      (bank prior (BandDemandTargetMountCm.bank (generated c lower upper rows)
        (CorrectedBandTargetQueueCm.input s is (windows band (keys rs)) ledger) (suffix band) [] []) [])
      (fee band lower upper limit rows) := by
  intro rs
  let archive := CorrectedArchiveLedgerAppendCm.stream rows
  let q := CorrectedBandTargetQueueCm.input s is [] ledger
  let before := BandDemandTargetMountCm.bank (prepared c lower upper []) q (suffix band) [] []
  let opened := BandDemandTargetMountCm.bank (prepared c lower upper archive) q (suffix band) [] []
  let viewed := BandDemandTargetMountCm.bank (generated c lower upper rows) q (suffix band) [] []
  let after := BandDemandTargetMountCm.bank (generated c lower upper rows)
    (CorrectedBandTargetQueueCm.input s is (windows band (keys rs)) ledger) (suffix band) [] []
  have a : copy.Exec (bank prior before []) (bank prior before archive.reverse) (3 * archive.length + 4) := by
    have kept : copy.Exec (bank prior before []) (bank prior before archive.reverse) (3 * archive.reverse.length + 4) :=
      Block.copy_exec copyFrom copyTo (by nofun) stored rfl rfl (by
        rintro (_ | (_ | u)) h
        · rfl
        · rfl
        · cases u
          exact (h rfl).elim)
    simpa only [List.length_reverse] using kept
  have b := flushLink.subrun (PrivateRowChronologyCm.flush_exec archive [])
    (m := bank prior before archive.reverse) (s := bank prior opened [])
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
  have materialized := CorrectedPublicLowerDemandCm.release c lower upper rows limit contextFits countFits localFits
  rw [CorrectedPublicLowerDemandCm.chronological] at materialized
  have demand := archiveLink.subrun materialized (m := opened) (s := viewed)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | e)) h
      · cases h
      · rfl
      · cases e <;> rfl)
  have targets := BandDemandTargetMountCm.prepare_run (generated c lower upper rows) s is band rs ledger rfl rfl
  have mount := nextLink.subrun (demand.seq targets) (m := bank prior opened []) (s := bank prior after [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | u)) h
      · rfl
      · cases h
      · cases u
        rfl)
  exact (a.seq b).seq mount

end CorrectedBandHandoffCm

#print axioms CorrectedBandHandoffCm.ready
