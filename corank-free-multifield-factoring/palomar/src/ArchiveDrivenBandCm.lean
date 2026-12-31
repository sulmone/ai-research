/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandDemandTargetMountCm
public import Batteries.Tactic.OpenPrivate
public import BandLowerArchiveDecodeCm

public section

/-! Connect the materialized previous-band archive wire to the
numerical target compiler and all-label next-band loop. -/
noncomputable section
namespace ArchiveDrivenBandCm

open BitTape BitXCode
open TreeIO (tape)
open BitTape.Packing
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open BandLowerDependenciesCm (Archived bounds requests info)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (bank Port Cascade keys)
open BandLowerArchiveDecodeCm (putLower)

set_option maxHeartbeats 2800000
set_option maxRecDepth 28000

private def archiveLink : Link Cascade Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

def driven (route : Block Cascade) :=
  (archiveLink.subcall route).draw.seq BandDemandTargetMountCm.block

theorem routed {route : Block Cascade} {before released : Store Cascade Cell} {routeWork : ℕ}
    (ran : route.Exec before released routeWork)
    (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (band : Window) (rs : List (List ℕ))
    (source : released CascadeTerminalWireCm.resultRequests = Emit.stream (AnchorBandBody.codeWidth rs) rs 0)
    (codedWidth : released CascadeTerminalWireCm.resultWidth = tape (num (AnchorBandBody.codeWidth rs)))
    {stream : Stream} {old new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : CorrectedBandAllLabelsCm.Trace s is stream (windows band (keys rs)) old new report coins work) :
    report.length = (keys rs).length ∧ Draw.Covers stream 0 coins ∧
      (driven route).Exec (bank before (CorrectedBandTargetQueueCm.input s is []
        (CorrectedArchiveLedgerAppendCm.stream old).reverse) (suffix band) [] [])
        (bank released (CorrectedBandTargetQueueCm.input s is []
          (CorrectedArchiveLedgerAppendCm.stream new).reverse) (suffix band) [] [])
        coins (routeWork + 1 + (BandDemandTargetMountCm.price band rs + 1 + (work + 1))) := by
  let q := CorrectedBandTargetQueueCm.input s is [] (CorrectedArchiveLedgerAppendCm.stream old).reverse
  have delivered := archiveLink.subrun ran (m := bank before q (suffix band) [] [])
    (s := bank released q (suffix band) [] [])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | e)) h
      · cases h
      · rfl
      · cases e <;> rfl)
  obtain ⟨count, fair, completed⟩ := BandDemandTargetMountCm.run released s is band rs source codedWidth trace
  exact ⟨count, fair, by simpa only [driven, List.nil_append] using delivered.draw.seq completed⟩

def block := driven BandLowerArchiveDecodeCm.block

@[expose] def before (carrier : Store AnchorBandBody.Tape Cell) (oldWidth lower upper : ℕ)
    (entries : List (ℕ × Archived)) : Store Cascade Cell :=
  BandLowerDependenciesCm.bank
    (putLower carrier (MaterializedLedgerDecode.frame oldWidth (BandLowerArchiveDecodeCm.archives entries)))
    (tape (Survey.state (bounds lower upper) 0 0)) [] []

@[expose] def released (carrier : Store AnchorBandBody.Tape Cell) (lower upper : ℕ)
    (entries : List (ℕ × Archived)) : Store Cascade Cell :=
  let rows := entries.map Prod.snd
  let rs := requests lower upper rows
  let w := AnchorBandBody.codeWidth rs
  BandLowerDependenciesCm.bank (putLower carrier []) (tape (info lower upper rows).h) (tape (num w))
    (Emit.stream w rs 0)

@[expose] def releaseFee (oldWidth lower upper limit : ℕ) (entries : List (ℕ × Archived)) :=
  8 * (MaterializedLedgerDecode.frame oldWidth (BandLowerArchiveDecodeCm.archives entries)).length + 2 + 1 +
    MaterializedLedgerDecode.steps oldWidth (BandLowerArchiveDecodeCm.segments entries) + 1 +
    BandLowerDependenciesCm.price lower upper (entries.map Prod.snd) limit

theorem prior_archives (carrier : Store AnchorBandBody.Tape Cell) (oldWidth lower upper limit : ℕ)
    (entries : List (ℕ × Archived)) (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) (band : Window)
    (contextFits : TreeIO.width (bounds lower upper) ≤ limit)
    (countFits : entries.length.size ≤ limit)
    (localFits : ∀ entry ∈ entries, TreeIO.width entry.2.tree ≤ limit ∧
      Survey.wr (entry.2.labels lower upper) ≤ limit ∧
      BandLowerDependenciesCm.quote lower upper entry.2 ≤ limit)
    {stream : Stream} {old new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : CorrectedBandAllLabelsCm.Trace s is stream
      (windows band (keys (requests lower upper (entries.map Prod.snd)))) old new report coins work) :
    let rs := requests lower upper (entries.map Prod.snd)
    report.length = (keys rs).length ∧ Draw.Covers stream 0 coins ∧
      block.Exec (bank (before carrier oldWidth lower upper entries) (CorrectedBandTargetQueueCm.input s is []
        (CorrectedArchiveLedgerAppendCm.stream old).reverse) (suffix band) [] [])
        (bank (released carrier lower upper entries) (CorrectedBandTargetQueueCm.input s is []
          (CorrectedArchiveLedgerAppendCm.stream new).reverse) (suffix band) [] [])
        coins (releaseFee oldWidth lower upper limit entries + 1 +
          (BandDemandTargetMountCm.price band rs + 1 + (work + 1))) := by
  intro rs
  have route := BandLowerArchiveDecodeCm.release_from_archive carrier oldWidth lower upper limit entries
    contextFits countFits localFits
  exact routed route s is band rs rfl rfl trace

end ArchiveDrivenBandCm

#print axioms ArchiveDrivenBandCm.prior_archives
