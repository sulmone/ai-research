/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HistoryDemandSurveyCm

public section

/-! Survey Main and archives history as contiguous numbered requests.
One width covers both lists, and empty receipts retain their ordinals. -/
noncomputable section
namespace HistoryDemandNumberedCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandLowerDependenciesCm (bounds)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee mainPrice publicPrice)

set_option maxRecDepth 28000
set_option maxHeartbeats 3100000

abbrev Port := Once.Port ⊕ Once.Port

@[expose] def bank (a b : Store Once.Port Cell) : Store Port Cell := Sum.elim a b

private def mainLink : Link Once.Port Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def publicLink : Link Once.Port Port where
  toSlot i := some (.inr i)
  fromSlot | .inr i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def catLink : Link Once.Port Port where
  toSlot | .x => some (.inl .out) | .out => some (.inr .out)
  fromSlot | .inl .out => some .x | .inr .out => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (p|p) i h <;> cases p <;> cases h <;> rfl

private def surveyMain := mainLink.subcall HistoryDemandSurveyCm.mainSurvey
private def surveyPublic := publicLink.subcall CorrectedPublicLowerDemandCm.survey
private def moveState := Block.move (.inl .x : Port) (.inr .x) (by nofun)
private def append := catLink.subcall Wire.Cat.block

def block := ((surveyMain.seq moveState).seq surveyPublic).seq append

@[expose] def requests {N : ℕ} (lo hi : ℕ) (main : List (Record N)) (archives : List Public) :=
  main.map (mainKeys lo hi) ++ CorrectedPublicLowerDemandCm.requests lo hi archives

@[expose] def info {N : ℕ} (lo hi : ℕ) (main : List (Record N)) (archives : List Public) : Survey.Before.Info :=
  ⟨main.length+archives.length, Survey.largest (requests lo hi main archives), bounds lo hi⟩

@[expose] def fee {N : ℕ} (lo hi M : ℕ) (main : List (Record N)) (archives : List Public) :=
  let m := main.map (mainKeys lo hi)
  let hdr := Survey.state (bounds lo hi) main.length (Survey.largest m)
  ((mainPrice M main.length + 1 + (4*width hdr+7)) + 1 + publicPrice M archives.length) + 1 +
    (2*(Survey.records m 0).length+2)

theorem run {N : ℕ} (lo hi firstLo firstHi M : ℕ) (main : List (Record N)) (archives : List Public)
    (contextFits : width (bounds lo hi) ≤ M)
    (countFits : (main.length+archives.length).size ≤ M)
    (mainFits : ∀ r ∈ main, width (mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (mainKeys lo hi r) ≤ M ∧ mainFee lo hi r ≤ M)
    (publicFits : ∀ r ∈ archives, width (CorrectedPublicLowerDemandCm.frame r) ≤ M ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels lo hi r) ≤ M ∧
      CorrectedPublicLowerDemandCm.quote lo hi r ≤ M) :
    block.Exec (bank (Once.bank (tape (Survey.state (bounds lo hi) 0 0)) (batch (mainFrame firstLo firstHi) main))
      (Once.bank [] (stream archives)))
      (bank (Once.bank [] []) (Once.bank (tape (info lo hi main archives).h)
        (Survey.records (requests lo hi main archives) 0))) (fee lo hi M main archives) := by
  let m := main.map (mainKeys lo hi)
  let p := CorrectedPublicLowerDemandCm.requests lo hi archives
  let header := tape (Survey.state (bounds lo hi) main.length (Survey.largest m))
  let initial := Once.bank (tape (Survey.state (bounds lo hi) 0 0)) (batch (mainFrame firstLo firstHi) main)
  let detached := Once.bank [] (stream archives)
  let early := Survey.records m 0
  let late := Survey.records p main.length
  let mainDone := Once.bank header early
  let left := Once.bank [] early
  let publicReady := Once.bank header (stream archives)
  let publicDone := Once.bank (tape (info lo hi main archives).h) late
  have short : main.length.size ≤ M := (Nat.size_le_size (by omega)).trans countFits
  have sized : Survey.largest m ≤ M := Survey.largest_le.mpr (by
    intro xs hit
    obtain ⟨r, live, rfl⟩ := List.mem_map.mp hit
    exact (mainFits r live).2.1)
  have scannedMain := HistoryDemandSurveyCm.main_run lo hi firstLo firstHi 0 0 M main contextFits
    (by simpa using short) (Nat.zero_le _) mainFits
  simp only [Nat.zero_add, Nat.zero_max] at scannedMain
  have a := mainLink.subrun scannedMain (m:=bank initial detached) (s:=bank mainDone detached)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have b := Block.move_exec (.inl .x : Port) (.inr .x) (by nofun)
    (m:=bank mainDone detached) (s:=bank left publicReady) (a:=header)
    rfl rfl rfl rfl (by rintro (q|q) hs hd <;> cases q <;> first | rfl | exact (hs rfl).elim | exact (hd rfl).elim)
  have scannedPublic := HistoryDemandSurveyCm.public_run lo hi main.length (Survey.largest m) M archives
    contextFits countFits sized publicFits
  have headerEq : (info lo hi main archives).h =
      Survey.state (bounds lo hi) (main.length+archives.length) (max (Survey.largest m) (Survey.largest p)) := by
    simp [info, requests, p, m, Survey.Before.Info.h, Survey.largest_append]
  have c := publicLink.subrun scannedPublic (m:=bank left publicReady) (s:=bank left publicDone)
    (fun _ => rfl) (by intro q; cases q <;> simp [publicDone, bank, Link.get, publicLink, headerEq, late, p])
    (by rintro (_|_) h <;> first | rfl | cases h)
  have dataEq : Survey.records (requests lo hi main archives) 0 = early++late := by
    simp [requests, early, late, m, p, Survey.records_append]
  have d := catLink.subrun (Wire.Cat.exec early late) (m:=bank left publicDone)
    (s:=bank (Once.bank [] []) (Once.bank (tape (info lo hi main archives).h)
      (Survey.records (requests lo hi main archives) 0)))
    (by intro q; cases q <;> rfl)
    (by intro q; cases q <;> first | rfl | exact dataEq.symm)
    (by rintro (q|q) h <;> cases q <;> first | rfl | cases h)
  simpa only [block, surveyMain, surveyPublic, moveState, append, fee, header, TreeIO.tape_len, early, m] using
    ((a.seq b).seq c).seq d

end HistoryDemandNumberedCm

#print axioms HistoryDemandNumberedCm.run
