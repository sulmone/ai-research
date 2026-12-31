/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CappedPrivateDescendantDemandCm
public import CorrectedPublicLowerDemandCm
public import BitTapePackWire
import all BitTapePackWire
import all CorrectedPublicLowerDemandCm
import all CappedPrivateDescendantDemandCm

public section

/-! Refilter the original Main receipts at the current bounds. Then
continue the same numbered survey over all earlier public archives. -/
noncomputable section
namespace HistoryDemandSurveyCm

open BitTape BitXCode BitYCost BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open BandLowerDependenciesCm (bounds)

set_option maxRecDepth 31000
set_option maxHeartbeats 3600000

@[expose] def mainFrame {N : ℕ} (firstLo firstHi : ℕ) (r : Record N) :=
  CappedPrivateDescendantDemandCm.frame firstLo firstHi r

@[expose] def mainKeys {N : ℕ} (lo hi : ℕ) (r : Record N) := PrivateDescendantTagsCm.keys lo hi r.2

@[expose] def mainCode : T :=
  .pair (T.app (.literal PrivateDescendantTagsCm.program) (.mk T.arg.fst T.arg.snd.fst) |>.fst.snd) .nil

@[expose] def mainFee {N : ℕ} (lo hi : ℕ) (r : Record N) :=
  PrivateDescendantTagsCm.cost lo hi r.2 + 15

theorem main_counted {N : ℕ} (lo hi firstLo firstHi : ℕ) (r : Record N) :
    Call mainCode (.pair (bounds lo hi) (mainFrame firstLo firstHi r))
      (BitYPrivate.listTree num (mainKeys lo hi r)) (mainFee lo hi r) := by
  apply Call.body
  let body := (T.app (.literal PrivateDescendantTagsCm.program) (.mk T.arg.fst T.arg.snd.fst)).fst.snd
  let env := TreeIO.frame body (.pair (bounds lo hi) (mainFrame firstLo firstHi r)) .nil
  have x : Within .arg env (.pair (bounds lo hi) (mainFrame firstLo firstHi r)) 2 := .arg
  have run := (PrivateDescendantTagsCm.counted lo hi r.1 r.2).run Within.literal (x.left.mk x.right.left)
  have budget : 1+(2+1+(2+1+1)+1)+PrivateDescendantTagsCm.cost lo hi r.2+1+1+1 ≤ mainFee lo hi r := by
    unfold mainFee
    omega
  exact run.left.right.mono budget


@[expose] def mainSurvey := Wire.walk (Survey.solver mainCode).code

@[expose] def mainPrice (M n : ℕ) :=
  Walk.price (Survey.solver mainCode).code ((Survey.solver mainCode).fee (Survey.cap M)) n

@[expose] def publicPrice (M n : ℕ) :=
  Walk.price (Survey.solver CorrectedPublicLowerDemandCm.program).code
    ((Survey.solver CorrectedPublicLowerDemandCm.program).fee (Survey.cap M)) n

theorem main_run {N : ℕ} (lo hi firstLo firstHi i d M : ℕ) (rs : List (Record N))
    (contextFits : width (bounds lo hi) ≤ M) (countFits : (i+rs.length).size ≤ M)
    (measuredFits : d ≤ M)
    (fits : ∀ r ∈ rs, width (mainFrame firstLo firstHi r) ≤ M ∧
      Survey.wr (mainKeys lo hi r) ≤ M ∧ mainFee lo hi r ≤ M) :
    let ks := rs.map (mainKeys lo hi)
    mainSurvey.Exec (Once.bank (tape (Survey.state (bounds lo hi) i d)) (batch (mainFrame firstLo firstHi) rs))
      (Once.bank (tape (Survey.state (bounds lo hi) (i+rs.length) (max d (Survey.largest ks))))
        (Survey.records ks i)) (mainPrice M rs.length) := by
  intro ks
  apply Wire.walk_run
  exact Survey.run (p:=mainCode) (mainFrame firstLo firstHi) (mainKeys lo hi) rs
    contextFits countFits measuredFits (fun r h =>
      ⟨(fits r h).1, (fits r h).2.1, mainFee lo hi r, (fits r h).2.2, main_counted lo hi firstLo firstHi r⟩)

theorem public_run (lo hi i d M : ℕ) (rs : List Public)
    (contextFits : width (bounds lo hi) ≤ M) (countFits : (i+rs.length).size ≤ M)
    (measuredFits : d ≤ M)
    (fits : ∀ r ∈ rs, width (CorrectedPublicLowerDemandCm.frame r) ≤ M ∧
      Survey.wr (CorrectedPublicLowerDemandCm.labels lo hi r) ≤ M ∧
      CorrectedPublicLowerDemandCm.quote lo hi r ≤ M) :
    let ks := CorrectedPublicLowerDemandCm.requests lo hi rs
    CorrectedPublicLowerDemandCm.survey.Exec
      (Once.bank (tape (Survey.state (bounds lo hi) i d)) (stream rs))
      (Once.bank (tape (Survey.state (bounds lo hi) (i+rs.length) (max d (Survey.largest ks))))
        (Survey.records ks i)) (publicPrice M rs.length) := by
  intro ks
  apply Wire.walk_run
  rw [← CorrectedPublicLowerDemandCm.chronological]
  exact Survey.run (p:=CorrectedPublicLowerDemandCm.program)
    CorrectedPublicLowerDemandCm.frame (CorrectedPublicLowerDemandCm.labels lo hi) rs
    contextFits countFits measuredFits (fun r h =>
      ⟨(fits r h).1, (fits r h).2.1, CorrectedPublicLowerDemandCm.quote lo hi r,
        (fits r h).2.2, CorrectedPublicLowerDemandCm.project lo hi r⟩)

end HistoryDemandSurveyCm

#print axioms HistoryDemandSurveyCm.main_run
#print axioms HistoryDemandSurveyCm.public_run
