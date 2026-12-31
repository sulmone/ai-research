/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideQualifiedMaskCm

public section

/-! The actual stock-range reader and reached first-narrow latch
feed the qualified mixed erasure mask without an intermediate
caller-provided demand or certificate tape. -/
noncomputable section
namespace WideErasureUseCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape width)
open CappedPrivateDescendantDemandCm (Record requests)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open BandLowerDependenciesCm (bounds)
open WideQualifiedMaskCm (Port bank)
open WideCompletionGateCm (eligible qualified)
open LaterBandTargetLatchCm (latch missed)
open PrivateCompletionMaskCm (Certificate)
open PrivateCompletionDictionaryCm (ReachedTag records frames)

set_option maxRecDepth 35000
set_option maxHeartbeats 5700000

private def readerLink : Link WideMainDemandCm.Port Port where
  toSlot p := some (.inr (.inl p))
  fromSlot | .inr (.inl p) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def gateLink : Link WideCompletionGateCm.Port Port where
  toSlot p := some (.inr (.inr (.inl p)))
  fromSlot | .inr (.inr (.inl p)) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|(_|_))) i h <;> cases h; rfl

private def reader := readerLink.subcall MainStockErasureRequestsCm.block
private def select := gateLink.subcall WideCompletionGateCm.block
def block := (reader.seq select).seq WideQualifiedMaskCm.block

theorem records_qualified {valid : ℕ→T→Prop} (wide narrow : List (ReachedTag valid)) (report : List Bool) :
    records (qualified report wide narrow) = qualified report (records wide) (records narrow) := by
  by_cases h : missed report <;> simp [qualified, eligible, h, records]

@[expose] def initialRequests (N lo : ℕ) (source : Store WideMainDemandCm.Base Cell) :=
  WideMainDemandCm.bank source (WideDemandDictionaryCm.bank
    (tape (Survey.state (bounds lo (FifthOwnRationalPopulation.rationalCutoff N)) 0 0)) [] [] []) []

@[expose] def finalRequests {N : ℕ} (lo : ℕ) (source : Store WideMainDemandCm.Base Cell) (rows : List (Record N)) :=
  let hi := FifthOwnRationalPopulation.rationalCutoff N
  WideMainDemandCm.bank source (WideDemandDictionaryCm.bank
    (tape (WideMainDemandCm.info lo hi rows).h) [] [] (Survey.records (requests lo hi rows) 0)) []

@[expose] def initialGate (wide narrow : List Certificate) (report : List Bool) :=
  WideCompletionGateCm.bank (frames wide).reverse (frames narrow).reverse (latch (missed report)) [] []

@[expose] def finalGate (wide narrow : List Certificate) (report : List Bool) :=
  WideCompletionGateCm.bank (frames wide).reverse (frames narrow).reverse (latch (missed report)) []
    (frames (qualified report wide narrow)).reverse

theorem reached {N : ℕ} {valid : ℕ→T→Prop} (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (source : Store WideMainDemandCm.Base Cell) (main : List (Record N))
    (wide narrow : List (ReachedTag valid)) (firstReport : List Bool) (lower firstLo firstHi w M : ℕ)
    (readMain : band (.inl (.inl CappedPrivateFirstBandCm.ledger)) =
      (batch (mainFrame firstLo firstHi) main).reverse)
    (sourceMain : source CappedPrivateDescendantBatchCm.descendantPort =
      (batch (mainFrame firstLo firstHi) main).reverse)
    (ctx : width (bounds lower (FifthOwnRationalPopulation.rationalCutoff N))≤M)
    (count : main.length.size≤M)
    (fitRaw : ∀ r∈main, width (mainFrame firstLo firstHi r)≤M ∧
      Survey.wr (mainKeys lower (FifthOwnRationalPopulation.rationalCutoff N) r)≤M ∧
      mainFee lower (FifthOwnRationalPopulation.rationalCutoff N) r≤M)
    (time : 30≤M)
    (rowWidth : Survey.largest (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main)≤w)
    (numericWidth : w≤M)
    (keyFit : ∀ k ∈ PrivateRadixQueriesCm.keys (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0,
      k<2^w)
    (ticketFit : (PrivateRadixQueriesCm.keys
      (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0).length≤2^w)
    (certFit : ∀ c ∈ records (qualified firstReport wide narrow),
      PrivateRadixQueriesCm.primeKey c.1<2^w ∧ width (PrivateCompletionDictionaryCm.record c)≤M) :
    let hi := FifthOwnRationalPopulation.rationalCutoff N
    let certs := records (qualified firstReport wide narrow)
    let req := requests lower hi main
    let clean := SuccessfulDescendantMaskCm.mask main certs lower hi
    let requests := finalRequests lower source main
    let gate := finalGate (records wide) (records narrow) firstReport
    ∃ last,
      let out := bank (SuccessfulDescendantMaskCm.result
        (WideQualifiedMaskCm.getLiveBase band
          (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last certs req)) clean) requests gate []
      block.Exec
        (bank (WideQualifiedMaskCm.startRadix band w [] []) (initialRequests N lower source)
          (initialGate (records wide) (records narrow) firstReport) [])
        out
        (MainStockErasureRequestsCm.fee firstLo firstHi M main+1+
          WideCompletionGateCm.fee (frames (records wide)).reverse (frames (records narrow)).reverse firstReport+1+
          (WideQualifiedMaskCm.setupFee req certs+1+DescendantInstalledRadixMaskCm.fee w M certs req+1+
            SuccessfulDescendantMaskCm.qualifyFee (batch (mainFrame firstLo firstHi) main)
              (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req) M)) ∧
      out WideQualifiedMaskCm.maskPort = bits clean ∧ out WideQualifiedMaskCm.countPort = Compact.bin (clean.count true) := by
  intro hi certs req clean requested gate
  let maskStart := WideQualifiedMaskCm.startRadix band w [] []
  let gateStart := initialGate (records wide) (records narrow) firstReport
  have a := readerLink.subrun (MainStockErasureRequestsCm.exec source lower firstLo firstHi M main sourceMain
    ctx count fitRaw) (m:=bank maskStart (initialRequests N lower source) gateStart [])
    (s:=bank maskStart requested gateStart [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|(_|u))) h; rfl; cases h; rfl; cases u; rfl)
  have filtered := WideCompletionGateCm.exec (frames (records wide)).reverse (frames (records narrow)).reverse firstReport
  rw [← WideCompletionGateCm.certificate_frames] at filtered
  have b := gateLink.subrun filtered (m:=bank maskStart requested gateStart [])
    (s:=bank maskStart requested gate [])
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|(_|(_|u))) h; rfl; rfl; cases h; cases u; rfl)
  have certRead : gate .result = (frames certs).reverse := by
    change (frames (qualified firstReport (records wide) (records narrow))).reverse = _
    rw [← records_qualified]
  obtain ⟨last, used, exactMask, exactCount⟩ := WideQualifiedMaskCm.mounted band requested gate main
    (qualified firstReport wide narrow) lower firstLo firstHi w M readMain rfl certRead time
    (fun r h => (fitRaw r h).1) rowWidth numericWidth keyFit ticketFit certFit
  exact ⟨last,(a.seq b).seq used,exactMask,exactCount⟩

end WideErasureUseCm

#print axioms WideErasureUseCm.reached
