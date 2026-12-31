/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedQueueExportCm
public import WideErasureUseCm

public section

/-! Supply the actual wide certificate wire to the reached qualified
erasure block. The reached rule wire is retained in the export bank. -/
noncomputable section
namespace WideReachedErasureMountCm

open BitTape BitXCode BitTape.Packing
open TreeIO (width)
open CappedPrivateDescendantDemandCm (Record requests)
open HistoryDemandSurveyCm (mainFrame mainKeys mainFee)
open PrivateCompletionDictionaryCm (ReachedTag records frames)
open WideReachedQueueArchiveCm (Item certificates Valid reachedTags reached_records)

set_option maxRecDepth 35000
set_option maxHeartbeats 6700000
set_option synthInstance.maxSize 100000

abbrev Port := WideReachedQueueExportCm.Port ⊕ WideQualifiedMaskCm.Port
local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (e : Store WideReachedQueueExportCm.Port Cell)
    (m : Store WideQualifiedMaskCm.Port Cell) : Store Port Cell := Sum.elim e m

@[expose] def certAt : Port := .inl WideReachedQueueExportCm.certPort
@[expose] def gateAt : Port := .inr (.inr (.inr (.inl .wide)))
@[expose] def maskPort : Port := .inr WideQualifiedMaskCm.maskPort
@[expose] def countPort : Port := .inr WideQualifiedMaskCm.countPort

private def erasureLink : Link WideQualifiedMaskCm.Port Port where
  toSlot p := some (.inr p)
  fromSlot | .inr p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def transfer := Block.copy certAt gateAt (by nofun)
def block := transfer.seq (erasureLink.subcall WideErasureUseCm.block)

@[expose] def mixed {N : ℕ} (xs : List (Item N)) (narrow : ℕ→T→Prop) (p : ℕ) (t : T) :=
  Valid xs p t ∨ narrow p t

@[expose] def wideTags {N : ℕ} (xs : List (Item N)) (narrow : ℕ→T→Prop) : List (ReachedTag (mixed xs narrow)) :=
  (reachedTags xs).map fun x=>⟨x.prime,x.witness,Or.inl x.reached⟩

@[expose] def narrowTags {N : ℕ} (xs : List (Item N)) {narrow : ℕ→T→Prop}
    (tags : List (ReachedTag narrow)) : List (ReachedTag (mixed xs narrow)) :=
  tags.map fun x=>⟨x.prime,x.witness,Or.inr x.reached⟩

@[simp] theorem records_wide {N : ℕ} (xs : List (Item N)) (narrow : ℕ→T→Prop) :
    records (wideTags xs narrow)=certificates xs := by
  rw [←reached_records xs]
  unfold wideTags records
  rw [List.map_map]
  rfl

@[simp] theorem records_narrow {N : ℕ} (xs : List (Item N)) {narrow : ℕ→T→Prop}
    (tags : List (ReachedTag narrow)) : records (narrowTags xs tags)=records tags := by
  unfold narrowTags records
  rw [List.map_map]
  rfl

@[expose] def selected {N : ℕ} (xs : List (Item N)) {valid : ℕ→T→Prop}
    (narrow : List (ReachedTag valid)) (report : List Bool) :=
  WideCompletionGateCm.qualified report (certificates xs) (records narrow)

@[expose] def start (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (source : Store WideMainDemandCm.Base Cell) {valid : ℕ→T→Prop}
    (N lower w : ℕ) (narrow : List (ReachedTag valid)) (report : List Bool) :=
  WideQualifiedMaskCm.bank (WideQualifiedMaskCm.startRadix band w [] [])
    (WideErasureUseCm.initialRequests N lower source) (WideErasureUseCm.initialGate [] (records narrow) report) []

@[expose] def fee {N : ℕ} (lower firstLo firstHi w M : ℕ) (main : List (Record N))
    (xs : List (Item N)) {valid : ℕ→T→Prop} (narrow : List (ReachedTag valid)) (report : List Bool) :=
  let wide := (frames (certificates xs)).reverse
  let cs := selected xs narrow report
  let req := requests lower (FifthOwnRationalPopulation.rationalCutoff N) main
  3*wide.length+4+1+(MainStockErasureRequestsCm.fee firstLo firstHi M main+1+
    WideCompletionGateCm.fee wide (frames (records narrow)).reverse report+1+
    (WideQualifiedMaskCm.setupFee req cs+1+DescendantInstalledRadixMaskCm.fee w M cs req+1+
      SuccessfulDescendantMaskCm.qualifyFee (batch (mainFrame firstLo firstHi) main)
        (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions cs req) M))

theorem reached {N : ℕ} {valid : ℕ→T→Prop} (band : Store LiveDescendantRadixMaskCm.Live Cell)
    (source : Store WideMainDemandCm.Base Cell) (main : List (Record N)) (xs : List (Item N))
    (exported : Store WideReachedQueueExportCm.Port Cell)
    (haveWide : exported WideReachedQueueExportCm.certPort=(frames (certificates xs)).reverse)
    (narrow : List (ReachedTag valid)) (report : List Bool) (lower firstLo firstHi w M : ℕ)
    (readMain : band (.inl (.inl CappedPrivateFirstBandCm.ledger)) = (batch (mainFrame firstLo firstHi) main).reverse)
    (sourceMain : source CappedPrivateDescendantBatchCm.descendantPort = (batch (mainFrame firstLo firstHi) main).reverse)
    (ctx : width (BandLowerDependenciesCm.bounds lower (FifthOwnRationalPopulation.rationalCutoff N))≤M)
    (count : main.length.size≤M)
    (fitRaw : ∀ r∈main,width (mainFrame firstLo firstHi r)≤M ∧
      Survey.wr (mainKeys lower (FifthOwnRationalPopulation.rationalCutoff N) r)≤M ∧
      mainFee lower (FifthOwnRationalPopulation.rationalCutoff N) r≤M)
    (time : 30≤M)
    (rowWidth : Survey.largest (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main)≤w)
    (numericWidth : w≤M)
    (keyFit : ∀ k ∈ PrivateRadixQueriesCm.keys (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0,k<2^w)
    (ticketFit : (PrivateRadixQueriesCm.keys (requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) 0).length≤2^w)
    (certFit : ∀ c ∈ selected xs narrow report,
      PrivateRadixQueriesCm.primeKey c.1<2^w ∧ width (PrivateCompletionDictionaryCm.record c)≤M) :
    ∃ out, block.Exec (bank exported (start band source N lower w narrow report)) (bank exported out)
      (fee lower firstLo firstHi w M main xs narrow report) ∧
    let clean := SuccessfulDescendantMaskCm.mask main (selected xs narrow report) lower
      (FifthOwnRationalPopulation.rationalCutoff N)
    bank exported out maskPort=bits clean ∧ bank exported out countPort=Compact.bin (clean.count true) := by
  let b := WideQualifiedMaskCm.startRadix band w [] []
  let requests := WideErasureUseCm.initialRequests N lower source
  let g := WideErasureUseCm.initialGate (certificates xs) (records narrow) report
  have copied := Block.copy_exec certAt gateAt (by nofun)
    (m:=bank exported (start band source N lower w narrow report))
    (s:=bank exported (WideQualifiedMaskCm.bank b requests g []))
    (a:=(frames (certificates xs)).reverse) haveWide rfl rfl (by
      rintro (_|(_|(_|(i|_)))) h
      · rfl
      · rfl
      · rfl
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  have fits : ∀ c ∈ records (WideCompletionGateCm.qualified report (wideTags xs valid) (narrowTags xs narrow)),
      PrivateRadixQueriesCm.primeKey c.1<2^w ∧ width (PrivateCompletionDictionaryCm.record c)≤M := by
    simpa only [WideErasureUseCm.records_qualified,records_wide,records_narrow,selected] using certFit
  have h := WideErasureUseCm.reached band source main (wideTags xs valid) (narrowTags xs narrow) report
    lower firstLo firstHi w M readMain sourceMain ctx count fitRaw time rowWidth numericWidth keyFit ticketFit fits
  simp only [WideErasureUseCm.records_qualified,records_wide,records_narrow] at h
  obtain ⟨last,run,exactMask,exactCount⟩ := h
  let hi := FifthOwnRationalPopulation.rationalCutoff N
  let cs := selected xs narrow report
  let req := CappedPrivateDescendantDemandCm.requests lower hi main
  let clean := SuccessfulDescendantMaskCm.mask main cs lower hi
  let out := WideQualifiedMaskCm.bank (SuccessfulDescendantMaskCm.result
    (WideQualifiedMaskCm.getLiveBase band
      (DescendantInstalledRadixMaskCm.output LiveDescendantRadixMaskCm.blank w last cs req)) clean)
    (WideErasureUseCm.finalRequests lower source main)
    (WideErasureUseCm.finalGate (certificates xs) (records narrow) report) []
  have mounted := erasureLink.subrun run
    (m:=bank exported (WideQualifiedMaskCm.bank b requests g [])) (s:=bank exported out)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) hh; rfl; cases hh)
  exact ⟨_,copied.seq mounted,exactMask,exactCount⟩

end WideReachedErasureMountCm

#print axioms WideReachedErasureMountCm.reached
