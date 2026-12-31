/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateSeededRuntimeBandCm
public import CompletedBandKeyQueueCm
public import Batteries.Tactic.OpenPrivate
import all PrivateSeededRuntimeBandCm
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm

public section

/-! Run the actual private-seeded first band with success-key logging.
The normal later-band controller then inherits its reached frontier. -/
noncomputable section
namespace PrivateSeededBandKeysCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job core input schedule readFee)
open CappedPrivateDescendantDemandCm (Record)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)
open PrivateSeededRuntimeBandCm (seeds demandStamp)
open private runtimeLink bandLink seedLink issue routed
  from PrivateSeededRuntimeBandCm
open CorrectedRuntimeBandQueueCm (rolledFee)
open private loaded rolled roll from CorrectedRuntimeBandQueueCm

set_option maxHeartbeats 4200000
set_option maxRecDepth 34000

abbrev Seed := CappedPrivateFirstBandCm.Port
abbrev Base := PrivateSeededRuntimeBandCm.Port
abbrev Port := Base ⊕ Unit

@[expose] def bank (base : Store Base Cell) (successKeys : List Cell) : Store Port Cell :=
  Sum.elim base (fun _ => successKeys)

private def baseLink : Link Base Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def keyLink : Link CompletedBandKeyQueueCm.Port Port where
  toSlot
    | .inl i => some (.inl (.inr (.inl (.inr (.inl (.inr (.inl i)))))))
    | .inr () => some (.inr ())
  fromSlot
    | .inl (.inr (.inl (.inr (.inl (.inr (.inl i)))))) => some (.inl i)
    | .inr () => some (.inr ())
    | _ => none
  forward := by rintro (_ | u) j h; cases h; rfl; cases u; cases h; rfl
  backward := by rintro ((_ | ((_ | ((_ | (_ | _)) | _)) | _)) | u) i h <;> cases h <;> rfl

private def load := runtimeLink.subcall CorrectedRuntimeBandQueueCm.readSchedule
private def mount := bandLink.subcall BandDemandTargetMountCm.prepare
private def before := (load.seq issue).seq mount
private def after := runtimeLink.subcall roll

def first := (((baseLink.subcall before).draw.seq (keyLink.drawSub CompletedBandKeyQueueCm.block)).seq
  (baseLink.subcall after).draw)

def block := first.seq (baseLink.drawSub (runtimeLink.drawSub CorrectedRuntimeBandQueueCm.block))

private def active (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (req : List (List ℕ)) (hist prov : List Cell) :
    Store CorrectedRuntimeBandQueueCm.Port Cell :=
  let w := AnchorBandBody.codeWidth req
  let ctx := BandLowerDependenciesCm.bank c (tape j.context) (tape (num w)) (Emit.stream w req 0)
  let target := CorrectedBandTargetQueueCm.input s is (windows j.band (keys req)) []
  let next := BandDemandTargetMountCm.bank ctx target (suffix j.band) [] []
  CorrectedRuntimeBandQueueCm.bank
    (CorrectedLedgerNextBandCm.bank (CorrectedBandTargetQueueCm.input s is [] []) next [])
    (schedule js) [.mark] hist prov

@[expose] def firstFee {N : ℕ} (j : Job) (xs : List (Record N)) (rows : List Public) (charged : ℕ) :=
  let rs := seeds j xs
  let w := AnchorBandBody.codeWidth rs
  readFee j + 1 + PrivateSeededRuntimeBandCm.issueFee j xs + 1 + BandDemandTargetMountCm.price j.band rs + 1 +
    (charged + 1) + 1 + rolledFee [] (stream rows).reverse (tape j.context) (suffix j.band) (tape (num w))
      (Emit.stream w rs 0)

theorem first_reached {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (xs : List (Record N)) (hist prov log : List Cell)
    {w : Stream} {frontier : List Public} {report coins : List Bool} {work : ℕ}
    (trace : CorrectedBandAllLabelsCm.Trace s is w (windows j.band (keys (seeds j xs))) [] frontier report coins work) :
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper xs
    ∃ (tags : List CompletedBandKeyQueueCm.Tag) (charged : ℕ),
      tags.length = report.count true ∧ Draw.Covers w 0 coins ∧
      first.Exec (bank (PrivateSeededRuntimeBandCm.bank place (input c s is (j :: js) [] hist prov)) log)
        (bank (PrivateSeededRuntimeBandCm.bank place
          (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov)))
          ((CompletedBandKeyQueueCm.frames tags).reverse ++ log)) coins (firstFee j xs frontier charged) := by
  intro place
  let rs := seeds j xs
  let wd := tape (num (AnchorBandBody.codeWidth rs))
  let req := Emit.stream (AnchorBandBody.codeWidth rs) rs 0
  let start := PrivateSeededRuntimeBandCm.bank place (input c s is (j :: js) [] hist prov)
  let seen (cur digits demand : List Cell) := PrivateSeededRuntimeBandCm.bank place
    (CorrectedRuntimeBandQueueCm.bank (core c s is [] cur (tape j.context) (suffix j.band) digits demand)
      (schedule js) [.mark] hist prov)
  let loadedTarget := PrivateSeededRuntimeBandCm.bank place (active c s is j js rs hist prov)
  have a := runtimeLink.subrun (loaded c s is j js [] hist prov) (m := start) (s := seen [] [] [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have b := routed seed c s is j js xs hist prov
  let emitted := BandLowerDependenciesCm.bank c (tape j.context) wd req
  have ready := BandDemandTargetMountCm.prepare_run emitted s is j.band rs [] rfl rfl
  have c₀ := bandLink.subrun ready (m := seen [] wd req) (s := loadedTarget)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | ((unused | (live | temp)) | extra)) h
      · rfl
      · rfl
      · cases h
      · cases temp; rfl
      · cases extra <;> rfl)
  have beforeRun := baseLink.subrun ((a.seq b).seq c₀) (m := bank start log) (s := bank loadedTarget log)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  obtain ⟨tags, charged, count, _, fair, ran⟩ := CompletedBandKeyQueueCm.reached s is trace log
  let logged := (CompletedBandKeyQueueCm.frames tags).reverse ++ log
  have scanned := keyLink.drawRun ran (m := bank loadedTarget log) (s := bank (seen (stream frontier).reverse wd req) logged)
    (by rintro (_ | u); rfl; cases u; rfl) (by rintro (_ | u); rfl; cases u; rfl) (by
      rintro ((_ | ((unused | ((cascade | (target | extra)) | temp)) | flags)) | u) h
      · rfl
      · rfl
      · rfl
      · cases h
      · cases extra <;> rfl
      · cases temp; rfl
      · cases flags <;> rfl
      · cases u; cases h)
  have moved := runtimeLink.subrun
    (rolled c s is js [] (stream frontier).reverse (tape j.context) (suffix j.band) wd req hist prov)
    (m := seen (stream frontier).reverse wd req)
    (s := PrivateSeededRuntimeBandCm.bank place
      (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov)))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have afterRun := baseLink.subrun moved (m := bank (seen (stream frontier).reverse wd req) logged)
    (s := bank (PrivateSeededRuntimeBandCm.bank place
      (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov))) logged)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  exact ⟨tags, charged, count, fair, by simpa only [first, before, after, load, mount, start, logged, firstFee, rs, wd, req,
    List.nil_append, List.append_nil] using ((beforeRun.draw.seq scanned).seq afterRun.draw)⟩

theorem reached {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (xs : List (Record N)) (hist prov log : List Cell)
    {w : Stream} {frontier final earlier : List Public} {report firstCoins tailCoins : List Bool}
    {tags : List Cell} {firstWork laterWork : ℕ}
    (firstBand : CorrectedBandAllLabelsCm.Trace s is w (windows j.band (keys (seeds j xs)))
      [] frontier report firstCoins firstWork)
    (remaining : CorrectedRuntimeBandQueueCm.Trace s is (Fair.drop firstCoins.length w) js frontier final earlier
      tags tailCoins laterWork) :
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper xs
    ∃ (successes : List CompletedBandKeyQueueCm.Tag) (charged : ℕ),
      successes.length = report.count true ∧ Draw.Covers w 0 (firstCoins ++ tailCoins) ∧
      block.Exec (bank (PrivateSeededRuntimeBandCm.bank place (input c s is (j :: js) [] hist prov)) log)
        (bank (PrivateSeededRuntimeBandCm.bank place (input c s is [] (stream final).reverse
          ((stream earlier).reverse ++ hist) (tags.reverse ++ (demandStamp j xs).reverse ++ prov)))
          ((CompletedBandKeyQueueCm.frames successes).reverse ++ log))
        (firstCoins ++ tailCoins) (firstFee j xs frontier charged + 1 + (laterWork + 1)) := by
  intro place
  obtain ⟨successes, charged, count, firstFair, ready⟩ := first_reached seed c s is j js xs hist prov log firstBand
  obtain ⟨lastFair, ran⟩ := CorrectedRuntimeBandQueueCm.reached c s is remaining hist ((demandStamp j xs).reverse ++ prov)
  let logged := (CompletedBandKeyQueueCm.frames successes).reverse ++ log
  let before := PrivateSeededRuntimeBandCm.bank place
    (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov))
  let after := PrivateSeededRuntimeBandCm.bank place
    (input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
      (tags.reverse ++ ((demandStamp j xs).reverse ++ prov)))
  have tailRun := runtimeLink.drawRun ran (m := before) (s := after)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have continued := baseLink.drawRun tailRun (m := bank before logged) (s := bank after logged)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have fair : Draw.Covers w 0 (firstCoins ++ tailCoins) := Draw.covers_append.mpr
    ⟨firstFair, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp lastFair⟩
  exact ⟨successes, charged, count, fair, by simpa only [block, logged, before, after, place, List.append_assoc]
    using (ready.seq continued)⟩

def capped (P : Draw.Block Pair.Port) (field : T) :=
  (baseLink.drawSub (seedLink.drawSub (CappedPrivateFirstBandCm.block P field))).seq block

theorem from_capped {N : ℕ} (P : Draw.Block Pair.Port) (field : T)
    (initial : Store CappedPrivateFirstBandCm.Port Cell) (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (xs : List (Record N)) (hist prov log : List Cell)
    {w : Stream} {frontier final earlier : List Public} {report privateCoins firstCoins tailCoins : List Bool}
    {tags : List Cell} {privateWork firstWork laterWork : ℕ}
    (produced : (CappedPrivateFirstBandCm.block P field).Exec initial
      (CappedPrivateFirstBandCm.output seed j.lower j.upper xs) privateCoins privateWork)
    (privateFair : Draw.Covers w 0 privateCoins)
    (firstBand : CorrectedBandAllLabelsCm.Trace s is (Fair.drop privateCoins.length w)
      (windows j.band (keys (seeds j xs))) [] frontier report firstCoins firstWork)
    (remaining : CorrectedRuntimeBandQueueCm.Trace s is (Fair.drop firstCoins.length (Fair.drop privateCoins.length w))
      js frontier final earlier tags tailCoins laterWork) :
    ∃ (successes : List CompletedBandKeyQueueCm.Tag) (charged : ℕ),
      successes.length = report.count true ∧ Draw.Covers w 0 (privateCoins ++ (firstCoins ++ tailCoins)) ∧
      (capped P field).Exec (bank (PrivateSeededRuntimeBandCm.bank initial (input c s is (j :: js) [] hist prov)) log)
        (bank (PrivateSeededRuntimeBandCm.bank (CappedPrivateFirstBandCm.output seed j.lower j.upper xs)
          (input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
            (tags.reverse ++ (demandStamp j xs).reverse ++ prov)))
          ((CompletedBandKeyQueueCm.frames successes).reverse ++ log))
        (privateCoins ++ (firstCoins ++ tailCoins))
        (privateWork + 1 + (firstFee j xs frontier charged + 1 + (laterWork + 1))) := by
  let runtime := input c s is (j :: js) [] hist prov
  let before := PrivateSeededRuntimeBandCm.bank initial runtime
  let after := PrivateSeededRuntimeBandCm.bank (CappedPrivateFirstBandCm.output seed j.lower j.upper xs) runtime
  have delivered := seedLink.drawRun produced (m := before) (s := after) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | _) h <;> first | rfl | cases h)
  have stage := baseLink.drawRun delivered (m := bank before log) (s := bank after log)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  obtain ⟨successes, charged, count, fair, bands⟩ := reached seed c s is j js xs hist prov log firstBand remaining
  exact ⟨successes, charged, count,
    Draw.covers_append.mpr ⟨privateFair, by
      simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp fair⟩, stage.seq bands⟩

end PrivateSeededBandKeysCm

#print axioms PrivateSeededBandKeysCm.first_reached
#print axioms PrivateSeededBandKeysCm.reached
#print axioms PrivateSeededBandKeysCm.from_capped
