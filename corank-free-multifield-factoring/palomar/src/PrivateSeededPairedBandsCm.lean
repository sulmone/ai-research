/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PairedRuntimeBandQueueCm
public import PrivateSeededBandKeysCm
public import PrivateSeededRuntimeBandCm
import all PrivateSeededRuntimeBandCm
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm

public section

/-! Run actual private-seeded first-band targets and later bands with
the same paired target callback. Keep the first and later certificate
tapes separate, and mark failures only in later bands. -/
noncomputable section
namespace PrivateSeededPairedBandsCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedRuntimeBandQueueCm (Job core input schedule readFee)
open CappedPrivateDescendantDemandCm (Record)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)
open PrivateSeededRuntimeBandCm (seeds demandStamp)
open LaterBandTargetLatchCm (latch missed)
open PairedBandTargetQueueCm (Tag frames)
open private runtimeLink bandLink seedLink issue routed from PrivateSeededRuntimeBandCm
open CorrectedRuntimeBandQueueCm (rolledFee)
open private loaded rolled roll from CorrectedRuntimeBandQueueCm

set_option maxHeartbeats 4300000
set_option maxRecDepth 36000

inductive Extra where | spare | firstKeys | laterKeys | failure
  deriving DecidableEq

@[expose] instance : Fintype Extra := ⟨{.spare, .firstKeys, .laterKeys, .failure}, by
  intro i; cases i <;> simp⟩

abbrev Base := PrivateSeededRuntimeBandCm.Port
abbrev Port := Base ⊕ Extra

@[expose] def bank (base : Store Base Cell) (spare firstKeys laterKeys failure : List Cell) : Store Port Cell
  | .inl i => base i
  | .inr .spare => spare
  | .inr .firstKeys => firstKeys
  | .inr .laterKeys => laterKeys
  | .inr .failure => failure

@[expose] def failurePort : Port := .inr .failure
@[expose] def firstKeyPort : Port := .inr .firstKeys
@[expose] def laterKeyPort : Port := .inr .laterKeys

theorem first_key_tape (base : Store Base Cell) (spare firstKeys laterKeys failed : List Cell) :
    bank base spare firstKeys laterKeys failed firstKeyPort = firstKeys := by rfl

theorem later_key_tape (base : Store Base Cell) (spare firstKeys laterKeys failed : List Cell) :
    bank base spare firstKeys laterKeys failed laterKeyPort = laterKeys := by rfl

private def baseLink : Link Base Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def firstLink : Link PairedBandTargetQueueCm.Port Port where
  toSlot
    | .inl i => some (.inl (.inr (.inl (.inr (.inl (.inr (.inl i)))))))
    | .inr (.inl ()) => some (.inr .spare)
    | .inr (.inr (.inl ())) => some firstKeyPort
    | .inr (.inr (.inr ())) => some failurePort
  fromSlot
    | .inl (.inr (.inl (.inr (.inl (.inr (.inl i)))))) => some (.inl i)
    | .inr .spare => some (.inr (.inl ()))
    | .inr .firstKeys => some (.inr (.inr (.inl ())))
    | .inr .failure => some (.inr (.inr (.inr ())))
    | _ => none
  forward := by rintro (_ | (u | (v | k))) j h
                · cases h; rfl
                · cases u; cases h; rfl
                · cases v; cases h; rfl
                · cases k; cases h; rfl
  backward := by
    rintro ((_ | ((_ | (next | _)) | _)) | e) i h
    · cases h
    · cases h
    · rcases next with (_ | (_ | _))
      · cases h
      · cases h; rfl
      · cases h
    · cases h
    · cases h
    · cases e <;> cases h <;> rfl

private def laterLink : Link PairedRuntimeBandQueueCm.Port Port where
  toSlot
    | .inl i => some (.inl (.inr i))
    | .inr (.inl ()) => some (.inr .spare)
    | .inr (.inr (.inl ())) => some laterKeyPort
    | .inr (.inr (.inr ())) => some failurePort
  fromSlot
    | .inl (.inr i) => some (.inl i)
    | .inr .spare => some (.inr (.inl ()))
    | .inr .laterKeys => some (.inr (.inr (.inl ())))
    | .inr .failure => some (.inr (.inr (.inr ())))
    | _ => none
  forward := by rintro (_ | (u | (v | k))) j h
                · cases h; rfl
                · cases u; cases h; rfl
                · cases v; cases h; rfl
                · cases k; cases h; rfl
  backward := by
    rintro ((_ | _) | e) i h
    · cases h
    · cases h; rfl
    · cases e <;> cases h <;> rfl

private def load := runtimeLink.subcall CorrectedRuntimeBandQueueCm.readSchedule
private def mount := bandLink.subcall BandDemandTargetMountCm.prepare
private def before := (load.seq issue).seq mount
private def after := runtimeLink.subcall roll

def first := (((baseLink.subcall before).draw.seq (firstLink.drawSub (PairedBandTargetQueueCm.block false))).seq
  (baseLink.subcall after).draw)

def block := first.seq (laterLink.drawSub PairedRuntimeBandQueueCm.block)

def capped (P : Draw.Block Pair.Port) (field : T) :=
  (baseLink.drawSub (seedLink.drawSub (CappedPrivateFirstBandCm.block P field))).seq block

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

@[expose] def firstFee {N : ℕ} (j : Job) (xs : List (Record N)) (rows : List Public) (work : ℕ) :=
  let req := seeds j xs
  PrivateSeededBandKeysCm.firstFee j xs rows (work + 2 * (keys req).length)

theorem first_reached {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (xs : List (Record N)) (hist prov early late : List Cell)
    {w : Stream} {frontier : List Public} {report : List Bool} {certified : List Tag} {coins : List Bool} {work : ℕ}
    (trace : PairedBandTargetQueueCm.Trace s is w (windows j.band (keys (seeds j xs))) [] frontier report certified coins work) :
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper xs
    Draw.Covers w 0 coins ∧
      first.Exec (bank (PrivateSeededRuntimeBandCm.bank place (input c s is (j :: js) [] hist prov)) [] early late [])
        (bank (PrivateSeededRuntimeBandCm.bank place
          (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov)))
          [] ((frames certified).reverse ++ early) late []) coins (firstFee j xs frontier work) := by
  intro place
  let req := seeds j xs
  let wd := tape (num (AnchorBandBody.codeWidth req))
  let requests := Emit.stream (AnchorBandBody.codeWidth req) req 0
  let start := PrivateSeededRuntimeBandCm.bank place (input c s is (j :: js) [] hist prov)
  let seen (cur digits demand : List Cell) := PrivateSeededRuntimeBandCm.bank place
    (CorrectedRuntimeBandQueueCm.bank (core c s is [] cur (tape j.context) (suffix j.band) digits demand)
      (schedule js) [.mark] hist prov)
  let loadedTarget := PrivateSeededRuntimeBandCm.bank place (active c s is j js req hist prov)
  have read := runtimeLink.subrun (loaded c s is j js [] hist prov) (m := start) (s := seen [] [] [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have issue := routed seed c s is j js xs hist prov
  let emitted := BandLowerDependenciesCm.bank c (tape j.context) wd requests
  have ready := BandDemandTargetMountCm.prepare_run emitted s is j.band req [] rfl rfl
  have physical := bandLink.subrun ready (m := seen [] wd requests) (s := loadedTarget)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | ((unused | (live | scratch)) | extra)) h
      · rfl
      · rfl
      · cases h
      · cases scratch; rfl
      · cases extra <;> rfl)
  have beforeRun := baseLink.subrun ((read.seq issue).seq physical)
    (m := bank start [] early late []) (s := bank loadedTarget [] early late [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | e) h; cases h; cases e <;> rfl)
  obtain ⟨_, fair, searched⟩ := PairedBandTargetQueueCm.reached s is false false trace early
  simp only [Bool.false_and, Bool.false_or] at searched
  let stamped := (frames certified).reverse ++ early
  have scanned := firstLink.drawRun searched (m := bank loadedTarget [] early late [])
    (s := bank (seen (stream frontier).reverse wd requests) [] stamped late [])
    (by rintro (_ | (u | (v | k))); rfl; cases u; rfl; cases v; rfl; cases k; rfl)
    (by rintro (_ | (u | (v | k))); rfl; cases u; rfl; cases v; rfl; cases k; rfl) (by
      rintro ((_ | ((unused | ((cascade | (target | extra)) | scratch)) | flags)) | e) h
      · rfl
      · rfl
      · rfl
      · cases h
      · cases extra <;> rfl
      · cases scratch; rfl
      · cases flags <;> rfl
      · cases e <;> first | rfl | cases h)
  have moved := runtimeLink.subrun
    (rolled c s is js [] (stream frontier).reverse (tape j.context) (suffix j.band) wd requests hist prov)
    (m := seen (stream frontier).reverse wd requests)
    (s := PrivateSeededRuntimeBandCm.bank place
      (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov)))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have afterRun := baseLink.subrun moved (m := bank (seen (stream frontier).reverse wd requests) [] stamped late [])
    (s := bank (PrivateSeededRuntimeBandCm.bank place
      (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov))) [] stamped late [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | e) h; cases h; cases e <;> rfl)
  have n : (windows j.band (keys req)).length = (keys req).length := List.length_map _
  rw [n] at scanned
  exact ⟨fair, by simpa only [first, before, after, load, mount, start, stamped, firstFee,
    PrivateSeededBandKeysCm.firstFee, req, wd, requests, List.nil_append, List.append_nil] using
    ((beforeRun.draw.seq scanned).seq afterRun.draw)⟩

theorem reached {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (xs : List (Record N)) (hist prov early late : List Cell)
    {w : Stream} {frontier final earlier : List Public} {report lateReport : List Bool}
    {firstTags laterTags : List Tag} {firstCoins tailCoins : List Bool}
    {tags : List Cell} {firstWork laterWork : ℕ}
    (firstBand : PairedBandTargetQueueCm.Trace s is w (windows j.band (keys (seeds j xs)))
      [] frontier report firstTags firstCoins firstWork)
    (remaining : PairedRuntimeBandQueueCm.Trace s is (Fair.drop firstCoins.length w) js frontier final earlier
      tags lateReport laterTags tailCoins laterWork) :
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper xs
    let done := bank (PrivateSeededRuntimeBandCm.bank place
      (input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
        (tags.reverse ++ (demandStamp j xs).reverse ++ prov))) []
      ((frames firstTags).reverse ++ early) ((frames laterTags).reverse ++ late) (latch (missed lateReport))
    Draw.Covers w 0 (firstCoins ++ tailCoins) ∧
      block.Exec (bank (PrivateSeededRuntimeBandCm.bank place (input c s is (j :: js) [] hist prov))
        [] early late []) done (firstCoins ++ tailCoins) (firstFee j xs frontier firstWork + 1 + (laterWork + 1)) ∧
      (done failurePort = [] ↔ ∀ b ∈ lateReport, b = true) := by
  intro place done
  obtain ⟨firstFair, ready⟩ := first_reached seed c s is j js xs hist prov early late firstBand
  obtain ⟨lastFair, ran⟩ := PairedRuntimeBandQueueCm.reached c s is remaining hist
    ((demandStamp j xs).reverse ++ prov) late false
  let firstRecords := (frames firstTags).reverse ++ early
  let before := PrivateSeededRuntimeBandCm.bank place
    (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov))
  have continued := laterLink.drawRun ran (m := bank before [] firstRecords late []) (s := done)
    (by rintro (_ | (u | (v | k))); rfl; cases u; rfl; cases v; rfl; cases k; rfl)
    (by
      rintro (i | (u | (v | k)))
      · change input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
          (tags.reverse ++ ((demandStamp j xs).reverse ++ prov)) i =
          input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
            (tags.reverse ++ (demandStamp j xs).reverse ++ prov) i
        rw [List.append_assoc]
      · cases u; rfl
      · cases v; rfl
      · cases k; rfl) (by
      rintro ((_ | _) | e) h
      · rfl
      · cases h
      · cases e <;> first | rfl | cases h)
  have fair : Draw.Covers w 0 (firstCoins ++ tailCoins) := Draw.covers_append.mpr
    ⟨firstFair, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp lastFair⟩
  exact ⟨fair, by simpa only [block, done, place, before, firstRecords, List.append_assoc] using (ready.seq continued),
    LaterBandTargetLatchCm.clear_iff lateReport⟩

@[expose] def guard (recover reject : Draw.Block Port) := Draw.Block.choose (fun view => (view failurePort).isNone) recover reject

theorem reject_before_recovery (recover reject : Draw.Block Port) {m out : Store Port Cell}
    {coins : List Bool} {work : ℕ} (marked : m failurePort = [.mark]) (ran : reject.Exec m out coins work) :
    (guard recover reject).Exec m out coins (work + 2) := by
  apply Draw.Block.choose_no (P := recover) (D := reject)
  · change (m failurePort).head?.isNone = false
    rw [marked]
    rfl
  · exact ran

end PrivateSeededPairedBandsCm

#print axioms PrivateSeededPairedBandsCm.reached
#print axioms PrivateSeededPairedBandsCm.reject_before_recovery
