/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateSeededPairedBandsCm
public import Batteries.Tactic.OpenPrivate
import all PrivateSeededPairedBandsCm
public import PrivateSeededRuntimeBandCm
import all PrivateSeededRuntimeBandCm
public import CorrectedRuntimeBandQueueCm
import all CorrectedRuntimeBandQueueCm

public section

/-! Report first-narrow misses on a reached latch. The solver may
continue with ordinary Main erasure after the latch has been saved. -/
noncomputable section
namespace FirstNarrowMissCm

open BitTape hiding load mount
open BitXCode BitTape.Packing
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
open PrivateSeededPairedBandsCm (bank firstFee)
open private before after baseLink firstLink load mount active from PrivateSeededPairedBandsCm
open private runtimeLink bandLink routed from PrivateSeededRuntimeBandCm
open private loaded rolled from CorrectedRuntimeBandQueueCm

set_option maxHeartbeats 4300000
set_option maxRecDepth 35000

def first := (((baseLink.subcall before).draw.seq
  (firstLink.drawSub (PairedBandTargetQueueCm.block true))).seq (baseLink.subcall after).draw)

theorem reached {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (xs : List (Record N)) (hist prov early late : List Cell)
    {w : Stream} {frontier : List Public} {report : List Bool} {certified : List Tag} {coins : List Bool} {work : ℕ}
    (trace : PairedBandTargetQueueCm.Trace s is w (windows j.band (keys (seeds j xs))) [] frontier report certified coins work) :
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper xs
    Draw.Covers w 0 coins ∧
      first.Exec (bank (PrivateSeededRuntimeBandCm.bank place (input c s is (j :: js) [] hist prov)) [] early late [])
        (bank (PrivateSeededRuntimeBandCm.bank place
          (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov)))
          [] ((frames certified).reverse ++ early) late (latch (missed report))) coins (firstFee j xs frontier work) := by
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
  obtain ⟨_, fair, searched⟩ := PairedBandTargetQueueCm.reached s is true false trace early
  simp only [Bool.true_and, Bool.false_or] at searched
  let failed := latch (missed report)
  let stamped := (frames certified).reverse ++ early
  have scanned := firstLink.drawRun searched (m := bank loadedTarget [] early late [])
    (s := bank (seen (stream frontier).reverse wd requests) [] stamped late failed)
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
  have afterRun := baseLink.subrun moved (m := bank (seen (stream frontier).reverse wd requests) [] stamped late failed)
    (s := bank (PrivateSeededRuntimeBandCm.bank place
      (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov))) [] stamped late failed)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | e) h; cases h; cases e <;> rfl)
  have n : (windows j.band (keys req)).length = (keys req).length := List.length_map _
  rw [n] at scanned
  exact ⟨fair, by simpa only [first, before, after, load, mount, start, stamped, failed, firstFee,
    PrivateSeededBandKeysCm.firstFee, req, wd, requests, List.nil_append, List.append_nil] using
    ((beforeRun.draw.seq scanned).seq afterRun.draw)⟩

end FirstNarrowMissCm

#print axioms FirstNarrowMissCm.reached
