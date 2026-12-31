/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CappedPrivateFirstBandCm
public import CorrectedRuntimeBandQueueCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedRuntimeBandQueueCm
import all CappedPrivateFirstBandCm
import all CompactSourceTemplateCm

public section

/-! Run the first numerical band from the actual numbered private
descendant demands. Its reached archives become the later-band frontier. -/
noncomputable section
namespace PrivateSeededRuntimeBandCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CorrectedRuntimeBandQueueCm (Job core input schedule readFee)
open CappedPrivateDescendantDemandCm (Record)
open BandTargetWindowFramesCm (suffix windows)
open BandDemandTargetMountCm (keys)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedPrivateSurveyCm (Public)
open CorrectedRuntimeBandQueueCm (rolledFee)
open private loaded rolled roll demands widthPort from CorrectedRuntimeBandQueueCm

set_option maxHeartbeats 4000000
set_option maxRecDepth 34000

abbrev Seed := CappedPrivateFirstBandCm.Port
abbrev Runtime := CorrectedRuntimeBandQueueCm.Port
abbrev Port := Seed ⊕ Runtime

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (seed : Store Seed Cell) (runtime : Store Runtime Cell) : Store Port Cell := Sum.elim seed runtime

private def seedLink : Link Seed Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def runtimeLink : Link Runtime Port where
  toSlot i := some (.inr i)
  fromSlot | .inr i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def copy := Block.copy (Sum.inl CappedPrivateFirstBandCm.requestTape : Port) (.inr demands) Sum.inl_ne_inr

private def onceLink (src dst : Port) (different : src ≠ dst) : Link Once.Port Port where
  toSlot | .x => some src | .out => some dst
  fromSlot p := if p = src then some .x else if p = dst then some .out else none
  forward := by
    intro i p h
    cases i <;> cases h <;> simp [Ne.symm different]
  backward := by intro p i h; split_ifs at h <;> cases h <;> subst p <;> rfl

private def beforeLink := onceLink (.inl CappedPrivateFirstBandCm.headerTape) (.inr widthPort) Sum.inl_ne_inr
private def emitLink := onceLink (.inr widthPort) (.inr demands) (by nofun)

private def bandLink : Link BandDemandTargetMountCm.Port Port where
  toSlot i := some (.inr (.inl (.inr (.inl i))))
  fromSlot | .inr (.inl (.inr (.inl i))) => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | ((_ | (_ | _)) | _)) i h <;> cases h; rfl

private def header := beforeLink.subcall (Survey.Before.block false)
private def requests := emitLink.subcall (Wire.walk Emit.fast.code)
private def issue := (copy.seq header).seq requests

def first := (((runtimeLink.subcall CorrectedRuntimeBandQueueCm.readSchedule).draw.seq issue.draw).seq
  (bandLink.drawSub BandDemandTargetMountCm.block)).seq (runtimeLink.subcall roll).draw

def block := first.seq (runtimeLink.drawSub CorrectedRuntimeBandQueueCm.block)

def seeds {N : ℕ} (j : Job) (xs : List (Record N)) := CappedPrivateDescendantDemandCm.requests j.lower j.upper xs

def demandStamp {N : ℕ} (j : Job) (xs : List (Record N)) :=
  let rs := seeds j xs
  let w := AnchorBandBody.codeWidth rs
  BandProgressTapesCm.tagged (tape (num w)) (Emit.stream w rs 0)

def issueFee {N : ℕ} (j : Job) (xs : List (Record N)) :=
  let rs := seeds j xs
  let w := AnchorBandBody.codeWidth rs
  3 * (Survey.records rs 0).length + 4 + 1 + Survey.Before.cost false (CappedPrivateDescendantDemandCm.info j.lower j.upper xs).size +
    1 + Walk.price Emit.fast.code (Emit.fast.fee (Emit.cap w)) rs.length

private theorem routed {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    (j : Job) (js : List Job) (xs : List (Record N)) (hist prov : List Cell) :
    let rs := seeds j xs
    let w := AnchorBandBody.codeWidth rs
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper xs
    issue.Exec (bank place (CorrectedRuntimeBandQueueCm.bank
      (core c s is [] [] (tape j.context) (suffix j.band) [] []) (schedule js) [.mark] hist prov))
      (bank place (CorrectedRuntimeBandQueueCm.bank
        (core c s is [] [] (tape j.context) (suffix j.band) (tape (num w)) (Emit.stream w rs 0))
        (schedule js) [.mark] hist prov)) (issueFee j xs) := by
  intro rs w place
  let target (wd req : List Cell) := bank place (CorrectedRuntimeBandQueueCm.bank
    (core c s is [] [] (tape j.context) (suffix j.band) wd req) (schedule js) [.mark] hist prov)
  let numbered := Survey.records rs 0
  let view := CappedPrivateDescendantDemandCm.info j.lower j.upper xs
  have same : view.u = w := by
    change Emit.space xs.length (Survey.largest rs) = Emit.space rs.length (Survey.largest rs)
    rw [show rs.length = xs.length from List.length_map _]
  have preserved (p : Port) (firstWD firstReq secondWD secondReq : List Cell)
      (size : p = .inr widthPort → firstWD = secondWD)
      (needs : p = .inr demands → firstReq = secondReq) :
      target firstWD firstReq p = target secondWD secondReq p := by
    rcases p with (_ | (core | e))
    · rfl
    · rcases core with (prior | (next | spare))
      · rfl
      · rcases next with ((t | u) | q)
        · cases t with
          | inl a =>
            cases a <;> first | rfl | exact needs rfl
          | inr b =>
            cases b
            exact size rfl
        · cases u; rfl
        · rcases q with (i | extra)
          · rfl
          · cases extra <;> rfl
      · cases spare; rfl
    · cases e <;> rfl
  have a : copy.Exec (target [] []) (target [] numbered) (3 * numbered.length + 4) :=
    Block.copy_exec (.inl CappedPrivateFirstBandCm.requestTape : Port) (.inr demands) Sum.inl_ne_inr
      rfl rfl rfl (by
        intro p h
        exact preserved p _ _ _ _ (fun _ => rfl) (fun e => (h e).elim))
  have sized : (Survey.Before.block false).Exec (Once.bank (tape view.h) [])
      (Once.bank (tape view.h) (tape (num w))) (Survey.Before.cost false view.size) := by
    simpa only [Survey.Before.out, Bool.false_eq_true, ite_false, same] using Survey.Before.exec false view le_rfl
  have b := beforeLink.subrun sized (m := target [] numbered) (s := target (tape (num w)) numbered)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      intro p h
      refine preserved p _ _ _ _ ?_ (fun _ => rfl)
      intro eq
      subst p
      rw [beforeLink.forward Once.Port.out _ rfl] at h
      cases h)
  have d := emitLink.subrun (Wire.walk_run (Emit.compiled rs))
    (m := target (tape (num w)) numbered) (s := target (tape (num w)) (Emit.stream w rs 0))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      intro p h
      refine preserved p _ _ _ _ (fun _ => rfl) ?_
      intro eq
      subst p
      rw [emitLink.forward Once.Port.out _ rfl] at h
      cases h)
  exact (a.seq b).seq d

def firstFee {N : ℕ} (j : Job) (xs : List (Record N)) (rows : List Public) (work : ℕ) :=
  let rs := seeds j xs
  let w := AnchorBandBody.codeWidth rs
  readFee j + 1 + issueFee j xs + 1 + (BandDemandTargetMountCm.price j.band rs + 1 + (work + 1)) + 1 +
    rolledFee [] (stream rows).reverse (tape j.context) (suffix j.band) (tape (num w)) (Emit.stream w rs 0)

theorem seeded {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (xs : List (Record N)) (hist prov : List Cell)
    {w : Stream} {new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : CorrectedBandAllLabelsCm.Trace s is w (windows j.band (keys (seeds j xs))) [] new report coins work) :
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper xs
    Draw.Covers w 0 coins ∧
      first.Exec (bank place (input c s is (j :: js) [] hist prov))
        (bank place (input c s is js (stream new).reverse hist ((demandStamp j xs).reverse ++ prov)))
        coins (firstFee j xs new work) := by
  intro place
  let rs := seeds j xs
  let wd := tape (num (AnchorBandBody.codeWidth rs))
  let demand := Emit.stream (AnchorBandBody.codeWidth rs) rs 0
  let seen (cur : List Cell) (digits req : List Cell) := bank place (CorrectedRuntimeBandQueueCm.bank
    (core c s is [] cur (tape j.context) (suffix j.band) digits req) (schedule js) [.mark] hist prov)
  have opened := runtimeLink.subrun (loaded c s is j js [] hist prov)
    (m := bank place (input c s is (j :: js) [] hist prov)) (s := seen [] [] [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have a := routed seed c s is j js xs hist prov
  let emitted := BandLowerDependenciesCm.bank c (tape j.context) wd demand
  obtain ⟨_, fair, ran⟩ := BandDemandTargetMountCm.run emitted s is j.band rs rfl rfl trace
  have searched := bandLink.drawRun ran (m := seen [] wd demand) (s := seen (stream new).reverse wd demand)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | ((p | (q | u)) | e)) h
      · rfl
      · rfl
      · cases h
      · cases u; rfl
      · cases e <;> rfl)
  have advanced := runtimeLink.subrun
    (rolled c s is js [] (stream new).reverse (tape j.context) (suffix j.band) wd demand hist prov)
    (m := seen (stream new).reverse wd demand)
    (s := bank place (input c s is js (stream new).reverse hist ((demandStamp j xs).reverse ++ prov)))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  exact ⟨fair, by simpa only [first, firstFee, rs, wd, demand, List.nil_append, List.append_nil]
    using (((opened.draw.seq a.draw).seq searched).seq advanced.draw)⟩

theorem later {N : ℕ} (seed : Store CappedPrivateFirstBandCm.Base Cell)
    (c : Store AnchorBandBody.Tape Cell) (s : Store FreshSetupEntryCm.Tape Cell)
    (is : List ℕ) (j : Job) (js : List Job) (xs : List (Record N)) (hist prov : List Cell)
    {w : Stream} {frontier final earlier : List Public} {report firstCoins tailCoins : List Bool}
    {tags : List Cell} {firstWork laterWork : ℕ}
    (firstReached : CorrectedBandAllLabelsCm.Trace s is w (windows j.band (keys (seeds j xs)))
      [] frontier report firstCoins firstWork)
    (remaining : CorrectedRuntimeBandQueueCm.Trace s is (Fair.drop firstCoins.length w) js frontier final earlier
      tags tailCoins laterWork) :
    let place := CappedPrivateFirstBandCm.output seed j.lower j.upper xs
    Draw.Covers w 0 (firstCoins ++ tailCoins) ∧
      block.Exec (bank place (input c s is (j :: js) [] hist prov))
        (bank place (input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
          (tags.reverse ++ (demandStamp j xs).reverse ++ prov))) (firstCoins ++ tailCoins)
        (firstFee j xs frontier firstWork + 1 + (laterWork + 1)) := by
  intro place
  obtain ⟨firstFair, reached⟩ := seeded seed c s is j js xs hist prov firstReached
  obtain ⟨restFair, ran⟩ := CorrectedRuntimeBandQueueCm.reached c s is remaining hist ((demandStamp j xs).reverse ++ prov)
  have finished := runtimeLink.drawRun ran
    (m := bank place (input c s is js (stream frontier).reverse hist ((demandStamp j xs).reverse ++ prov)))
    (s := bank place (input c s is [] (stream final).reverse ((stream earlier).reverse ++ hist)
      (tags.reverse ++ ((demandStamp j xs).reverse ++ prov))))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) h <;> first | rfl | cases h)
  have fair : Draw.Covers w 0 (firstCoins ++ tailCoins) := Draw.covers_append.mpr
    ⟨firstFair, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp restFair⟩
  exact ⟨fair, by simpa only [block, List.append_assoc] using (reached.seq finished)⟩

end PrivateSeededRuntimeBandCm

#print axioms PrivateSeededRuntimeBandCm.seeded
#print axioms PrivateSeededRuntimeBandCm.later
