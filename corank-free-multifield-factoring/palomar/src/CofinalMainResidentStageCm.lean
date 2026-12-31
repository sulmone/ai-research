/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainCorrectedKeyCm
public import CofinalMainBoundsMountCm
public import Batteries.Tactic.OpenPrivate
import all CofinalMainResidentReadCm
import all CofinalMainCorrectedKeyCm
import all CofinalMainBoundsMountCm
import all BandLowerDependenciesCm

public section

/-! Open the reached Main field, install the corrected dispatch key,
and copy the first exact numerical band's limits into the signed
controller. The decoded band list stays resident for its later scan. -/
noncomputable section
namespace CofinalMainResidentStageCm

open BitTape BitXCode
open BitTape.Private.Entry (Setting)
open ExpandedRadixRecoveryCm (injection injection_off overlay overlay_at overlay_off)
open CofinalMainBoundsMountCm (project)
open CofinalMainSignedContextCm (keyPort boundsPort)
open MainSettledSettingCm (carry)
open MainActualResidentDispatchCm (Bound)
open MainResidentFloorDispatchCm (stored)
open MainRetimedMarkedReserveCm (plan)
open MainLevelTapeNumbersCm (B)
open ProbePlanNumbersCm (Query saved)
open TreeIO (tape)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 33000
set_option maxHeartbeats 7800000
set_option synthInstance.maxSize 130000

abbrev Core := CofinalMainBoundsMountCm.Core
abbrev Tape := CofinalMainBoundsMountCm.Tape

@[expose] def residentBank (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (ledger key bounds options flag : List Cell) : Store Core Cell :=
  fun p=>match p with
    | .inl i => CofinalMainSignedMountCm.bank source (CofinalMainSignedContextCm.blankQueue ledger) i
    | .inr (.inl .key) => key
    | .inr (.inl .bounds) => bounds
    | .inr (.inr i) => Pair.setup [] [] options flag i

@[expose] def bank (m : Store Core Cell) (jobs : T) : Store Tape Cell :=
  Sum.elim m (fun _=>tape jobs)

private def coreLink := injection (J:=Tape) Sum.inl (fun _ _ eq=>Sum.inl.inj eq)

def block :=
  ((coreLink.subcall CofinalMainResidentReadCm.block).seq
    (coreLink.subcall CofinalMainCorrectedKeyCm.block)).seq CofinalMainBoundsMountCm.block

def continuation : Draw.Block Tape := block.draw.seq (coreLink.drawSub CofinalMainSignedContextCm.block)

private theorem read_exact (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (ledger : List Cell) (options old : T) {price : ℕ}
    (run : let actual := CofinalMainResidentReadCm.core (residentBank source ledger [] [] (tape options) [])
      MainSettledAccessorCm.block.Exec (CompactSourcePlanCm.bank actual [] [] (tape options) [])
        (CompactSourcePlanCm.bank actual (tape old) [] [] [.bit true]) price) :
    CofinalMainResidentReadCm.block.Exec (residentBank source ledger [] [] (tape options) [])
      (residentBank source ledger (tape old) [] [] [.bit true]) price := by
  let m := residentBank source ledger [] [] (tape options) []
  let actual := CofinalMainResidentReadCm.core m
  let final := CompactSourcePlanCm.bank actual (tape old) [] [] [.bit true]
  obtain ⟨opened,_,_⟩ := CofinalMainResidentReadCm.reached_key m actual options old price run
    (fun _=>rfl) rfl rfl rfl rfl
  change CofinalMainResidentReadCm.block.Exec m (overlay CofinalMainResidentReadCm.reader m final) price at opened
  convert opened using 1
  funext p
  by_cases h : ∃ i, CofinalMainResidentReadCm.readerPort i=p
  · obtain ⟨i,rfl⟩ := h
    rw [overlay_at CofinalMainResidentReadCm.reader _ _ (i:=i) rfl]
    rcases i with (i|i)
    · rfl
    · cases i <;> rfl
  · have outside : CofinalMainResidentReadCm.reader.fromSlot p=none := by
      exact injection_off _ _ (fun i found=>h ⟨i,found⟩)
    rw [overlay_off CofinalMainResidentReadCm.reader _ _ outside]
    rcases p with (p|(p|p))
    · rfl
    · cases p
      · exact (h ⟨.inr .x,rfl⟩).elim
      · rfl
    · cases p
      · rfl
      · rfl
      · exact (h ⟨.inr .first,rfl⟩).elim
      · exact (h ⟨.inr .second,rfl⟩).elim

private theorem corrected_exact {k : ℕ} (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (ledger : List Cell) (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b)
    (tail former probes : T) (field : Setting k q.N)
    (bond : field.key=carry field.data former probes)
    (rates : q.tail.right.left=.pair (num a) (.pair (num b) tail))
    (savedPlan : source CofinalMainSignedMountCm.savedPlanPort=tape (saved q)) :
    let m := residentBank source ledger (tape field.key) [] [] [.bit true]
    let final := CofinalMainCorrectedKeyCm.installed q a b positive lo field probes
    CofinalMainCorrectedKeyCm.block.Exec m (residentBank source ledger (tape final.key) [] [] [])
      (CofinalMainCorrectedKeyCm.work m q a b positive lo field.key final.key) := by
  intro m final
  obtain ⟨ran,_⟩ := CofinalMainCorrectedKeyCm.executed m q a b positive lo tail former probes field
    bond rates rfl savedPlan rfl rfl rfl
  convert ran using 1
  funext p
  rcases p with (p|(p|p))
  · rfl
  · cases p <;> rfl
  · cases p <;> rfl

private theorem bounds_exact (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (ledger : List Cell) (key : T) (q : Stage3NumericMountCm.Query)
    (head : ScaleBandJobCm.Spec) (rest : List ScaleBandJobCm.Spec) :
    let jobs := ExactAuxJobListCm.output q (head::rest)
    let j := ExactAuxJobCodecCm.job q head
    CofinalMainBoundsMountCm.block.Exec
      (bank (residentBank source ledger (tape key) [] [] []) jobs)
      (bank (CofinalMainSignedContextCm.start source key j.lower j.upper ledger) jobs)
      (ResidentTreeProjectionCm.fee CofinalMainBoundsMountCm.path jobs) := by
  intro jobs j
  let m := bank (residentBank source ledger (tape key) [] [] []) jobs
  let after := ResidentTreeProjectionCm.bank RunBandPlanCm.emptyPair (tape jobs)
    (tape (BandLowerDependenciesCm.bounds j.lower j.upper))
  obtain ⟨ran,_,_⟩ := CofinalMainBoundsMountCm.mounted m q head rest rfl
    (by intro p; cases p <;> rfl) rfl
  change CofinalMainBoundsMountCm.block.Exec m (overlay project m after)
    (ResidentTreeProjectionCm.fee CofinalMainBoundsMountCm.path jobs) at ran
  convert ran using 1
  funext p
  by_cases h : ∃ i, CofinalMainBoundsMountCm.port i=p
  · obtain ⟨i,rfl⟩ := h
    rw [overlay_at project _ _ (i:=i) rfl]
    rcases i with (i|i)
    · cases i <;> rfl
    · cases i <;> rfl
  · have outside : project.fromSlot p=none := by
      exact injection_off _ _ (fun i found=>h ⟨i,found⟩)
    rw [overlay_off project _ _ outside]
    rcases p with ((p|(p|p))|p)
    · rfl
    · cases p with
      | key => rfl
      | bounds => exact (h ⟨.inr true,rfl⟩).elim
    · exact (h ⟨.inl p,rfl⟩).elim
    · rfl

theorem reached {k : ℕ} (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (ledger : List Cell) (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b)
    (tail former probes : T) (field : Setting k q.N)
    (bond : field.key=carry field.data former probes)
    (rates : q.tail.right.left=.pair (num a) (.pair (num b) tail))
    (savedPlan : source CofinalMainSignedMountCm.savedPlanPort=tape (saved q))
    (exact : Stage3NumericMountCm.Query) (head : ScaleBandJobCm.Spec) (rest : List ScaleBandJobCm.Spec)
    (readPrice : ℕ)
    (opened : let options := MainSettledSettingCm.options k former
      let state := CofinalMainResidentReadCm.core (residentBank source ledger [] [] (tape options) [])
      MainSettledAccessorCm.block.Exec (CompactSourcePlanCm.bank state [] [] (tape options) [])
        (CompactSourcePlanCm.bank state (tape field.key) [] [] [.bit true]) readPrice) :
    let options := MainSettledSettingCm.options k former
    let jobs := ExactAuxJobListCm.output exact (head::rest)
    let first := ExactAuxJobCodecCm.job exact head
    let s := MainCofinalLevelMountCm.query q a b positive lo
    let key := CofinalMainCorrectedKeyCm.installed q a b positive lo field probes
    let drivers := CofinalMainCorrectedKeyCm.selectors q a b positive lo
    let initial := bank (residentBank source ledger [] [] (tape options) []) jobs
    let final := bank (CofinalMainSignedContextCm.start source key.key first.lower first.upper ledger) jobs
    let keyWork := CofinalMainCorrectedKeyCm.work
      (residentBank source ledger (tape field.key) [] [] [.bit true]) q a b positive lo field.key key.key
    block.Exec initial final (readPrice+1+keyWork+1+ResidentTreeProjectionCm.fee CofinalMainBoundsMountCm.path jobs) ∧
      Bound (plan q.N (B s)) key drivers.1 drivers.2 (stored (plan q.N (B s)) probes) := by
  intro options jobs first s key drivers initial final keyWork
  let settled := bank (residentBank source ledger (tape field.key) [] [] [.bit true]) jobs
  let corrected := bank (residentBank source ledger (tape key.key) [] [] []) jobs
  have aside {left right : Store Core Cell} {p : Tape} (off : coreLink.fromSlot p=none) :
      bank left jobs p=bank right jobs p := by
    rcases p with (i|_)
    · cases (off.symm.trans (coreLink.forward i (.inl i) rfl))
    · rfl
  have opening := coreLink.subrun (read_exact source ledger options field.key opened) (m:=initial) (s:=settled)
    (fun _=>rfl) (fun _=>rfl) (fun _ off=>aside off)
  have installed := coreLink.subrun (corrected_exact source ledger q a b positive lo tail former probes
    field bond rates savedPlan) (m:=settled) (s:=corrected)
    (fun _=>rfl) (fun _=>rfl) (fun _ off=>aside off)
  have certificate := (CofinalMainCorrectedKeyCm.executed
    (residentBank source ledger (tape field.key) [] [] [.bit true]) q a b positive lo tail former probes field
    bond rates rfl savedPlan rfl rfl rfl).2
  exact ⟨(opening.seq installed).seq (bounds_exact source ledger key.key exact head rest),certificate⟩

theorem continued (source : Store CofinalMainSignedMountCm.Cofinal Cell)
    (ledger : List Cell) (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b)
    (tail former probes : T) {k : ℕ} (field : Setting k q.N)
    (bond : field.key=carry field.data former probes)
    (rates : q.tail.right.left=.pair (num a) (.pair (num b) tail))
    (savedPlan : source CofinalMainSignedMountCm.savedPlanPort=tape (saved q))
    (exact : Stage3NumericMountCm.Query) (head : ScaleBandJobCm.Spec) (rest : List ScaleBandJobCm.Spec)
    (readPrice : ℕ)
    (opened : let options := MainSettledSettingCm.options k former
      let state := CofinalMainResidentReadCm.core (residentBank source ledger [] [] (tape options) [])
      MainSettledAccessorCm.block.Exec (CompactSourcePlanCm.bank state [] [] (tape options) [])
        (CompactSourcePlanCm.bank state (tape field.key) [] [] [.bit true]) readPrice)
    (ordinal : ℕ) (latest : List Cell) {coins : List Bool} {clock : ℕ} :
    let options := MainSettledSettingCm.options k former
    let jobs := ExactAuxJobListCm.output exact (head::rest)
    let first := ExactAuxJobCodecCm.job exact head
    let key := CofinalMainCorrectedKeyCm.installed q a b positive lo field probes
    let initial := bank (residentBank source ledger [] [] (tape options) []) jobs
    let keyWork := CofinalMainCorrectedKeyCm.work
      (residentBank source ledger (tape field.key) [] [] [.bit true]) q a b positive lo field.key key.key
    let prepClock := readPrice+1+keyWork+1+ResidentTreeProjectionCm.fee CofinalMainBoundsMountCm.path jobs
    let next := CofinalMainSignedMountCm.finishStore source q.N first.lower first.upper ordinal key.key latest
    CofinalMainSignedMountCm.block.Exec
      (CofinalMainSignedMountCm.readyStore source q.N first.lower first.upper 0 key.key ledger)
      next coins clock →
    continuation.Exec initial
      (bank (CofinalMainSignedContextCm.bank next (tape key.key)
        (tape (BandLowerDependenciesCm.bounds first.lower first.upper))) jobs)
      coins (prepClock+1+(CofinalMainSignedContextCm.fare q key.key first.lower first.upper+1+clock)) := by
  intro options jobs first key initial keyWork prepClock next run
  have prep := (reached source ledger q a b positive lo tail former probes field bond rates savedPlan
    exact head rest readPrice opened).1
  have native := CofinalMainSignedContextCm.native_after_plan source q key.key first.lower first.upper
    ledger latest savedPlan run
  have same := coreLink.drawRun native
    (m:=bank (CofinalMainSignedContextCm.start source key.key first.lower first.upper ledger) jobs)
    (s:=bank (CofinalMainSignedContextCm.bank next (tape key.key)
      (tape (BandLowerDependenciesCm.bounds first.lower first.upper))) jobs)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) h
      · cases (h.symm.trans (coreLink.forward i (.inl i) rfl))
      · rfl)
  exact prep.draw.seq same

end CofinalMainResidentStageCm

#print axioms CofinalMainResidentStageCm.reached
#print axioms CofinalMainResidentStageCm.continued
