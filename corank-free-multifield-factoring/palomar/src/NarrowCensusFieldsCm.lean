/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusReuseCm
public import BitTapeOrderWord
public import Batteries.Tactic.OpenPrivate
import all BitTapeOrderWord
public import NarrowCensusFieldMountCm
import all NarrowCensusFieldMountCm
import all NarrowCensusReuseCm

public section

/-! Reuse one reached rational census for every framed field request.
Only the algebraic sweep consumes fair bits. -/
noncomputable section
namespace NarrowCensusFieldsCm

open BitTape BitXCode BitTape.Packing
open BitTape.Order
open TreeIO (tape width state)
open NarrowCensusFieldMountCm (Census store)
open ExpandedRadixRecoveryCm (injection)
open private blankFrames from NarrowCensusFieldMountCm

set_option maxRecDepth 35500
set_option maxHeartbeats 6200000
set_option synthInstance.maxSize 100000

abbrev Reuse := NarrowCensusFieldMountCm.Tape
abbrev Tape := Reuse ⊕ Unit

local instance : DecidableEq Tape := Classical.decEq _

@[expose] def bank (work : Store Reuse Cell) (jobs : List Cell) : Store Tape Cell :=
  Sum.elim work (fun _=>jobs)

@[expose] def jobsAt : Tape := .inr ()
@[expose] def censusAt : Tape := .inl (.inl NarrowCarrierRankWalkCm.archive)
@[expose] def archivesAt : Tape := .inl (.inr (.inr (.inl .out)))
private def templateAt : Tape := .inl (.inr (.inr (.inr false)))

def idle (c : Store Census Cell) (jobs prior : List Cell) : Store Tape Cell :=
  bank (store c blankFrames (Sum.elim (Walk.bank [] [] prior [] []) (fun _=>[]))) jobs

private def readPort : Add.Port→Tape
  | .x => jobsAt
  | .y => templateAt
  | .out => .inl (.inr (.inr (.inr true)))

private def readLink := injection readPort (by
  intro i j h
  cases i <;> cases j <;> cases h <;> rfl)

private def reuseLink : Link Reuse Tape where
  toSlot p := some (.inl p)
  fromSlot | .inl p=>some p | _=>none
  forward := by intro _ _ h; cases h; rfl
  backward := by rintro (_|u) _ h; cases h; rfl; cases h

private def load := readLink.subcall (Stream.Shift.action (.read false))
private def reset := Block.clear templateAt

@[expose] def loadFee (field : T) := 2*width field+2
@[expose] def resetFee (field : T) := (tape field).length+2

def lap (screen : Draw.Block Pair.Port) :=
  (load.draw.seq (reuseLink.drawSub (NarrowCensusReuseCm.block screen))).seq reset.draw

def block (screen : Draw.Block Pair.Port) := (lap screen).again jobsAt

@[expose] def fee (xs : List T) (field : T) (work : ℕ) :=
  loadFee field+1+NarrowCensusReuseCm.fee xs work+1+resetFee field

private theorem readField (field : T) (rest : List Cell) :
    (Stream.Shift.action (.read false)).Exec (Add.bank (segment field++rest) [] [])
      (Add.bank rest (tape field) []) (loadFee field) := by
  let bs := TreeIO.word field
  have down := Stream.Shift.read false bs rest [] []
  simp only [Stream.Shift.saving,Bool.false_eq_true,ite_false,List.append_nil] at down
  have up := Stream.Shift.back rest [] [] ((bits bs).reverse)
  have both := down.trans up
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,List.length_map,bits] at both
  have size : bs.length=width field := by
    simpa only [TreeIO.tape,bits,List.length_map,bs] using TreeIO.tape_len field
  have shape : segment field++rest=bits bs++ .last::rest := by
    simp only [Packing.segment,TreeIO.tape,bs,List.append_assoc,List.singleton_append]
  rw [shape, loadFee, ←size]
  exact (Stream.Shift.act both).mono (by omega)

theorem one {screen : Draw.Block Pair.Port} {field : T} {xs ys : List T} {w : Stream}
    {coins : List Bool} {work : ℕ}
    (c : Store Census Cell) (saved : c NarrowCarrierRankWalkCm.archive=FieldArchiveDecodeCm.archive xs)
    (rest prior : List Cell) (trace : NarrowCarrierSweepCm.Trace screen field xs ys w coins work) :
    (lap screen).Exec (idle c (segment field++rest) prior)
      (idle c rest (FieldArchiveDecodeCm.archive ys.reverse++prior)) coins (fee xs field work) ∧
      Draw.Covers w 0 coins := by
  let loaded := bank (NarrowCensusReuseCm.bankState c field prior) rest
  let next := FieldArchiveDecodeCm.archive ys.reverse++prior
  let checked := bank (NarrowCensusReuseCm.bankState c field next) rest
  have first := readLink.subrun (readField field rest) (m:=idle c (segment field++rest) prior)
    (s:=loaded) (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro ((_|(f|(p|b)))|u) off
      · rfl
      · rfl
      · cases p <;> rfl
      · cases b
        · change readLink.fromSlot (readPort .y)=none at off
          rw [readLink.forward .y (readPort .y) rfl] at off
          cases off
        · rfl
      · cases u
        change readLink.fromSlot (readPort .x)=none at off
        rw [readLink.forward .x (readPort .x) rfl] at off
        cases off)
  obtain ⟨screened,covered⟩ := NarrowCensusReuseCm.reached c saved prior trace
  have second := reuseLink.drawRun screened (m:=loaded) (s:=checked)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|u) h; cases h; cases u; rfl)
  have last := Block.clear_exec (m:=checked) (s:=idle c rest next) templateAt (a:=tape field) rfl rfl (by
      rintro ((_|(f|(p|b)))|u) off
      · rfl
      · rfl
      · cases p <;> rfl
      · cases b
        · exact (off rfl).elim
        · rfl
      · cases u; rfl)
  exact ⟨by simpa only [lap,load,reset,fee,resetFee,next,List.nil_append,List.append_nil] using
    (first.draw.seq second).seq last.draw,covered⟩

@[expose] def archives (groups : List (List T)) := FieldArchiveDecodeCm.archive groups.flatten.reverse

theorem archives_cons (head : List T) (rest : List (List T)) :
    archives (head::rest)=archives rest++FieldArchiveDecodeCm.archive head.reverse := by
  simp only [archives,List.flatten_cons,List.reverse_append,FieldArchiveDecodeCm.archive,List.flatMap_append]

inductive Trace (screen : Draw.Block Pair.Port) (census : List T) :
    List T → List (List T) → Stream → List Bool → ℕ → Prop
  | done (w : Stream) : Trace screen census [] [] w [] 0
  | next {field : T} {fields screened : List T} {groups : List (List T)} {w : Stream}
      {used later : List Bool} {work remaining : ℕ}
      (pass : NarrowCarrierSweepCm.Trace screen field census screened w used work)
      (tail : Trace screen census fields groups (Fair.drop used.length w) later remaining) :
      Trace screen census (field::fields) (screened::groups) w (used++later)
        (fee census field work+2+remaining)

theorem reached {screen : Draw.Block Pair.Port} {xs fields : List T} {groups : List (List T)}
    {w : Stream} {coins : List Bool} {paid : ℕ}
    (c : Store Census Cell) (saved : c NarrowCarrierRankWalkCm.archive=FieldArchiveDecodeCm.archive xs)
    (prior : List Cell) (trace : Trace screen xs fields groups w coins paid) :
    (block screen).Exec (idle c (batch id fields) prior) (idle c [] (archives groups++prior)) coins (paid+1) ∧
      Draw.Covers w 0 coins := by
  suffices reached : (lap screen).Travel jobsAt (idle c (batch id fields) prior)
      (idle c [] (archives groups++prior)) coins paid ∧ Draw.Covers w 0 coins by
    exact ⟨reached.1.exit rfl,reached.2⟩
  induction trace generalizing prior with
  | done w => exact ⟨Draw.Runs.refl _ _,trivial⟩
  | @next field fields screened groups w used later work remaining pass tail ih =>
    obtain ⟨ran,covered⟩ := one c saved (batch id fields) prior pass
    have head := ran.travel (i:=jobsAt) (by
      change Packing.segment field++batch id fields≠[]
      simp [Packing.segment])
    obtain ⟨next,fairNext⟩ := ih (FieldArchiveDecodeCm.archive screened.reverse++prior)
    have joined := head.trans next
    refine ⟨?_,Draw.covers_append.mpr ⟨covered,by
      simpa only [Nat.zero_add,Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp fairNext⟩⟩
    simpa only [batch,List.flatMap_cons,id_eq,archives_cons,List.append_assoc] using joined

theorem Trace.charges {screen : Draw.Block Pair.Port} {xs fields : List T} {groups : List (List T)}
    {w : Stream} {coins : List Bool} {paid : ℕ}
    (ran : Trace screen xs fields groups w coins paid) :
    ∃ work : List ℕ, work.length=fields.length ∧
      paid=(List.zipWith (fun f n=>fee xs f n+2) fields work).sum := by
  induction ran with
  | done => exact ⟨[],rfl,rfl⟩
  | @next field fields screened groups w used later work remaining pass rest ih =>
    obtain ⟨tail,size,cost⟩ := ih
    refine ⟨work::tail,by simp [size],?_⟩
    simp only [List.zipWith_cons_cons,List.sum_cons,cost]

theorem retained (c : Store Census Cell) (fields prior : List Cell) :
    idle c fields prior censusAt=c NarrowCarrierRankWalkCm.archive ∧
    idle c fields prior jobsAt=fields ∧ idle c fields prior archivesAt=prior :=
  ⟨rfl,rfl,rfl⟩

end NarrowCensusFieldsCm

#print axioms NarrowCensusFieldsCm.reached
