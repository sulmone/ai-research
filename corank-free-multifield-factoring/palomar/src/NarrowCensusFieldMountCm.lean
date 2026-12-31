/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCarrierSweepCm

public section

/-! Connect the actual capped rational census to the sequential
algebraic sweep via its physical archive tape. -/
noncomputable section
namespace NarrowCensusFieldMountCm

open BitTape BitXCode BitTape.Packing
open ExpandedRadixRecoveryCm (injection)
open NarrowCarrierRankWalkCm (archive allAccepted retainedCells)
open FieldArchiveDecodeCm (bank)
open NarrowCarrierSweepCm (idle source)
open BitYSource.Rank (Request)

set_option maxRecDepth 33000
set_option maxHeartbeats 5400000

@[expose] def entries (i : ℕ) : List (Option (T×T)) → List T
  | [] => []
  | answer::rest => entries (i+1) rest ++
      (answer.map (fun v=>T.pair (num i) (T.pair v.1 v.2))).toList

theorem exact_archive (i : ℕ) (prior : List Cell) (answers : List (Option (T×T))) :
    allAccepted i prior answers = FieldArchiveDecodeCm.archive (entries i answers)++prior := by
  induction answers generalizing i prior with
  | nil => rfl
  | cons r rs ih =>
    simp only [allAccepted,entries,FieldArchiveDecodeCm.archive,List.flatMap_append]
    rw [ih]
    simp only [FieldArchiveDecodeCm.archive,retainedCells,List.append_assoc]

abbrev Census := NarrowCarrierRankWalkCm.Tape
abbrev Frames := FieldArchiveDecodeCm.Tape
abbrev Sweep := NarrowCarrierSweepCm.Tape
abbrev Tape := Census ⊕ (Frames ⊕ Sweep)

@[expose] def store (c : Store Census Cell) (f : Store Frames Cell) (s : Store Sweep Cell) : Store Tape Cell :=
  Sum.elim c (Sum.elim f s)

private def census := injection (J:=Tape) Sum.inl (fun _ _ h=>Sum.inl.inj h)

@[expose] def framePort : Frames → Tape
  | .output => .inr (.inr source)
  | i => .inr (.inl i)

private def frame := injection framePort (by intro i j h;cases i <;> cases j <;> cases h <;> rfl)

private def sweepPort (i : Sweep) : Tape := .inr (.inr i)
private def sweep := injection sweepPort (fun _ _ h=>Sum.inr.inj (Sum.inr.inj h))

private def copy := Block.copy (.inl archive : Tape) (.inr (.inl .source)) (by nofun)

def block (entry : T) (bulk : Bool) (screen : Draw.Block Pair.Port) :=
  (((census.drawSub (NarrowCarrierRankWalkCm.loop entry bulk)).seq copy.draw).seq
    (frame.subcall NarrowCarrierArchiveFramesCm.block).draw).seq
    (sweep.drawSub (NarrowCarrierSweepCm.block screen))

private def blankFrames : Store Frames Cell := bank [] [] [] []

def initial (req template : T) (fuel cap : ℕ) : Store Tape Cell :=
  store (NarrowCarrierRankWalkCm.storage (NarrowCarrierRankWalkCm.header req 0 fuel cap)
    (fuel != 0) []) blankFrames (idle [] template [])

def finished (req template : T) (fuel spare : ℕ) (saved : List Cell) (ys : List T) : Store Tape Cell :=
  store (NarrowCarrierRankWalkCm.storage (NarrowCarrierRankWalkCm.header req fuel 0 spare) false saved)
    blankFrames (idle [] template (FieldArchiveDecodeCm.archive ys.reverse))

theorem reached {N : ℕ} {entry ctx template : T} {R : Request N} {bulk : Bool} {cap fare : ℕ}
    {answers : List (Option (T×T))} {first last : List Bool} {w : Stream}
    {screen : Draw.Block Pair.Port} {ys : List T} {work : ℕ}
    (transcript : NarrowCarrierRankWalkCm.Transcript entry (Trial.request ctx R) bulk fare 0 cap answers first)
    (length : answers.length=NarrowCarrierRankWalkCm.fuel R.s)
    (fits : answers.countP Option.isSome≤cap)
    (fairFirst : Draw.Covers w 0 first)
    (trace : NarrowCarrierSweepCm.Trace screen template (entries 0 answers) ys (Fair.drop first.length w) last work) :
    ∃ spare cost, (block entry bulk screen).Exec
      (initial (Trial.request ctx R) template (NarrowCarrierRankWalkCm.fuel R.s) cap)
      (finished (Trial.request ctx R) template (NarrowCarrierRankWalkCm.fuel R.s) spare
        (FieldArchiveDecodeCm.archive (entries 0 answers)) ys)
      (first++last) cost ∧ Draw.Covers w 0 (first++last) := by
  let req := Trial.request ctx R
  let fuel := NarrowCarrierRankWalkCm.fuel R.s
  let xs := entries 0 answers
  obtain ⟨spare,scanned⟩ := NarrowCarrierRankWalkCm.complete_census transcript length fits
  rw [exact_archive,List.append_nil] at scanned
  let resident (data : List Cell) :=
    NarrowCarrierRankWalkCm.storage (NarrowCarrierRankWalkCm.header req fuel 0 spare) false data
  let afterCensus := store (resident (FieldArchiveDecodeCm.archive xs)) blankFrames (idle [] template [])
  let copied := store (resident (FieldArchiveDecodeCm.archive xs))
    (bank (FieldArchiveDecodeCm.archive xs) [] [] []) (idle [] template [])
  let afterFrames := store (resident (FieldArchiveDecodeCm.archive xs))
    blankFrames (idle (batch id xs) template [])
  have front := census.drawRun scanned
    (m:=initial req template fuel cap) (s:=afterCensus) (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) off
      · have bad := off.symm.trans (census.forward i (.inl i) rfl)
        cases bad
      · rfl)
  have copiedRun : copy.Exec afterCensus copied (3*(FieldArchiveDecodeCm.archive xs).length+4) :=
    Block.copy_exec _ _ _ rfl rfl rfl (by
      rintro (i|(j|j)) off
      · rfl
      · cases j <;> first | rfl | exact (off rfl).elim
      · rfl)
  have made := frame.subrun (NarrowCarrierArchiveFramesCm.reached xs)
    (m:=copied) (s:=afterFrames)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by
      rintro (i|(i|(i|i))) off
      · rfl
      · cases i <;> try rfl
        have bad := off.symm.trans (frame.forward .source (.inr (.inl .source)) rfl)
        cases bad
      · cases i <;> try rfl
        have bad := off.symm.trans (frame.forward .output (.inr (.inr source)) rfl)
        cases bad
      · rfl)
  obtain ⟨ran,fair⟩ := NarrowCarrierSweepCm.reached trace []
  rw [List.append_nil] at ran
  have rear := sweep.drawRun ran (m:=afterFrames) (s:=finished req template fuel spare (FieldArchiveDecodeCm.archive xs) ys)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|(i|i)) off
      · rfl
      · rfl
      · have bad := off.symm.trans (sweep.forward i (sweepPort i) rfl)
        cases bad)
  have suffix : Draw.Covers w (0+first.length) last := by
    simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp fair)
  exact ⟨spare,_,by simpa only [block,List.append_nil] using ((front.seq copiedRun.draw).seq made.draw).seq rear,
    Draw.covers_append.mpr ⟨fairFirst,suffix⟩⟩

end NarrowCensusFieldMountCm

#print axioms NarrowCensusFieldMountCm.reached
