/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowCensusFieldMountCm
public import Batteries.Tactic.OpenPrivate
import all NarrowCensusFieldMountCm

public section

/-! Reuse the same paid census with a later coefficient field. -/
noncomputable section
namespace NarrowCensusReuseCm

open BitTape BitXCode BitTape.Packing
open NarrowCensusFieldMountCm (Tape Census store)
open NarrowCarrierRankWalkCm (archive)
open NarrowCarrierSweepCm (idle source)
open FieldArchiveDecodeCm (bank)
open private copy frame sweep sweepPort blankFrames from NarrowCensusFieldMountCm

set_option maxRecDepth 33000
set_option maxHeartbeats 5400000

def block (screen : Draw.Block Pair.Port) :=
  (copy.seq (frame.subcall NarrowCarrierArchiveFramesCm.block)).draw.seq
    (sweep.drawSub (NarrowCarrierSweepCm.block screen))

def bankState (c : Store Census Cell) (template : T) (prior : List Cell) : Store Tape Cell :=
  store c blankFrames (idle [] template prior)

@[expose] def fee (xs : List T) (work : ℕ) :=
  3*(FieldArchiveDecodeCm.archive xs).length+4+1+
    (2*(batch id xs).length+xs.length+2)+1+(work+1)

theorem reached {screen : Draw.Block Pair.Port} {template : T}
    {xs ys : List T} {w : Stream} {coins : List Bool} {work : ℕ}
    (c : Store Census Cell) (saved : c archive=FieldArchiveDecodeCm.archive xs)
    (prior : List Cell) (trace : NarrowCarrierSweepCm.Trace screen template xs ys w coins work) :
    (block screen).Exec (bankState c template prior)
      (bankState c template (FieldArchiveDecodeCm.archive ys.reverse++prior)) coins (fee xs work) ∧
      Draw.Covers w 0 coins := by
  let copied := store c (bank (FieldArchiveDecodeCm.archive xs) [] [] []) (idle [] template prior)
  let framed := store c blankFrames (idle (batch id xs) template prior)
  have copyRun : copy.Exec (bankState c template prior) copied (3*(FieldArchiveDecodeCm.archive xs).length+4) :=
    Block.copy_exec _ _ _ saved rfl rfl (by
      rintro (i|(j|j)) off
      · rfl
      · cases j <;> first | rfl | exact (off rfl).elim
      · rfl)
  have made := frame.subrun (NarrowCarrierArchiveFramesCm.reached xs)
    (m:=copied) (s:=framed)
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
  obtain ⟨ran,fair⟩ := NarrowCarrierSweepCm.reached trace prior
  have screenRun := sweep.drawRun ran (m:=framed)
    (s:=bankState c template (FieldArchiveDecodeCm.archive ys.reverse++prior))
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|(i|i)) off
      · rfl
      · rfl
      · have bad := off.symm.trans (sweep.forward i (sweepPort i) rfl)
        cases bad)
  exact ⟨by simpa only [block,fee,List.nil_append,Nat.add_assoc] using
    (copyRun.seq made).draw.seq screenRun, fair⟩

end NarrowCensusReuseCm

#print axioms NarrowCensusReuseCm.reached
