/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainFactorPickCm
public import CappedPrivateDescendantBatchCm
public import Batteries.Tactic.OpenPrivate
public import ScheduledPrivateDivisorReturnCm
import all ScheduledPrivateDivisorReturnCm

public section

/-! Read proper-factor outcomes from the sealed Main receipt tape.
A hit publishes on the original Compact factor and status ports. -/
noncomputable section
namespace MainReachedFactorReturnCm

open BitTape BitXCode BitTape.Packing
open CappedPrivateDescendantDemandCm (Record)
open HistoryDemandSurveyCm (mainFrame)
open MainFactorPickCm (first saved Fits Proper)
open TreeIO (tape)
open private portBlock port_exec from ScheduledPrivateDivisorReturnCm

set_option maxRecDepth 31000
set_option maxHeartbeats 3600000

abbrev Base := CappedPrivateDescendantBatchCm.Port
abbrev Port := ScheduledPrivateDivisorReturnCm.Port ⊕ (Base ⊕ Bool)

local instance : DecidableEq Port := Classical.decEq _

@[expose] def bank (compact : Store Compact.Stack Cell) (base : Store Base Cell)
    (q : Store Walk.Port Cell) (extra : List Cell) : Store Port Cell
  | .inl (.inl p) => compact p
  | .inl (.inr .x) => q .ctx
  | .inl (.inr .arg) => q .tmp
  | .inl (.inr .first) => q .out
  | .inl (.inr .second) => q .flag
  | .inr (.inl p) => base p
  | .inr (.inr false) => q .src
  | .inr (.inr true) => extra

private def source : Port := .inr (.inl CappedPrivateDescendantBatchCm.descendantPort)
private def scratch : Port := .inr (.inr true)
private def answer : Port := .inl (.inr .x)

private def flipLink : Link Bool Port where
  toSlot | false => some scratch | true => some (.inr (.inr false))
  fromSlot | .inr (.inr true) => some false | .inr (.inr false) => some true | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (_|(_|b)) i h; cases h; cases h; cases b <;> cases h <;> rfl

private def walkLink : Link Walk.Port Port where
  toSlot
    | .src => some (.inr (.inr false)) | .ctx => some answer | .tmp => some (.inl (.inr .arg))
    | .out => some (.inl (.inr .first)) | .flag => some (.inl (.inr .second))
  fromSlot
    | .inr (.inr false) => some .src
    | .inl (.inr .x) => some .ctx | .inl (.inr .arg) => some .tmp
    | .inl (.inr .first) => some .out | .inl (.inr .second) => some .flag | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro ((_|p)|(_|b)) i h
    · cases h
    · cases p <;> cases h <;> rfl
    · cases h
    · cases b <;> cases h; rfl

private def compactLink : Link ScheduledPrivateDivisorReturnCm.Port Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

private def copy := Block.copy source scratch (by nofun)
private def orient := flipLink.subcall PrivateRowChronologyCm.flush
private def inspect := walkLink.subcall MainFactorPickCm.block
private def publish := compactLink.subcall portBlock
private def idle := Order.Control.one (fun (_ : View Port Cell) _ => .stay)
private def found (v : View Port Cell) := v answer == some (.bit false)

def inspectLedger := (copy.seq orient).seq inspect
def block := inspectLedger.seq (Rational.Branch.choose found publish idle)

@[expose] def scanFee {N : ℕ} (lo hi M : ℕ) (rs : List (Record N)) :=
  let n := (batch (mainFrame lo hi) rs).length
  (3*n+4+1+(n+1))+1+Walk.price MainFactorPickCm.program M rs.length

theorem inspected {N : ℕ} (compact : Store Compact.Stack Cell) (ledger : Store Base Cell)
    (lo hi M : ℕ) (rs : List (Record N)) (fits : Fits lo hi M rs)
    (stored : ledger CappedPrivateDescendantBatchCm.descendantPort = (batch (mainFrame lo hi) rs).reverse) :
    inspectLedger.Exec (bank compact ledger (Walk.place [] .nil []) [])
      (bank compact ledger (Walk.place [] (saved (first rs)) []) []) (scanFee lo hi M rs) := by
  let raw := batch (mainFrame lo hi) rs
  let st := bank compact ledger (Walk.place [] .nil []) []
  let copied := bank compact ledger (Walk.place [] .nil []) raw.reverse
  let ready := bank compact ledger (Walk.place raw .nil []) []
  have a := Block.copy_exec source scratch (by nofun) (m:=st) (s:=copied) (a:=raw.reverse)
    stored rfl rfl (by
      rintro ((_|p)|(_|b)) h
      · rfl
      · cases p <;> rfl
      · rfl
      · cases b <;> first | rfl | exact (h rfl).elim)
  have b := flipLink.subrun (PrivateRowChronologyCm.flush_exec raw []) (m:=copied) (s:=ready)
    (by intro b; cases b <;> rfl) (by intro b; cases b; rfl; exact List.append_nil _)
    (by rintro ((_|p)|(_|b)) h; rfl; cases p <;> rfl; rfl; cases b <;> cases h)
  have c := walkLink.subrun (MainFactorPickCm.scanned lo hi M rs fits) (m:=ready)
    (s:=bank compact ledger (Walk.place [] (saved (first rs)) []) [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by rintro ((_|p)|(_|b)) h; rfl; cases p <;> cases h; rfl; cases b <;> first | rfl | cases h)
  simpa only [inspectLedger, copy, orient, inspect, scanFee, raw, List.length_reverse] using (a.seq b).seq c

theorem factor {N : ℕ} (ledger : Store Base Cell) (j f clock : List Cell)
    (lo hi M : ℕ) (rs : List (Record N)) (fits : Fits lo hi M rs)
    (stored : ledger CappedPrivateDescendantBatchCm.descendantPort = (batch (mainFrame lo hi) rs).reverse)
    (d : Proper N) (hit : first rs = some d) :
    block.Exec (bank (Compact.setup (Compact.bin N) j f clock [] []) ledger (Walk.place [] .nil []) [])
      (bank (Compact.output N (some d.val)) ledger (Walk.place [] (saved (some d)) []) [])
      (scanFee lo hi M rs+1+(ScheduledPrivateDivisorReturnCm.price N j f clock .nil d.val+2)) := by
  have read := inspected (Compact.setup (Compact.bin N) j f clock [] []) ledger lo hi M rs fits stored
  rw [hit] at read
  have output := compactLink.subrun (port_exec N d.val j f clock .nil d.property.2.1)
    (m:=bank (Compact.setup (Compact.bin N) j f clock [] []) ledger (Walk.place [] (saved (some d)) []) [])
    (s:=bank (Compact.output N (some d.val)) ledger (Walk.place [] (saved (some d)) []) [])
    (by rintro (_|p); rfl; cases p <;> rfl) (by rintro (_|p); rfl; cases p <;> rfl)
    (by rintro (_|(_|b)) h; cases h; rfl; cases b <;> rfl)
  exact read.seq (Rational.Branch.choose_yes (D:=idle) (cond:=found) rfl output)

theorem none {N : ℕ} (compact : Store Compact.Stack Cell) (ledger : Store Base Cell) (lo hi M : ℕ)
    (rs : List (Record N)) (fits : Fits lo hi M rs)
    (stored : ledger CappedPrivateDescendantBatchCm.descendantPort = (batch (mainFrame lo hi) rs).reverse)
    (absent : first rs = none) :
    block.Exec (bank compact ledger (Walk.place [] .nil []) []) (bank compact ledger (Walk.place [] .nil []) [])
      (scanFee lo hi M rs+1+3) := by
  have read := inspected compact ledger lo hi M rs fits stored
  rw [absent] at read
  let m := bank compact ledger (Walk.place [] .nil []) []
  have wait : idle.Exec m m 1 := Order.Control.exec _ _ _ (fun _=>rfl)
  exact read.seq (Rational.Branch.choose_no (P:=publish) (cond:=found) rfl wait)

end MainReachedFactorReturnCm

#print axioms MainReachedFactorReturnCm.factor
#print axioms MainReachedFactorReturnCm.none
