/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedFactorPickCm
public import ScheduledPrivateDivisorReturnCm
public import Batteries.Tactic.OpenPrivate
import all ScheduledPrivateDivisorReturnCm

public section

/-! Publish the first proper divisor on the original Compact ports.
The archive and exported signed rules stay live. -/
noncomputable section
namespace WideReachedFactorReturnCm

open BitTape BitXCode BitTape.Packing
open WideReachedQueueArchiveCm (Item)
open MainFactorPickCm (Proper saved)
open WideReachedFactorPickCm (first Fits)
open private portBlock port_exec from ScheduledPrivateDivisorReturnCm

set_option maxRecDepth 31000
set_option maxHeartbeats 5900000
set_option synthInstance.maxSize 150000

abbrev Source := WideReachedMainErasureCm.Port
abbrev Port := Source ⊕ (ScheduledPrivateDivisorReturnCm.Port ⊕ Unit)
local instance : DecidableEq Port := Classical.decEq _

def bank (source : Store Source Cell) (compact : Store Compact.Stack Cell) (scan : Store Walk.Port Cell) : Store Port Cell
  | .inl p => source p
  | .inr (.inl (.inl p)) => compact p
  | .inr (.inl (.inr .x)) => scan .ctx
  | .inr (.inl (.inr .arg)) => scan .tmp
  | .inr (.inl (.inr .first)) => scan .out
  | .inr (.inl (.inr .second)) => scan .flag
  | .inr (.inr ()) => scan .src

@[expose] def input : Port := .inl WideReachedMainErasureCm.replyPort
@[expose] def scratch : Port := .inr (.inl (.inr .first))
@[expose] def hitPort : Port := .inr (.inl (.inr .x))

private def scanLink : Link Walk.Port Port where
  toSlot
    | .src => some (.inr (.inr ())) | .ctx => some hitPort | .tmp => some (.inr (.inl (.inr .arg)))
    | .out => some scratch | .flag => some (.inr (.inl (.inr .second)))
  fromSlot
    | .inr (.inr ()) => some .src
    | .inr (.inl (.inr .x)) => some .ctx
    | .inr (.inl (.inr .arg)) => some .tmp
    | .inr (.inl (.inr .first)) => some .out
    | .inr (.inl (.inr .second)) => some .flag
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (_|((_|p)|u)) i h
    · cases h
    · cases h
    · cases p <;> cases h <;> rfl
    · cases u
      cases h
      rfl

private def returnLink : Link ScheduledPrivateDivisorReturnCm.Port Port where
  toSlot p := some (.inr (.inl p))
  fromSlot | .inr (.inl p) => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|(_|_)) i h <;> cases h; rfl

private def copy := Block.copy input scratch (by nofun)
private def scan := scanLink.subcall WideReachedFactorPickCm.block
private def publish := returnLink.subcall portBlock
private def idle := Order.Control.one (fun (_ : View Port Cell) _ => .stay)
private def found (v : View Port Cell) := v hitPort == some (.bit false)

def inspect := copy.seq scan
def block := inspect.seq (Rational.Branch.choose found publish idle)

@[expose] def inspectFee {N : ℕ} (xs : List (Item N)) (B : ℕ) :=
  3*(batch Item.raw xs).length+4+1+((batch Item.raw xs).length+1+1+Walk.price WideReachedFactorPickCm.program B xs.length)

theorem inspected {N : ℕ} (source : Store Source Cell) (compact : Store Compact.Stack Cell)
    (xs : List (Item N)) (B : ℕ) (fits : Fits xs B)
    (raw : source WideReachedMainErasureCm.replyPort=(batch Item.raw xs).reverse) :
    inspect.Exec (bank source compact (Walk.place [] .nil []))
      (bank source compact (Walk.place [] (saved (first xs)) [])) (inspectFee xs B) := by
  let initial := bank source compact (Walk.place [] .nil [])
  let ready := bank source compact (Walk.place [] .nil (batch Item.raw xs).reverse)
  have prepared := Block.copy_exec input scratch (by nofun)
    (m:=initial) (s:=ready) raw rfl rfl (by
      rintro (_|((_|p)|_)) h
      · rfl
      · rfl
      · cases p <;> first | rfl | exact (h rfl).elim
      · rfl)
  have inspected := scanLink.subrun (WideReachedFactorPickCm.scanned xs B fits)
    (m:=ready) (s:=bank source compact (Walk.place [] (saved (first xs)) []))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by
      rintro (_|((_|p)|q)) h
      · rfl
      · rfl
      · cases p <;> cases h
      · cases q
        cases h)
  simpa only [inspect,copy,scan,inspectFee,List.length_reverse] using prepared.seq inspected

theorem factor {N : ℕ} (source : Store Source Cell) (j f clock : List Cell)
    (xs : List (Item N)) (B : ℕ) (fits : Fits xs B)
    (raw : source WideReachedMainErasureCm.replyPort=(batch Item.raw xs).reverse) (d : Proper N)
    (visible : first xs=some d) :
    block.Exec (bank source (Compact.setup (Compact.bin N) j f clock [] []) (Walk.place [] .nil []))
      (bank source (Compact.output N (some d.val)) (Walk.place [] (saved (some d)) []))
      (inspectFee xs B+1+(ScheduledPrivateDivisorReturnCm.price N j f clock .nil d.val+2)) := by
  have read := inspected source (Compact.setup (Compact.bin N) j f clock [] []) xs B fits raw
  rw [visible] at read
  have output := returnLink.subrun (port_exec N d.val j f clock .nil d.property.2.1)
    (m:=bank source (Compact.setup (Compact.bin N) j f clock [] []) (Walk.place [] (saved (some d)) []))
    (s:=bank source (Compact.output N (some d.val)) (Walk.place [] (saved (some d)) []))
    (by rintro (_|p); rfl; cases p <;> rfl) (by rintro (_|p); rfl; cases p <;> rfl)
    (by rintro (_|(_|q)) h; rfl; cases h; cases q; rfl)
  exact read.seq (Rational.Branch.choose_yes (D:=idle) (cond:=found) rfl output)

theorem none {N : ℕ} (source : Store Source Cell) (compact : Store Compact.Stack Cell)
    (xs : List (Item N)) (B : ℕ) (fits : Fits xs B)
    (raw : source WideReachedMainErasureCm.replyPort=(batch Item.raw xs).reverse)
    (absent : first xs=none) :
    block.Exec (bank source compact (Walk.place [] .nil [])) (bank source compact (Walk.place [] .nil []))
      (inspectFee xs B+1+3) := by
  have read := inspected source compact xs B fits raw
  rw [absent] at read
  let atStart := bank source compact (Walk.place [] .nil [])
  have wait : idle.Exec atStart atStart 1 := Order.Control.exec _ _ _ (fun _=>rfl)
  exact read.seq (Rational.Branch.choose_no (P:=publish) (cond:=found) rfl wait)

end WideReachedFactorReturnCm

#print axioms WideReachedFactorReturnCm.factor
#print axioms WideReachedFactorReturnCm.none
