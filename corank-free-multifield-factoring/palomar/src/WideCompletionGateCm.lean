/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FirstNarrowMissCm
public import BitTapePackWire
public import BitTapeRationalBranch
import all BitTapePackWire
import all BitTapeRationalBranch

public section

/-! Offer wide completion certificates only when the reached first
narrow latch is clear. Otherwise keep only ordinary narrow-first
certificates for erasure. The original logs remain intact. -/
noncomputable section
namespace WideCompletionGateCm

open BitTape BitXCode BitTape.Packing
open LaterBandTargetLatchCm (latch missed)

set_option maxRecDepth 30000
set_option maxHeartbeats 3100000

inductive Port where | wide | narrow | firstFailure | buffer | result
  deriving DecidableEq

@[expose] instance : Fintype Port :=
  ⟨{.wide,.narrow,.firstFailure,.buffer,.result}, by intro p; cases p <;> simp⟩

@[expose] def bank (wide narrow firstFailure buffer result : List Cell) : Store Port Cell
  | .wide => wide
  | .narrow => narrow
  | .firstFailure => firstFailure
  | .buffer => buffer
  | .result => result

@[expose] def eligible (firstReport : List Bool) (wide : List α) : List α :=
  if missed firstReport then [] else wide

@[expose] def qualified (firstReport : List Bool) (wide narrow : List α) := eligible firstReport wide ++ narrow

private def wideCopy := Block.copy (.wide : Port) .result (by decide)
private def narrowCopy := Block.copy (.narrow : Port) .buffer (by decide)
private def idle := Order.Control.one (fun (_ : View Port Cell) _ => .stay)
private def good (v : View Port Cell) := (v .firstFailure).isNone

private def catLink : Link Once.Port Port where
  toSlot | .x => some .buffer | .out => some .result
  fromSlot | .buffer => some .x | .result => some .out | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

private def branch := Rational.Branch.choose good wideCopy idle
private def cat := catLink.subcall Wire.Cat.block
def block := (branch.seq narrowCopy).seq cat

@[expose] def fee (wide narrow : List Cell) (report : List Bool) :=
  (if missed report then 3 else 3*wide.length+6) + 1 + (3*narrow.length+4) + 1 + (2*narrow.length+2)

theorem exec (wide narrow : List Cell) (report : List Bool) :
    block.Exec (bank wide narrow (latch (missed report)) [] [])
      (bank wide narrow (latch (missed report)) [] (narrow ++ eligible report wide))
      (fee wide narrow report) := by
  let failure := latch (missed report)
  let keep := eligible report wide
  have a : branch.Exec (bank wide narrow failure [] []) (bank wide narrow failure [] keep)
      (if missed report then 3 else 3*wide.length+6) := by
    by_cases marked : missed report
    · have held : idle.Exec (bank wide narrow failure [] []) (bank wide narrow failure [] []) 1 :=
        Order.Control.exec _ _ _ (fun _ => rfl)
      have falseBranch : good (peek (bank wide narrow failure [] [])) = false := by
        simp [failure,latch,marked,good,peek,bank]
      simpa only [keep, eligible, ite_eq_left marked, failure, branch] using
        Rational.Branch.choose_no (P:=wideCopy) falseBranch held
    · have save := Block.copy_exec (.wide : Port) .result (by decide)
        (m:=bank wide narrow failure [] []) (s:=bank wide narrow failure [] wide)
        (a:=wide) rfl rfl rfl (by intro p h; cases p <;> first | rfl | exact (h rfl).elim)
      have trueBranch : good (peek (bank wide narrow failure [] [])) = true := by
        simp [failure,latch,marked,good,peek,bank]
      simpa only [keep, eligible, ite_eq_right marked, failure, branch, wideCopy, Nat.add_assoc] using
        Rational.Branch.choose_yes (D:=idle) trueBranch save
  have b := Block.copy_exec (.narrow : Port) .buffer (by decide)
    (m:=bank wide narrow failure [] keep) (s:=bank wide narrow failure narrow keep)
    (a:=narrow) rfl rfl rfl (by intro p h; cases p <;> first | rfl | exact (h rfl).elim)
  have c := catLink.subrun (Wire.Cat.exec narrow keep) (m:=bank wide narrow failure narrow keep)
    (s:=bank wide narrow failure [] (narrow++keep))
    (by intro p; cases p <;> rfl) (by intro p; cases p <;> rfl)
    (by intro p h; cases p <;> first | rfl | cases h)
  exact (a.seq b).seq c

theorem certificate_frames (wide narrow : List PrivateCompletionMaskCm.Certificate) (report : List Bool) :
    (PrivateCompletionDictionaryCm.frames (qualified report wide narrow)).reverse =
      (PrivateCompletionDictionaryCm.frames narrow).reverse ++
        eligible report (PrivateCompletionDictionaryCm.frames wide).reverse := by
  by_cases missedFirst : missed report <;>
    simp [qualified, eligible, missedFirst, PrivateCompletionDictionaryCm.frames, batch, List.flatMap_append]

end WideCompletionGateCm

#print axioms WideCompletionGateCm.exec
#print axioms WideCompletionGateCm.certificate_frames
