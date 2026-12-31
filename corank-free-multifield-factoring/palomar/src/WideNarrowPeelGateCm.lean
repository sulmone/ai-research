/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideNarrowRuleWireCm
public import WideCompletionGateCm
import all OrderedPhysicalPeelCm

public section

/-! First-narrow misses withhold wide replacements as well as wide
certificates. The narrow rules remain available for retained rows. -/
noncomputable section
namespace WideNarrowPeelGateCm

open BitTape BitXCode BitTape.Packing
open LaterBandTargetLatchCm (latch missed)
open WideCompletionGateCm (eligible)
open PhysicalSignedPeelingCm (StampedAtom Row atomTree)
open OrderedPhysicalPeelCm (Rule frames peeled)

set_option maxRecDepth 30000
set_option maxHeartbeats 2800000

abbrev Port := WideNarrowRuleWireCm.Port ⊕ Bool

@[expose] def bank (p : Store WideNarrowRuleWireCm.Port Cell) (wide firstFailure : List Cell) : Store Port Cell
  | .inl i => p i
  | .inr false => wide
  | .inr true => firstFailure

private def copy := Block.copy (.inr false : Port) (.inl (.inl .src)) (by decide)
private def idle := Order.Control.one (fun (_ : View Port Cell) _ => .stay)
private def good (v : View Port Cell) := (v (.inr true)).isNone
private def select := Rational.Branch.choose good copy idle

private def peelLink : Link WideNarrowRuleWireCm.Port Port where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_|_) i h <;> cases h; rfl

def block := select.seq (peelLink.subcall WideNarrowRuleWireCm.block)

@[expose] def fee (wide narrow : List (Rule StampedAtom)) (report : List Bool) (limit : ℕ) :=
  (if missed report then 3 else 3*(frames atomTree wide).length+6) + 1 +
    (2*(frames atomTree (eligible report wide)).length+2+1+
      Walk.price OrderedPhysicalPeelCm.program limit ((eligible report wide)++narrow).length)

theorem mounted {limit : ℕ} (wide narrow : List (Rule StampedAtom)) (report : List Bool)
    (row : Row StampedAtom) (aux : T)
    (fits : OrderedPhysicalPeelCm.Fits atomTree limit (eligible report wide++narrow) row) :
    let result := (peeled row (eligible report wide++narrow)).tree atomTree
    block.Exec
      (bank (WideNarrowRuleWireCm.bank (Walk.place [] aux [])
        (Walk.place (frames atomTree narrow) (row.tree atomTree) []))
        (frames atomTree wide) (latch (missed report)))
      (bank (WideNarrowRuleWireCm.bank (Walk.place [] aux []) (Walk.place [] result []))
        (frames atomTree wide) (latch (missed report))) (fee wide narrow report limit) := by
  intro result
  let all := frames atomTree wide
  let failure := latch (missed report)
  let narrowInput := Walk.place (frames atomTree narrow) (row.tree atomTree) []
  let ready (src : List Cell) := bank (WideNarrowRuleWireCm.bank (Walk.place src aux []) narrowInput) all failure
  have a : select.Exec (ready []) (ready (frames atomTree (eligible report wide)))
      (if missed report then 3 else 3*all.length+6) := by
    by_cases miss : missed report
    · have no : good (peek (ready [])) = false := by
        simp [good, peek, ready, bank, failure, latch, miss]
      have quiet : idle.Exec (ready []) (ready []) 1 := Order.Control.exec _ _ _ (fun _=>rfl)
      simpa only [select, eligible, ite_eq_left miss, frames, batch, List.flatMap_nil] using Rational.Branch.choose_no (P:=copy) no quiet
    · have yes : good (peek (ready [])) = true := by
        simp [good, peek, ready, bank, failure, latch, miss]
      have copied := Block.copy_exec (.inr false : Port) (.inl (.inl .src)) (by decide)
        (m:=ready []) (s:=ready all) (a:=all) rfl rfl rfl (by
          rintro ((p|_)|b) h
          · cases p <;> first | rfl | exact (h rfl).elim
          · rfl
          · cases b <;> rfl)
      simpa only [select, eligible, ite_eq_right miss, copy, Nat.add_assoc] using
        Rational.Branch.choose_yes (D:=idle) yes copied
  have b := peelLink.subrun (WideNarrowRuleWireCm.exec (eligible report wide) narrow row aux fits)
    (m:=ready (frames atomTree (eligible report wide)))
    (s:=bank (WideNarrowRuleWireCm.bank (Walk.place [] aux []) (Walk.place [] result [])) all failure)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|b) h; cases h; cases b <;> rfl)
  exact a.seq b

end WideNarrowPeelGateCm

#print axioms WideNarrowPeelGateCm.mounted
