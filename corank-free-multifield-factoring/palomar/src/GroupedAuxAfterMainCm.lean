/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGroupedAuxCm
public import FreshAuxAfterMainCm
import all FreshAuxAfterMainCm
import all CofinalGroupedAuxCm
import all CofinalFreshAuxCm

public section

/-! Continue the reached private and Main run with the grouped narrow
setup on the existing plan and Compact inputs. -/
noncomputable section
namespace GroupedAuxAfterMainCm

open BitTape
open ExpandedRadixRecoveryCm (injection drawSub overlay overlay_at overlay_off)
open FreshAuxAfterMainCm (Main saved original)
open private entry_inj from FreshAuxAfterMainCm

set_option maxRecDepth 33000
set_option maxHeartbeats 4900000

abbrev Aux := CofinalGroupedAuxCm.Carrier
abbrev Extra := CofinalGroupedAuxCm.Counts ⊕ CofinalGroupedAuxCm.Scratch
abbrev Tape := FreshAuxAfterMainCm.Tape ⊕ Extra

@[expose] def bank (m : Store Main Cell) : Store Tape Cell :=
  Sum.elim (FreshAuxAfterMainCm.bank m) (fun _=>[])

@[expose] def entryPort : Aux → Tape := Sum.map FreshAuxAfterMainCm.entryPort id
@[expose] def mainPort (i : Main) : Tape := .inl (.inl i)

private theorem entry_injective : Function.Injective entryPort := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (entry_inj (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

def aux := injection entryPort entry_injective
@[expose] def front := injection mainPort (fun _ _ h=>Sum.inl.inj (Sum.inl.inj h))

@[expose] def admitted (v : View Tape Cell) := FreshAuxAfterMainCm.admitted (fun i=>v (.inl i))
private def stopped := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

def block (setup : Draw.Block PrivateThenSetupCm.Setup) :=
  (front.drawSub (PrivateThenSetupCm.block setup)).seq
    (Draw.Block.choose admitted (aux.drawSub CofinalGroupedAuxCm.block) stopped)

theorem same_start (p : CofinalAuxInputCm.Plan) (j f : ℕ) (m : Store Main Cell)
    (read : m saved = TreeIO.tape (CofinalAuxInputCm.input p))
    (x : m (original .x) = Compact.bin p.N)
    (index : m (original .j) = Compact.bin j) (cutoff : m (original .f) = Compact.bin f) :
    ∀ i, CofinalGroupedAuxCm.start p j f i = bank m (entryPort i) := by
  rintro (i|(i|i))
  · exact FreshAuxAfterMainCm.same_start p j f m read x index cutoff i
  · rfl
  · rfl

theorem reached (setup : Draw.Block PrivateThenSetupCm.Setup)
    (p : CofinalAuxInputCm.Plan) (j f N k : ℕ)
    {m : Store Main Cell} {a : Store Aux Cell} {w : Stream}
    {head tail : List Bool} {preWork auxWork : ℕ}
    (left : (PrivateThenSetupCm.block setup).Exec (PrivateThenSetupCm.input N k) m head preWork)
    (live : admitted (peek (bank m)) = true)
    (savedPlan : m saved = TreeIO.tape (CofinalAuxInputCm.input p))
    (originalInput : m (original .x) = Compact.bin p.N)
    (originalIndex : m (original .j) = Compact.bin j) (originalCutoff : m (original .f) = Compact.bin f)
    (right : CofinalGroupedAuxCm.block.Exec (CofinalGroupedAuxCm.start p j f) a tail auxWork)
    (fairLeft : Draw.Covers w 0 head)
    (fairRight : Draw.Covers (Fair.drop head.length w) 0 tail) :
    let result := overlay aux (bank m) a
    (block setup).Exec (bank (PrivateThenSetupCm.input N k)) result
      (head++tail) (preWork+1+(auxWork+2)) ∧
      Draw.Covers w 0 (head++tail) ∧ ∀ i, result (entryPort i) = a i := by
  intro result
  have launched := drawSub front mainPort (fun _=>rfl) left
    (m:=bank (PrivateThenSetupCm.input N k)) (fun _=>rfl)
  have launchedOut : overlay front (bank (PrivateThenSetupCm.input N k)) m = bank m := by
    funext i
    rcases i with ((i|i)|i)
    · exact overlay_at front _ _ (i:=i) rfl
    · have off : front.fromSlot (.inl (.inr i))=none := by
        unfold front injection
        have absent : ¬∃ j, mainPort j = .inl (.inr i) := by rintro ⟨j,e⟩; cases e
        simp [absent]
      exact overlay_off _ _ _ off
    · have off : front.fromSlot (.inr i)=none := by
        unfold front injection
        have absent : ¬∃ j, mainPort j = .inr i := by rintro ⟨j,e⟩; cases e
        simp [absent]
      exact overlay_off _ _ _ off
  rw [launchedOut] at launched
  have opened := drawSub aux entryPort (fun _=>rfl) right
    (same_start p j f m savedPlan originalInput originalIndex originalCutoff)
  have onward : Draw.Covers w (0+head.length) tail := by
    simpa only [Nat.zero_add, Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp fairRight)
  exact ⟨launched.seq (Draw.Block.choose_yes (D:=stopped) (cond:=admitted) live opened),
    Draw.covers_append.mpr ⟨fairLeft,onward⟩,fun i=>overlay_at aux (bank m) a (i:=i) rfl⟩

end GroupedAuxAfterMainCm

#print axioms GroupedAuxAfterMainCm.reached
