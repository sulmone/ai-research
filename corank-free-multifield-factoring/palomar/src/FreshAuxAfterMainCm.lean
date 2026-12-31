/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateThenSetupCm
public import CofinalFreshAuxCm
import all CofinalFreshAuxCm

public section

/-! Mount the auxiliary setup on the original Compact input and the
same plan tape saved during Main setup. -/
noncomputable section
namespace FreshAuxAfterMainCm

open BitTape
open ExpandedRadixRecoveryCm (injection drawSub overlay overlay_at)

set_option maxRecDepth 32000
set_option maxHeartbeats 5100000

abbrev Main := PrivateThenSetupCm.Tape
abbrev Aux := CofinalFreshAuxCm.Tape
abbrev Tape := Main ⊕ Aux

@[expose] def saved : Main := PrivateThenSetupCm.setupPort (.inr (.inl ()))
@[expose] def original (i : Compact.Stack) : Main := PrivateThenSetupCm.setupPort (.inl (.inl (.inl i)))
@[expose] def auxSaved : Aux := .inl (.inl (.inl AuxiliaryFromPlanCm.Port.saved))
@[expose] def auxPublic (i : Compact.Stack) : Aux := .inr (.inl (.inl (.inl i)))

@[expose] def entryPort : Aux → Tape
  | .inl (.inl (.inl AuxiliaryFromPlanCm.Port.saved)) => .inl saved
  | .inr (.inl (.inl (.inl .x))) => .inl (original .x)
  | .inr (.inl (.inl (.inl .j))) => .inl (original .j)
  | .inr (.inl (.inl (.inl .f))) => .inl (original .f)
  | i => .inr i

@[expose] def restore : Tape → Option Aux
  | .inl (.inr (.inr (.inl ()))) => some auxSaved
  | .inl (.inl (.inl (.inr .x))) => some (auxPublic .x)
  | .inl (.inl (.inl (.inr .j))) => some (auxPublic .j)
  | .inl (.inl (.inl (.inr .f))) => some (auxPublic .f)
  | .inr i => some i
  | _ => none

private theorem restore_entry (i : Aux) : restore (entryPort i) = some i := by
  rcases i with (((i | _) | (_ | _)) | (((c | _) | _) | _))
  · cases i <;> rfl
  · rfl
  · rfl
  · rfl
  · cases c <;> rfl
  · rfl
  · rfl
  · rfl

private theorem entry_inj : Function.Injective entryPort := by
  intro i j eq
  have pos := congrArg restore eq
  rw [restore_entry, restore_entry] at pos
  exact Option.some.inj pos

def aux := injection entryPort entry_inj
private def main := injection (J := Tape) Sum.inl (fun _ _ h => Sum.inl.inj h)

@[expose] def bank (m : Store Main Cell) : Store Tape Cell := Sum.elim m (fun _ => [])

@[expose] def admitted (view : View Tape Cell) : Bool :=
  (view (.inl saved)).isSome && (view (.inl (original .f))).isSome &&
    !(view (.inl (original .flag)) == some (.bit true))

private def stopped := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

def block (setup : Draw.Block PrivateThenSetupCm.Setup) :=
  (main.drawSub (PrivateThenSetupCm.block setup)).seq
    (Draw.Block.choose admitted (aux.drawSub CofinalFreshAuxCm.block) stopped)

theorem same_start (p : CofinalAuxInputCm.Plan) (j f : ℕ) (m : Store Main Cell)
    (read : m saved = TreeIO.tape (CofinalAuxInputCm.input p))
    (x : m (original .x) = Compact.bin p.N)
    (index : m (original .j) = Compact.bin j) (cutoff : m (original .f) = Compact.bin f) :
    ∀ i, CofinalFreshAuxCm.initial p j f i = bank m (entryPort i) := by
  rintro (((i | t) | (q | unused)) | (((c | (tapes | more)) | b) | spare))
  · cases i <;> first | rfl | exact read.symm
  · cases t <;> rfl
  · cases q <;> rfl
  · cases unused; rfl
  · cases c <;> first | rfl | exact x.symm | exact index.symm | exact cutoff.symm
  · rfl
  · rcases more with (_ | b)
    · rfl
    · cases b <;> rfl
  · cases b <;> rfl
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
    (right : CofinalFreshAuxCm.block.Exec (CofinalFreshAuxCm.initial p j f) a tail auxWork)
    (fairLeft : Draw.Covers w 0 head)
    (fairRight : Draw.Covers (Fair.drop head.length w) 0 tail) :
    let result := overlay aux (bank m) a
    (block setup).Exec (bank (PrivateThenSetupCm.input N k)) result (head++tail) (preWork+1+(auxWork+2)) ∧
      Draw.Covers w 0 (head++tail) ∧ ∀ i, result (entryPort i) = a i := by
  intro result
  have launched := main.drawRun left (m := bank (PrivateThenSetupCm.input N k)) (s := bank m)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (i | _) none
      · have impossible := none.symm.trans (main.forward i (.inl i) rfl)
        cases impossible
      · rfl)
  have opened := drawSub aux entryPort (fun _ => rfl) right
    (same_start p j f m savedPlan originalInput originalIndex originalCutoff)
  have onward : Draw.Covers w (0+head.length) tail := by
    simpa only [Nat.zero_add, Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp fairRight)
  exact ⟨launched.seq (Draw.Block.choose_yes (D := stopped) (cond := admitted) live opened), Draw.covers_append.mpr ⟨fairLeft,onward⟩,
    fun i => overlay_at aux (bank m) a (i := i) rfl⟩

end FreshAuxAfterMainCm

#print axioms FreshAuxAfterMainCm.reached
