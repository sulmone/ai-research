/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSignedMountCm
public import Batteries.Tactic.OpenPrivate
import all FreshAuxAfterMainCm
public import GroupedAuxAfterMainCm
import all CofinalGroupedAndWideCm
import all GroupedAuxAfterMainCm

@[expose] public section

/-! The later group and wide calls leave the capped ledger and
the reached Main field and book on their original ports. -/
noncomputable section
namespace CofinalMainSourcePortsCm

open BitTape
open CofinalMainSignedMountCm (capPrivate phasePort mainPort)
open ExpandedRadixRecoveryCm (injection overlay overlay_off)
open FreshAuxAfterMainCm (restore)
open private restore_entry from FreshAuxAfterMainCm
open GroupedAuxAfterMainCm (aux)
open CofinalGroupedAndWideCm (wide)
open private extendGrouped from CofinalGroupedAndWideCm

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 5400000
set_option synthInstance.maxSize 125000

def capInMain (p : InitialMainSignedLedgerCm.Cap) : PrivateThenSetupCm.Tape :=
  .inl (capPrivate p)

def phaseInMain (p : FreshSetupPhaseCm.Tape) : PrivateThenSetupCm.Tape :=
  PrivateThenSetupCm.setupPort (.inl (.inl (.inr p)))

theorem cap_reserved (p : InitialMainSignedLedgerCm.Cap) : restore (.inl (capInMain p))=none := by
  cases p <;> rfl

theorem phase_reserved (p : FreshSetupPhaseCm.Tape) : restore (.inl (phaseInMain p))=none := by rfl

theorem grouped_preserved (m : Store PrivateThenSetupCm.Tape Cell)
    (a : Store CofinalGroupedAuxCm.Carrier Cell) (p : PrivateThenSetupCm.Tape)
    (exclusive : restore (.inl p)=none) :
    overlay aux (GroupedAuxAfterMainCm.bank m) a (GroupedAuxAfterMainCm.mainPort p)=m p := by
  have absent : ¬∃ i, GroupedAuxAfterMainCm.entryPort i=GroupedAuxAfterMainCm.mainPort p := by
    rintro ⟨i,h⟩
    cases i with
    | inl i =>
      have eq : FreshAuxAfterMainCm.entryPort i=.inl p := Sum.inl.inj h
      rw [←eq,restore_entry] at exclusive
      cases exclusive
    | inr i => cases h
  have outside : aux.fromSlot (GroupedAuxAfterMainCm.mainPort p)=none := by simp [aux,injection,absent]
  exact overlay_off aux _ _ outside

theorem wide_preserved (m : Store GroupedAuxAfterMainCm.Tape Cell)
    (a : Store CofinalGroupedAndWideCm.Wide Cell) (p : PrivateThenSetupCm.Tape)
    (exclusive : restore (.inl p)=none) :
    overlay wide (CofinalGroupedAndWideCm.bank m) a (mainPort p)=m (GroupedAuxAfterMainCm.mainPort p) := by
  have absent : ¬∃ i, CofinalGroupedAndWideCm.widePort i=mainPort p := by
    rintro ⟨i,h⟩
    unfold CofinalGroupedAndWideCm.widePort at h
    cases hit : FreshAuxAfterMainCm.entryPort i with
    | inl t =>
      rw [hit] at h
      have same : t=p := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))
      rw [same] at hit
      rw [←hit,restore_entry] at exclusive
      cases exclusive
    | inr t =>
      rw [hit] at h
      cases h
  have outside : wide.fromSlot (mainPort p)=none := by simp [wide,injection,absent]
  exact overlay_off wide _ _ outside

theorem both (m : Store PrivateThenSetupCm.Tape Cell)
    (a : Store CofinalGroupedAuxCm.Carrier Cell) (w : Store CofinalGroupedAndWideCm.Wide Cell) :
    let previous := overlay aux (GroupedAuxAfterMainCm.bank m) a
    let source := overlay wide (CofinalGroupedAndWideCm.bank previous) w
    (∀ p, source (CofinalMainSignedMountCm.capPort p)=m (capInMain p)) ∧
    (∀ p, source (phasePort p)=m (phaseInMain p)) := by
  intro previous source
  have each (p : PrivateThenSetupCm.Tape) (exclusive : restore (.inl p)=none) : source (mainPort p)=m p :=
    (wide_preserved previous w p exclusive).trans (grouped_preserved m a p exclusive)
  exact ⟨fun p=>each (capInMain p) (cap_reserved p),fun p=>each (phaseInMain p) (phase_reserved p)⟩

end CofinalMainSourcePortsCm

#print axioms CofinalMainSourcePortsCm.both
