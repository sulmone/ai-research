/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPostNarrowRulesCm
public import ReachedNarrowMultiRuleFramesCm
public import Batteries.Tactic.OpenPrivate
import all CofinalPostNarrowRulesCm
public import PairedSubstitutionPeelCm
import all PairedSubstitutionPeelCm

public section

/-! Mount the source-first variable archive reply on the same physical
post-Narrow rule port. The first ordinal still comes from Main. -/
noncomputable section
namespace CofinalPostNarrowMultiRulesCm

open BitTape BitXCode BitTape.Packing
open TreeIO (tape)
open CofinalPrepareReceiptsCm (Tape)
open CofinalWidePortsMountCm (mainCursor write)
open PairedSubstitutionPeelCm (Band compiled bank)
open PairedPrivateOrdinalMountCm (countSource)
open CofinalPostNarrowRulesCm (Native Full narrowAt bandView bandAt reads)
open ReachedNarrowMultiRuleFramesCm (Multi certificates rules count)
open private band_apart wired gather counterAt clear from CofinalPostNarrowRulesCm
open private compilerLink copied pushed from PairedSubstitutionPeelCm

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 8900000
set_option synthInstance.maxSize 175000
open scoped Classical

private def compiler := (PairedPrivateOrdinalMountCm.load.seq gather).seq
  (compilerLink.subcall ReachedNarrowMultiRuleFramesCm.block)

def block : Block Tape := BitTape.Mod.Mount.hide ((wired.subcall compiler).seq clear)

private theorem cert_append (first later : List Multi) :
    certificates (first++later)=certificates first++certificates later := by
  simp [certificates,PrivateCompletionDictionaryCm.frames,batch,List.flatMap_append]

private theorem compile_reached (b : Store Band Cell) (N lo hi base room : ℕ) (key : T)
    (first later : List Multi) (cursor : b countSource=tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (firstRead : b PrivateSeededPairedBandsCm.firstKeyPort=(certificates first).reverse)
    (laterRead : b PrivateSeededPairedBandsCm.laterKeyPort=(certificates later).reverse)
    (fits : ReachedNarrowMultiRuleFramesCm.Fits room base (first++later)) :
    let fs := OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules base (first++later))
    ∃ work,compiler.Exec (bank b (Walk.bank [] [] [] [] []) (fun _=>[]) [])
      (bank b (Walk.place fs (num (base+count (first++later))) []) (fun _=>[]) []) work := by
  intro fs
  let scratch : Store Walk.Port Cell := fun _=>[]
  have start := PairedPrivateOrdinalMountCm.loaded b scratch N lo hi key base cursor
  have a := copied b scratch PrivateSeededPairedBandsCm.laterKeyPort base [] (certificates later) laterRead
  have c := pushed b scratch base [] (certificates later)
  have d := copied b scratch PrivateSeededPairedBandsCm.firstKeyPort base (certificates later++[])
    (certificates first) firstRead
  have e := pushed b scratch base (certificates later++[]) (certificates first)
  have ran := ReachedNarrowMultiRuleFramesCm.format (first++later) fits
  rw [cert_append,←List.append_nil (certificates later)] at ran
  have emit := compilerLink.subrun ran
    (m:=bank b (Walk.place (certificates first++(certificates later++[])) (num base) []) scratch [])
    (s:=bank b (Walk.place fs (num (base+count (first++later))) []) scratch [])
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (_|(_|(p|⟨⟩))) off
      · rfl
      · cases off
      · cases p <;> rfl
      · rfl)
  exact ⟨_,(start.seq ((a.seq c).seq (d.seq e))).seq emit⟩

theorem reached (m : Store Tape Cell) (N lo hi base room : ℕ) (key : T)
    (first later : List Multi) (cursor : m mainCursor=tape (CappedPrivateDescendantWalkCm.context N lo hi key base))
    (firstRead : bandView m PrivateSeededPairedBandsCm.firstKeyPort=(certificates first).reverse)
    (laterRead : bandView m PrivateSeededPairedBandsCm.laterKeyPort=(certificates later).reverse)
    (fits : ReachedNarrowMultiRuleFramesCm.Fits room base (first++later)) (blank : m narrowAt=[]) :
    let fs := OrderedPhysicalPeelCm.frames PhysicalSignedPeelingCm.atomTree (rules base (first++later))
    ∃ work,block.Exec m (write m narrowAt fs) work := by
  intro fs
  let b := bandView m
  let value := tape (num (base+count (first++later)))
  let updated := write m narrowAt fs
  let intermediate : Store Full Cell := fun p=>if p=counterAt then value else Block.fill Native updated p
  obtain ⟨_,ran⟩ := compile_reached b N lo hi base room key first later ((reads m).1.trans cursor) firstRead laterRead fits
  have mounted := wired.subrun ran (m:=Block.fill Native m) (s:=intermediate) (by
    rintro (p|(p|p))
    · rfl
    · cases p <;> first | rfl | exact blank.symm
    · rcases p with (q|⟨⟩)
      · cases q <;> rfl
      · rfl) (by
    rintro (p|(p|p))
    · change m (bandAt p)=intermediate (.inl (bandAt p))
      rw [show intermediate (.inl (bandAt p))=updated (bandAt p) from ite_eq_right (by nofun)]
      exact (ite_eq_right (band_apart p)).symm
    · cases p <;> first
      | exact (ite_eq_left rfl).symm
      | exact (ite_eq_right (by nofun)).symm
      | exact ((ite_eq_right (by nofun : (.inl narrowAt : Full)≠counterAt)).trans
          (ite_eq_left rfl)).symm
    · rcases p with (_|⟨⟩) <;> exact (ite_eq_right (by nofun)).symm) (by
    rintro (p|p) off
    · have apart : p≠narrowAt := by
        intro eq
        subst p
        cases (off.symm.trans (wired.forward compiled (.inl narrowAt) rfl))
      exact ((ite_eq_right (by nofun : (.inl p : Full)≠counterAt)).trans (ite_eq_right apart)).symm
    · have apart : (.inr p : Full)≠counterAt := by
        intro eq
        have same : p=(.inr (.inl .ctx) : Native) := Sum.inr.inj eq
        subst p
        cases (off.symm.trans (wired.forward (.inr (.inl .ctx)) counterAt rfl))
      exact (ite_eq_right apart).symm)
  have done : clear.Exec intermediate (Block.fill Native updated) (value.length+2) := by
    convert Block.clear_exec (m:=intermediate) (s:=Block.fill Native updated) (a:=value) counterAt
      (by simp [intermediate]) rfl (fun _ h => by simp [intermediate, Block.fill, h])
    unfold clear; congr 1; funext a b; exact Subsingleton.elim _ _
  exact ⟨_,BitTape.Mod.Mount.hide_exec (mounted.seq done)⟩

end CofinalPostNarrowMultiRulesCm

#print axioms CofinalPostNarrowMultiRulesCm.reached
