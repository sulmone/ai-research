/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideCanonicalSetupFromGeometryCm
public import WideReachedSizedSetupCm
public import WideEnumeratedSetupReceiptCm
public import Batteries.Tactic.OpenPrivate
import all FreshAuxSetupFromGeometryCm
import all CofinalFreshAuxCm
import all CofinalWideSetupCm
import all ExpandedRadixRecoveryCm

@[expose] public section

/-! Preserve the measured geometry and original singleton archive
through the real cofinal Wide setup block and its live field ports. -/
noncomputable section
namespace WideCanonicalFreshOpenCm

open BitTape BitXCode
open FreshSetupBootCm (configured)
open FreshSetupEntryCm (bank)
open FreshAuxSetupFromGeometryCm (store auxPort)
open SetupFromGeometryCm (readyBank)
open WideLiteralFreshSeedCm (actual)
open WideActualFreshSetupGeometryCm (closure)
open ProbePlanNumbersCm (Query)
open CofinalWideNumericCm (level height probeWidth fuel)
open ExpandedRadixRecoveryCm (drawSub overlay_at injection_off overlay_off)
open private boot aux from FreshAuxSetupFromGeometryCm
open private setup from CofinalFreshAuxCm

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 7100000

abbrev saved : FreshAuxProbeMountCm.Tape := .inl (.inr none)

theorem opened (N index cutoff n h A fuel : ℕ) (w : Stream)
    {s : Store FreshAuxProbeMountCm.Tape Cell} {bits : List Bool} {paid : ℕ}
    (run : FreshAuxProbeMountCm.block.Exec
      (FreshAuxProbeMountCm.start (readyBank N n h 1 A fuel (actual N n h))) s bits paid)
    (fair : Draw.Covers w 0 bits) :
    ∃ out,FreshAuxSetupFromGeometryCm.block.Exec (FreshAuxSetupFromGeometryCm.initial N index cutoff n h 1 A fuel)
      out bits (WideCanonicalSetupFromGeometryCm.price N n h 1+1+paid) ∧
      Draw.Covers w 0 bits ∧
      out (.inl (.inl (.inl .d)))=TreeIO.tape (FreshSetupPacketCm.payload N n h 1 (closure N n h)) ∧
      ∀ i,out (auxPort i)=s i := by
  obtain ⟨_,formed⟩ := WideCanonicalSetupFromGeometryCm.exec N index cutoff n h 1 A fuel
  let u := closure N n h
  let data := FreshSetupPacketCm.payload N n h 1 u
  let header := ScanReader.buffer (FreshAddressTapeCm.header N h) []
  let seed := AddressPoolCm.seed N n u
  let publicState := configured N index cutoff data false
  let mid := TreeIO.tape (.pair header seed)
  let tally := Compact.bin 1
  let armed := store (bank publicState (readyBank N n h 1 A fuel (actual N n h)) mid tally) (fun _=>[])
  let out := store (bank publicState (fun i=>s (.inl i)) mid tally) (fun i=>s (.inr i))
  have front := boot.subrun formed (m:=FreshAuxSetupFromGeometryCm.initial N index cutoff n h 1 A fuel) (s:=armed)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) off <;> first | rfl | cases off)
  have second := aux.drawRun run (m:=armed) (s:=out)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by rintro (((_|_)|j)|_) off <;> first | rfl | (cases j <;> rfl) | cases off)
  have executed : FreshAuxSetupFromGeometryCm.block.Exec
      (FreshAuxSetupFromGeometryCm.initial N index cutoff n h 1 A fuel) out bits
      (WideCanonicalSetupFromGeometryCm.price N n h 1+1+paid) := by
    simpa only [FreshAuxSetupFromGeometryCm.block,List.nil_append] using front.draw.seq second
  exact ⟨out,executed,fair,rfl,by rintro (_|_) <;> rfl⟩

theorem reached (q : Query) (j f : ℕ) (w : Stream)
    {s : Store FreshAuxProbeMountCm.Tape Cell} {bits : List Bool} {work : ℕ} {raw : T}
    (run : FreshAuxProbeMountCm.block.Exec
      (FreshAuxProbeMountCm.start (readyBank q.N (level q) (height q) 1 (probeWidth q) (fuel q)
        (actual q.N (level q) (height q)))) s bits work)
    (cover : Draw.Covers w 0 bits) (row : s saved=LiveSharedPoolCm.entry raw) :
    ∃ out bill,CofinalWideSetupCm.block.Exec (CofinalWideSetupCm.initial q j f) out bits bill ∧
      Draw.Covers w 0 bits ∧
      out FreshAuxAfterMainCm.auxSaved=TreeIO.tape (ProbePlanNumbersCm.saved q) ∧
      out WideDirectContextWireCm.geometryAt=TreeIO.tape
        (FreshSetupPacketCm.payload q.N (level q) (height q) 1 (closure q.N (level q) (height q))) ∧
      out WideDirectContextWireCm.rowsAt=LiveSharedPoolCm.entry raw ∧
      ∀ i,out (CofinalFreshAuxCm.port (auxPort i))=s i := by
  obtain ⟨fee,pre⟩ := CofinalWideSetupCm.numerals q j f
  obtain ⟨next,native,fair,geometry,book⟩ := opened q.N j f (level q) (height q) (probeWidth q) (fuel q) w run cover
  let ready := CofinalWideSetupCm.ready q j f
  let final := ExpandedRadixRecoveryCm.overlay setup ready next
  have mounted := drawSub setup CofinalFreshAuxCm.port (fun _=>rfl) native (CofinalWideSetupCm.connected q j f)
  have off : setup.fromSlot FreshAuxAfterMainCm.auxSaved=none := by
    apply injection_off
    rintro (((c | (t | (_ | b))) | mid) | extra) same
    · cases c <;> cases same
    · cases same
    · cases same
    · cases b <;> cases same
    · cases mid <;> cases same
    · cases same
  have plan : ready FreshAuxAfterMainCm.auxSaved=TreeIO.tape (ProbePlanNumbersCm.saved q) := rfl
  have preserved : ∀ i,final (CofinalFreshAuxCm.port (auxPort i))=s i := fun i=>
    (overlay_at setup ready next (i:=auxPort i) rfl).trans (book i)
  exact ⟨final,_,by simpa only [CofinalWideSetupCm.block,List.nil_append] using pre.draw.seq mounted,
    fair,(overlay_off setup ready next off).trans plan,
    (overlay_at setup ready next (i:=.inl (.inl (.inl .d))) rfl).trans geometry,
    (preserved saved).trans row,preserved⟩

end WideCanonicalFreshOpenCm

#print axioms WideCanonicalFreshOpenCm.opened
#print axioms WideCanonicalFreshOpenCm.reached
