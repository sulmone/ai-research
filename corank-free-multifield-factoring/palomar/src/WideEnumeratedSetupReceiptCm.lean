/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideEnumeratedCofinalPlanCm
public import CofinalGroupedAndWideCm
public import WideDirectContextWireCm
public import Batteries.Tactic.OpenPrivate
import all CofinalGroupedAndWideCm
import all FreshAuxSetupFromGeometryCm
import all CofinalFreshAuxCm

@[expose] public section

/-! Expose the original saved plan, assembled geometry, and probe archive
from the same grouped-to-wide execution. -/
noncomputable section
namespace WideEnumeratedSetupReceiptCm

open BitTape BitXCode
open BitYBaseCalls (Coefficients initBody)
open CofinalWideNumericCm (level height probeWidth fuel)
open ExpandedRadixRecoveryCm (drawSub overlay overlay_at overlay_off injection_off)
open private boot aux from FreshAuxSetupFromGeometryCm
open private setup from CofinalFreshAuxCm
open CofinalGroupedAndWideCm (wide)
open CofinalGroupedAndWideCm (oldLink)
open private stopped from CofinalGroupedAndWideCm

set_option maxRecDepth 37500
set_option maxHeartbeats 8300000
set_option synthInstance.maxSize 140000

abbrev Q := ProbePlanNumbersCm.Query
abbrev Wide := CofinalGroupedAndWideCm.Wide
abbrev Live := CofinalGroupedAndWideCm.Tape
abbrev Before := CofinalGroupedAndWideCm.Before

def savedAt : Live := CofinalGroupedAndWideCm.widePort FreshAuxAfterMainCm.auxSaved

theorem saved_alias : savedAt=.inl (.inl (.inl FreshAuxAfterMainCm.saved)) := by rfl

def resident (out : Store Live Cell) : Store Wide Cell :=
  fun it=>out (CofinalGroupedAndWideCm.widePort it)

def closure (n : ℕ) (built : T) : T := .pair (.lam initBody) (FreshSeedMountCm.config n built)

def Opened (q : Q) (w : Stream) :=
  ∀ built, Coefficients q.N (level q) built → ∃ s bits price,
    FreshAuxProbeMountCm.block.Exec
      (FreshAuxProbeMountCm.start
       (SetupFromGeometryCm.readyBank q.N (level q) (height q) 1 (probeWidth q) (fuel q) built))
      s bits price ∧ Draw.Covers w 0 bits

private theorem opened (q : Q) (j f : ℕ) (w : Stream) (drawField : Opened q w) :
    ∃ (out : Store FreshAuxSetupFromGeometryCm.Tape Cell)
      (s : Store FreshAuxProbeMountCm.Tape Cell) (bits : List Bool) (work : ℕ) (built : T),
      FreshAuxSetupFromGeometryCm.block.Exec
        (FreshAuxSetupFromGeometryCm.initial q.N j f (level q) (height q) 1 (probeWidth q) (fuel q))
        out bits work ∧ Draw.Covers w 0 bits ∧ Coefficients q.N (level q) built ∧
      out (.inl (.inl (.inl .d)))=
        TreeIO.tape (FreshSetupPacketCm.payload q.N (level q) (height q) 1 (closure (level q) built)) ∧
      ∀ i,out (FreshAuxSetupFromGeometryCm.auxPort i)=s i := by
  obtain ⟨built,bootWork,verified,formed⟩ :=
    SetupFromGeometryCm.exec q.N j f (level q) (height q) 1 (probeWidth q) (fuel q)
  obtain ⟨s,bits,probeWork,drew,fair⟩ := drawField built verified
  let u := closure (level q) built
  let data := FreshSetupPacketCm.payload q.N (level q) (height q) 1 u
  let header := ScanReader.buffer (FreshAddressTapeCm.header q.N (height q)) []
  let seed := AddressPoolCm.seed q.N (level q) u
  let configured := FreshSetupBootCm.configured q.N j f data false
  let middle := TreeIO.tape (.pair header seed)
  let count := Compact.bin 1
  let armed := FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank configured
      (SetupFromGeometryCm.readyBank q.N (level q) (height q) 1 (probeWidth q) (fuel q) built) middle count)
    (fun _=>[])
  let final := FreshAuxSetupFromGeometryCm.store
    (FreshSetupEntryCm.bank configured (fun i=>s (.inl i)) middle count)
    (fun i=>s (.inr i))
  have prep := boot.subrun formed
    (m:=FreshAuxSetupFromGeometryCm.initial q.N j f (level q) (height q) 1 (probeWidth q) (fuel q)) (s:=armed)
    (fun _=>rfl) (fun _=>rfl) (by rintro (_|_) h <;> first | rfl | cases h)
  have live := aux.drawRun drew (m:=armed) (s:=final)
    (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (by rintro (((_ | _) | i) | _) h <;> first | rfl | (cases i <;> rfl) | cases h)
  exact ⟨final,s,bits,bootWork+1+probeWork,built,
    by simpa only [FreshAuxSetupFromGeometryCm.block,List.nil_append] using prep.draw.seq live,
    fair,verified,rfl,by rintro (_|_) <;> rfl⟩

/-- The whole mounted bank, including its plan and geometry, is reached. -/
theorem wide_reached (q : Q) (j f : ℕ) (w : Stream) (drawField : Opened q w) :
    ∃ (out : Store Wide Cell)
      (s : Store FreshAuxProbeMountCm.Tape Cell) (bits : List Bool) (work : ℕ) (built : T),
      CofinalWideSetupCm.block.Exec (CofinalWideSetupCm.initial q j f) out bits work ∧
      Draw.Covers w 0 bits ∧ Coefficients q.N (level q) built ∧
      out FreshAuxAfterMainCm.auxSaved=TreeIO.tape (ProbePlanNumbersCm.saved q) ∧
      out WideDirectContextWireCm.geometryAt=
        TreeIO.tape (FreshSetupPacketCm.payload q.N (level q) (height q) 1 (closure (level q) built)) ∧
      ∀ i,out (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))=s i := by
  obtain ⟨fee,pre⟩ := CofinalWideSetupCm.numerals q j f
  obtain ⟨next,s,bits,work,built,run,fair,verified,geometry,archive⟩ := opened q j f w drawField
  let ready := CofinalWideSetupCm.ready q j f
  let final := overlay setup ready next
  have mounted := drawSub setup CofinalFreshAuxCm.port (fun _=>rfl) run (CofinalWideSetupCm.connected q j f)
  have off : setup.fromSlot FreshAuxAfterMainCm.auxSaved=none := by
    apply injection_off
    rintro (((c | (t | (_ | b))) | mid) | extra) same
    · cases c <;> cases same
    · cases same
    · cases same
    · cases b <;> cases same
    · cases mid <;> cases same
    · cases same
  have source : ready FreshAuxAfterMainCm.auxSaved=TreeIO.tape (ProbePlanNumbersCm.saved q) := rfl
  exact ⟨final,s,bits,fee+1+work,built,
    by simpa only [CofinalWideSetupCm.block,List.nil_append] using pre.draw.seq mounted,
    fair,verified,(overlay_off setup ready next off).trans source,
    (overlay_at setup ready next (i:=.inl (.inl (.inl .d))) rfl).trans geometry,
    fun i=>(overlay_at setup ready next (i:=FreshAuxSetupFromGeometryCm.auxPort i) rfl).trans (archive i)⟩

theorem grouped_reached (mainStage : Draw.Block PrivateThenSetupCm.Setup)
    (q : Q) (j f : ℕ) (w : Stream)
    {start previous : Store Before Cell} {head : List Bool} {prior : ℕ}
    (first : (GroupedAuxAfterMainCm.block mainStage).Exec start previous head prior)
    (covers : Draw.Covers w 0 head)
    (admitted : CofinalGroupedAndWideCm.admitted (peek (CofinalGroupedAndWideCm.bank previous))=true)
    (read : previous (.inl (.inl FreshAuxAfterMainCm.saved))=TreeIO.tape (ProbePlanNumbersCm.saved q))
    (original : previous (.inl (.inl (FreshAuxAfterMainCm.original .x)))=Compact.bin q.N)
    (index : previous (.inl (.inl (FreshAuxAfterMainCm.original .j)))=Compact.bin j)
    (cutoff : previous (.inl (.inl (FreshAuxAfterMainCm.original .f)))=Compact.bin f)
    (openField : Opened q (Fair.drop head.length w)) :
    ∃ (out : Store Live Cell)
      (s : Store FreshAuxProbeMountCm.Tape Cell) (rest : List Bool) (work : ℕ) (built : T),
      (CofinalGroupedAndWideCm.block mainStage).Exec (CofinalGroupedAndWideCm.bank start)
        out (head++rest) (prior+1+(work+2)) ∧ Draw.Covers w 0 (head++rest) ∧
      Coefficients q.N (level q) built ∧
      out savedAt=TreeIO.tape (ProbePlanNumbersCm.saved q) ∧
      resident out WideDirectContextWireCm.geometryAt=
        TreeIO.tape (FreshSetupPacketCm.payload q.N (level q) (height q) 1 (closure (level q) built)) ∧
      ∀ i,resident out (CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i))=s i := by
  obtain ⟨localOut,s,rest,work,built,run,tail,verified,savedPlan,geo,probes⟩ :=
    wide_reached q j f (Fair.drop head.length w) openField
  let before := CofinalGroupedAndWideCm.bank previous
  let out := overlay wide before localOut
  have front := oldLink.drawRun first (m:=CofinalGroupedAndWideCm.bank start) (s:=before)
    (fun _=>rfl) (fun _=>rfl) (by
      rintro (i|_) none
      · cases (none.symm.trans (oldLink.forward i (.inl i) rfl))
      · rfl)
  have live := drawSub wide CofinalGroupedAndWideCm.widePort (fun _=>rfl) run
    (CofinalGroupedAndWideCm.same_start q j f previous read original index cutoff)
  have continued := Draw.Block.choose_yes (D:=stopped) (cond:=CofinalGroupedAndWideCm.admitted) admitted live
  have tailCovers : Draw.Covers w (0+head.length) rest := by
    simpa only [Nat.zero_add,Nat.add_zero] using ((Fair.covers_drop _ _ _ _).mp tail)
  exact ⟨out,s,rest,work,built,front.seq continued,Draw.covers_append.mpr ⟨covers,tailCovers⟩,verified,
    (overlay_at wide before localOut (i:=FreshAuxAfterMainCm.auxSaved) rfl).trans savedPlan,
    (overlay_at wide before localOut (i:=WideDirectContextWireCm.geometryAt) rfl).trans geo,
    fun i=>(overlay_at wide before localOut (i:=CofinalFreshAuxCm.port (FreshAuxSetupFromGeometryCm.auxPort i)) rfl).trans (probes i)⟩

end WideEnumeratedSetupReceiptCm

#print axioms WideEnumeratedSetupReceiptCm.wide_reached
#print axioms WideEnumeratedSetupReceiptCm.grouped_reached
