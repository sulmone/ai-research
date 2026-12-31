/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideProbeSavedRowCm
public import WideSingletonArchiveCm
public import SetupFromGeometryCm

@[expose] public section

/-! Follow the single accepted Wide field from its exact setup input
through address selection, coefficient archive and compact probe book. -/
noncomputable section
namespace WideReachedSizedSetupCm

open BitTape BitXCode BitYCost
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR baseForm)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open BitYSetup (PricedRow)
open BitYBaseCalls (Coefficients initBody)
open BitTape.ScanReader (buffer)
open TreeIO (tape)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 7300000

abbrev closure (n : ℕ) (built : T) := T.pair (.lam initBody) (FreshSeedMountCm.config n built)

theorem reached {N n M Q r L K B H : ℕ} [NeZero N] (A : ℕ) (built : T) (coefficients : Coefficients N n built)
    (fair : Stream) {bits rest tail : List Bool} {leaf : Accepted n}
    (cover : Draw.Covers fair 0 bits)
    (chosen : (FreshAddressTapeCm.reader N M).read bits=some (.row (Q,r),rest))
    (hit : SharedRootDrawCm.slotRun (N:=N) (baseForm N n) Q r rest=some (.row leaf,tail))
    (P : FieldSlot 0 → Proposal N n) (F : FieldSlot 0 → FieldIncidences.Form (n+2))
    (same : ∀ i,F i=(P i).form) (a : FieldSlot 0 → ProbeNumbers)
    (cert : ∀ i,a i=numbers (P i) (LateUniformProbeFamily.width N)) (ok : Correct)
    (tables : ∀ payload,RL (PricedRow n (BitYProbeCount.access (n+3)+20)) [leaf] payload →
      Resident P F same a cert ok A (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload) L K)
    (fees : ∀ i,BitYProbeCount.fieldPrice N n A (F i) (a i) 220 K ≤ B)
    (source : ∀ i,BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H)
    (big : 64 ≤ N.size) (degrees : 2*(n+2) ≤ N.size) (coeff : ∀ i t,((P i).form t).natAbs ≤ N) :
    let fuel := Wave3GCompactProbeMount.cap N 0 L B H
    ∃ used probeBits raw out bill,
      bits=used++tail ∧ probeBits=BitZFair.readPrefix fuel (Fair.drop used.length fair) ∧
      OutcomeR N (Strong n) (.row leaf) raw ∧ (LiveSharedPoolCm.entry raw).length ≤ WideSingletonArchiveCm.W N n Q r ∧
      FreshAuxProbeMountCm.block.Exec
        (FreshAuxProbeMountCm.start (SetupFromGeometryCm.readyBank N n M 1 A fuel built)) out (used++probeBits) bill ∧
      Draw.Covers fair 0 (used++probeBits) ∧ out (.inl (.inr none))=LiveSharedPoolCm.entry raw := by
  intro fuel
  let u := closure n built
  obtain ⟨init,m,v,left,right,calls⟩ := FreshSeedMountCm.callbacks coefficients Q r
  obtain ⟨addr,drawn,raw,split,record,fits,run⟩ := WideSingletonArchiveCm.slot init left right calls chosen hit
  let used := addr++drawn
  let saved := LiveSharedPoolCm.entry raw
  let header := tape (buffer (FreshAddressTapeCm.header N M) [])
  let seed := AddressPoolCm.seed N n u
  let stage := LiveSharedPoolCm.idle (SharedSlotTapeCm.header N n Q r u) 0 saved
  let limit := (tape (buffer (SharedSlotTapeCm.header N n Q r u) [])).length+WideSingletonArchiveCm.W N n Q r
  have usedCover : Draw.Covers fair 0 used := by
    rw [split] at cover
    exact (Draw.covers_append.mp cover).1
  have room : ∀ it,(stage it).length ≤ limit := by
    rintro (i|i)
    · cases i <;> exact Nat.zero_le _
    · rcases i with (_|b)
      · exact Nat.zero_le _
      · cases b
        · exact Nat.le_add_right _ _
        · exact fits.trans (Nat.le_add_left _ _)
  rw [←FreshAuxPoolCm.active_address] at run
  have finish : FreshAuxPoolCm.Trace header (tape seed) 0 (stage FreshAuxPoolCm.archive++[]) saved
      (Fair.drop used.length fair) [] 0 := by
    change FreshAuxPoolCm.Trace header (tape seed) 0 (saved++[]) saved _ [] 0
    rw [List.append_nil]
    exact .stop _ _
  have trace := FreshAuxPoolCm.Trace.step (n:=0) (rows:=[]) run room usedCover finish
  simp only [List.append_nil] at trace
  have valid : List.Forall₂ (OutcomeR N (Strong n)) [.row leaf] [raw] := .cons record .nil
  have length : [raw].length ≤ 1 := List.length_singleton.le
  have accepted : AcceptedFieldArchiveCm.accepted ([.row leaf] : List (Outcome N (Accepted n)))=[leaf] := rfl
  have one : (AcceptedFieldArchiveCm.accepted ([.row leaf] : List (Outcome N (Accepted n)))).length=0+1 :=
    congrArg List.length accepted
  have mountedTables (payload : T)
      (catalog : RL (PricedRow n (BitYProbeCount.access (n+3)+20))
        (AcceptedFieldArchiveCm.accepted ([.row leaf] : List (Outcome N (Accepted n)))) payload) :=
    tables payload (accepted ▸ catalog)
  let fuelWord := BitZFair.readPrefix fuel (Fair.drop used.length fair)
  obtain ⟨book,last,work,_,probeCover,probeRun⟩ :=
    WideProbeArchiveRetainedCm.run P F same a cert ok A (Fair.drop used.length fair) [.bit true]
      valid length one mountedTables fees source big degrees coeff
  have sameArchive : FieldArchiveDecodeCm.archive ([raw].map fun z=>.pair z .nil)=saved := by
    simp [FieldArchiveDecodeCm.archive,saved,LiveSharedPoolCm.entry]
  rw [sameArchive] at probeRun
  have nonempty : saved≠[] := by
    intro empty
    have length := congrArg List.length empty
    change (tape (.pair raw .nil)).length=0 at length
    simp only [TreeIO.tape_len,TreeIO.pair_width,TreeIO.nil_width] at length
    omega
  obtain ⟨out,bill,actual,law,preserved⟩ :=
    WideProbeSavedRowCm.continued header saved (ProbeBookEntryCm.inputPrefix N n A) [.bit true] seed fuel
      trace nonempty probeRun probeCover
  exact ⟨used,fuelWord,raw,out,bill,split,rfl,record,fits,actual,law,preserved⟩

end WideReachedSizedSetupCm

#print axioms WideReachedSizedSetupCm.reached
