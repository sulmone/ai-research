/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GCompactProbeMount
import all Wave3GCompactProbeMount
import all FreshProbeTapeCm

@[expose] public section

noncomputable section

namespace Wave3GCompactProbePaid

open BitTape BitXCode BitYCost
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open NativeProbeIdealField (count)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open FreshProbeTapeCm (reader)
open Wave3GCompactProbeMount
open scoped Classical

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 20000

variable {N slots : ℕ} {n : FieldSlot slots → ℕ}
    (P : ∀ i, Proposal N (n i)) (F : ∀ i, FieldIncidences.Form (n i+2))
    (same : ∀ i,F i=(P i).form) (a : FieldSlot slots→ProbeNumbers)
    (cert : ∀ i,a i=numbers (P i) (LateUniformProbeFamily.width N)) (ok : Correct) (A : ℕ)
variable {d p f y : T} {L K B H : ℕ}

/-- Exact fixed-prefix physical probe execution with a compact output.
Its output-width cap follows from the fields' numerical bounds. -/
theorem mounted (res : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K≤B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i)≤H)
    (big : 64≤N.size) (degrees : ∀i,2*(n i+2)≤N.size)
    (coeff : ∀i t,((P i).form t).natAbs≤N) (w : Stream) :
    let c := visit N slots L B H
    let m := cap N slots L B H
    let h := header N slots A d p f y
    ∃ x tail,
      (reader P ok).read (BitZFair.readPrefix m w)=some (x,tail) ∧
      (Wave3GFixedPrefix.program program).Exec
        (Wave3GFixedPrefix.bank (ScanReader.waiting h []) m)
        (Wave3GFixedPrefix.bank (ScanReader.state (BitZFair.readPrefix m w) (encoded P x) false) 0)
        (BitZFair.readPrefix m w)
        (Wave3GFixedPrefix.work program h c m (limitWidth N slots)) ∧
      Draw.Covers w 0 (BitZFair.readPrefix m w) := by
  intro c m h
  have small (i : FieldSlot slots) : count (P i)≤N.size^8 :=
    PhysicalProbeSourceLaw.singleCap (P i) big (degrees i) (coeff i)
  have call (bits : List Bool) := compact_call P F same a cert ok A res fees source small bits
  let R := fun x out => out=encoded P x
  have ready : BitTape.Private.Observe.Ready (reader P ok) program h c m (limitWidth N slots) R := by
    intro bits _
    refine ⟨output P ((reader P ok).read bits),call bits,output_width P big degrees coeff _,?_⟩
    cases (reader P ok).read bits with
    | none => rfl
    | some answer =>
      obtain ⟨x,t⟩ := answer
      refine ⟨?_,rfl⟩
      cases x <;> nofun
  have parses : Observe.Parses (reader P ok) program.left h c := by
    intro bits
    obtain ⟨body,capture,eq,eval⟩ := call bits
    have left : program.left=body := by rw [eq]; rfl
    have right : capture=.nil := by
      have e := congrArg T.right eq
      exact e.symm
    subst capture
    rw [left]
    rw [eq] at eval
    refine ⟨_,eval,?_⟩
    cases (reader P ok).read bits with
    | none => simp [Wave3GCompactProbeMount.output]
    | some answer =>
      obtain ⟨x,t⟩ := answer
      cases x <;> simp [Wave3GCompactProbeMount.output,encoded]
  obtain ⟨x,out,tail,read,rep,run,covers⟩ :=
    Wave3GFixedPrefix.mounted ready (Wave3GFixedPrefix.parser_depth parses) w
  change out=encoded P x at rep
  exact ⟨x,tail,read,rep ▸ run,covers⟩

end Wave3GCompactProbePaid

#print axioms Wave3GCompactProbePaid.mounted
