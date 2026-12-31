/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshProbeTapeCm
public import Wave3GProbeVisitRate
import all FreshProbeTapeCm

@[expose] public section

noncomputable section

namespace Wave3GProbePrefetchMount

open BitTape BitXCode BitYCost
open BitYFamily (Resident Q Lookups)
open BitYProbeCount (Correct)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open FairStoppedSuffix.Reader
open FreshProbeTapeCm

set_option maxRecDepth 26000
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 5000
open scoped Classical

variable {N slots : ℕ} {n : FieldSlot slots→ℕ}
  (P : ∀ i, Proposal N (n i)) (F : ∀ i, FieldIncidences.Form (n i+2))
  (same : ∀ i,F i=(P i).form) (a : FieldSlot slots→ProbeNumbers)
  (cert : ∀ i,a i=numbers (P i) (LateUniformProbeFamily.width N)) (ok : Correct) (A : ℕ)

variable {d p f y : T} {L K B H W : ℕ}

theorem prefetch_depth
    (resident : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K≤B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i)≤H)
    (fit : ReplyFits N slots A L B H W d p f y) :
    (reader P ok).depth≤cap N slots L B H := by
  obtain ⟨w,x,len,read⟩ := Wave3GFixedPrefix.deepest (reader P ok)
  obtain ⟨used,out,split,bound,_,_⟩ := probe_exec P F same a cert ok A resident fees source fit read
  simpa only [←len,split,List.append_nil] using bound

private theorem ready_prefetch
    (resident : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K≤B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i)≤H)
    (fit : ReplyFits N slots A L B H W d p f y) :
    BitTape.Private.Observe.Ready (reader P ok) program (header N slots A d p f y)
      (visit N slots L B H) (cap N slots L B H) W (Reply P) := by
  intro w short
  obtain ⟨out,call,read⟩ := probe_call P F same a cert ok A resident fees source w
  refine ⟨out,call,fit w short out call,?_⟩
  cases eq : (reader P ok).read w with
  | none => rw [eq] at read; exact read
  | some pair =>
    obtain ⟨x,t⟩ := pair
    rw [eq] at read
    refine ⟨?_,t,read⟩
    obtain ⟨u,rfl,_⟩ := read
    nofun

/-- Replace the repeated prefix observer by one execution at the full
safe probe prefix, preserving the actual reader outcome. -/
theorem mounted_probe
    (resident : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K≤B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i)≤H)
    (fit : ReplyFits N slots A L B H W d p f y) (w : Stream) :
    let c := visit N slots L B H
    let m := cap N slots L B H
    let h := header N slots A d p f y
    ∃ x out rest,
      (reader P ok).read (BitZFair.readPrefix m w)=some (x,rest) ∧ Reply P x out ∧
      (Wave3GFixedPrefix.program program).Exec
        (Wave3GFixedPrefix.bank (ScanReader.waiting h []) m)
        (Wave3GFixedPrefix.bank (ScanReader.state (BitZFair.readPrefix m w) out false) 0)
        (BitZFair.readPrefix m w) (Wave3GFixedPrefix.work program h c m W) ∧
      Draw.Covers w 0 (BitZFair.readPrefix m w) :=
  Wave3GFixedPrefix.mounted (ready_prefetch P F same a cert ok A resident fees source fit)
    (prefetch_depth P F same a cert ok A resident fees source fit) w

/-- Both implementations of the literal probe book have the same payoff.
The prefetch variant uses the entire bounded bit slice. -/
theorem payoff_eq
    (resident : Resident P F same a cert ok A d p f y L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N (n i) A (F i) (a i) 220 K≤B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i)≤H)
    (fit : ReplyFits N slots A L B H W d p f y)
    (bad : Option (LateUniformProbeFamily.Tuple P)→Bool) :
    BitZFair.law.real (Wave3GFixedPrefix.event (cap N slots L B H) (reader P ok) bad) =
      BitZFair.law.real (Wave3FReaderFair.event (reader P ok) bad) := by
  rw [Wave3GFixedPrefix.fixed_probability _ _ _
    (prefetch_depth P F same a cert ok A resident fees source fit),
    Wave3FReaderFair.fair_probability]

end Wave3GProbePrefetchMount

#print axioms Wave3GProbePrefetchMount.prefetch_depth
#print axioms Wave3GProbePrefetchMount.mounted_probe
#print axioms Wave3GProbePrefetchMount.payoff_eq
