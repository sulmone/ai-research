/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowGroupedStripCarriersCm
public import NarrowCensusRankCountCm
public import NarrowScheduledGroupedMissCm

@[expose] public section

/-! A reached accepted rational report certifies the exact occupied
rank used by the grouped census. Its count is bounded by the Lane 2
smooth carrier and either parity can use the same bulk cap. -/
noncomputable section
namespace NarrowGroupedStripRationalSoundCm

open BitTape BitXCode FifthIncoming
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowGroupedStripCarriersCm (Certified)
open NarrowCensusRankCountCm (ranks)
open AuxiliaryPrintedScales (alphabet height)
open NarrowScheduledCapsCm (bulkCount)
open Coppersmith (kappa_u)

set_option maxRecDepth 28500
set_option maxHeartbeats 5200000

def divisor {N : ℕ} (R : Request N) (bulk : Bool) := if bulk then 1 else R.s.q

def job {N : ℕ} (R : Request N) (bulk : Bool) (i : ℕ) : BandParentCm.Job :=
  ⟨⟨false,N,R.params.base,R.params.y,BandCandidateCm.rational R.s.Q R.s.r (R.job i).v⟩,divisor R bulk⟩

theorem const {N : ℕ} (R : Request N) (bulk : Bool) (i : ℕ) :
    (BandCandidateCm.splitJobs bulk R (R.job i).v).left=(job R bulk i).input := by rfl

theorem accepted {N : ℕ} (R : Request N) (bulk : Bool) (i : ℕ) (r : Report)
    (reply : BandScreenCm.result (job R bulk i).quotient r=BandCandidateArchiveCm.reply true r) :
    BitPrivatePointInput.acceptTest R.params.y ((job R bulk i).quotient.cofactor) r.factors=true := by
  have tag := congrArg T.left reply
  change T.bit (BitPrivatePointInput.acceptTest R.params.y (job R bulk i).quotient.cofactor r.factors)=T.bit true at tag
  cases h : BitPrivatePointInput.acceptTest R.params.y (job R bulk i).quotient.cofactor r.factors
  · rw [h] at tag
    cases tag
  · rfl

inductive CertifiedPaid {N : ℕ} (R : Request N) (bulk : Bool) (field : ℕ) :
    ℕ→List (Option (T×T))→Prop
  | done (i : ℕ) : CertifiedPaid R bulk field i []
  | miss {i : ℕ} {rest : List (Option (T×T))}
      (next : CertifiedPaid R bulk field (i+1) rest) : CertifiedPaid R bulk field i (none::rest)
  | hit {i : ℕ} {rest : List (Option (T×T))} (rat : Report)
      (width : i.size≤BitYSource.Rank.width R.s) (got : Trial.got R i=true)
      (valid : (job R bulk i).valid=true)
      (reply : BandScreenCm.result (job R bulk i).quotient rat=BandCandidateArchiveCm.reply true rat)
      (next : CertifiedPaid R bulk field (i+1) rest) :
      CertifiedPaid R bulk field i (some (BandCandidateCm.metadata bulk field R i,ScreenReport.output rat)::rest)

theorem encoded {N : ℕ} {R : Request N} {bulk : Bool} {field i : ℕ} {rs : List (Option (T×T))}
    (seen : CertifiedPaid R bulk field i rs) : Certified R bulk field i rs := by
  induction seen with
  | done i => exact .done i
  | miss _ tail => exact .miss tail
  | hit rat width got _ _ _ tail => exact .hit rat width got tail

theorem every {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {R : Request N} {bulk : Bool} {field i : ℕ} {rs : List (Option (T×T))}
    (seen : CertifiedPaid R bulk field i rs) :
    ∀ j∈ranks i rs,Trial.got R j=true ∧
      divisor R bulk ∣ BandCandidateCm.rational R.s.Q R.s.r (R.job j).v ∧
      SmoothIntervals.smooth R.params.y (BandCandidateCm.rational R.s.Q R.s.r (R.job j).v/divisor R bulk) := by
  induction seen with
  | done => simp [ranks]
  | miss more tail => simpa [ranks] using tail
  | @hit i rest rat width got valid reply next ih =>
    intro j mem
    have chose : j=i ∨ j∈ranks (i+1) rest := by simpa [ranks] using mem
    rcases chose with same|later
    · subst j
      exact ⟨got,BandParentCm.marked_hit rh grh (job R bulk i) rat valid (accepted R bulk i rat reply)⟩
    · exact ih j later

theorem count {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {R : Request N} (s : ZMod R.s.q) {bulk : Bool} {field : ℕ} {rs : List (Option (T×T))}
    (seen : CertifiedPaid R bulk field 0 rs)
    (rep : s.val=R.s.slope) (qp : 0<R.s.q) (addr : R.s.Q∈fieldPrimes R.s.M)
    (offset : R.s.r∈offsets R.s.M)
    (shape : PhysicalStripFibres.low R.s.M R.s.V≤PhysicalStripFibres.high R.s.M R.s.V) :
    rs.countP Option.isSome≤
      (NarrowRationalAverageCm.carrier (NarrowRationalCapCm.numerators R.params.y R.s.M R.s.V (divisor R bulk))
        (divisor R bulk) R.s.Q R.s.r R.s.V).card := by
  apply NarrowCensusRankCountCm.fits R s rs rep qp _ addr offset shape (every rh grh seen)
  cases bulk <;> simp [divisor,qp]

theorem source {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {R : Request N} (s : ZMod R.s.q) {field : ℕ} {rs : List (Option (T×T))}
    (seen : CertifiedPaid R false field 0 rs)
    (rep : s.val=R.s.slope) (qp : 0<R.s.q) (addr : R.s.Q∈fieldPrimes R.s.M)
    (offset : R.s.r∈offsets R.s.M)
    (shape : PhysicalStripFibres.low R.s.M R.s.V≤PhysicalStripFibres.high R.s.M R.s.V)
    (B lo hi : ℝ) (cutoff : R.params.y=alphabet kappa_u lo N) (heightEq : R.s.M=height kappa_u N)
    (span : R.s.V=alphabet kappa_u ((hi+B)/2) N) :
    rs.countP Option.isSome≤ NarrowScheduledCapsCm.sourceCount B lo hi N R.s.q (R.s.Q,R.s.r) := by
  simpa only [divisor,Bool.false_eq_true,ite_false,cutoff,heightEq,span,NarrowScheduledCapsCm.sourceCount,Prod.fst,Prod.snd] using
    count rh grh s seen rep qp addr offset shape

theorem bulk {N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {R : Request N} (s : ZMod R.s.q) {field : ℕ} {rs : List (Option (T×T))}
    (seen : CertifiedPaid R true field 0 rs)
    (rep : s.val=R.s.slope) (qp : 0<R.s.q) (addr : R.s.Q∈fieldPrimes R.s.M)
    (offset : R.s.r∈offsets R.s.M)
    (shape : PhysicalStripFibres.low R.s.M R.s.V≤PhysicalStripFibres.high R.s.M R.s.V)
    (B lo : ℝ) (cutoff : R.params.y=alphabet kappa_u lo N) (heightEq : R.s.M=height kappa_u N)
    (span : R.s.V=alphabet kappa_u B N) :
    rs.countP Option.isSome≤bulkCount B lo N (R.s.Q,R.s.r) := by
  simpa only [divisor,ite_true,cutoff,heightEq,span,bulkCount,Prod.fst,Prod.snd] using
    count rh grh s seen rep qp addr offset shape

end NarrowGroupedStripRationalSoundCm

#print axioms NarrowGroupedStripRationalSoundCm.source
#print axioms NarrowGroupedStripRationalSoundCm.bulk
