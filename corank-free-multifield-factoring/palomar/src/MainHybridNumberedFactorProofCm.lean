/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridReturnedRationalCm
public import CappedPrivateDescendantDemandCm

@[expose] public section

/-! The actual chronological Main receipt keeps the certified rational
factor lists of the reached descendant words. -/
noncomputable section
namespace MainHybridNumberedFactorProofCm

open BitXCode (T)
open BitTape.Private.Entry (Setting)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open PrivateWordProduct (Records)
open BitDirectPrivateSlots (primes)
open MainHybridReaderCm (source)
open MainHybridReturnedRationalCm (Certified)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantDemandCm (Record frame)

set_option autoImplicit false
set_option maxRecDepth 28500
set_option maxHeartbeats 4900000

variable {N k : ℕ}

def CertifiedRecord (item : Outcome N Records) : Prop :=
  ∀ rs, item=.row rs → ∀ rec∈rs,∀ a∈rec.2,Certified a

theorem scanned (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    (fs : SmallPart.Factors) {coins tail : List Bool} {item : Outcome N Records}
    (hit : primes (source c a) fs coins=some (item,tail)) : CertifiedRecord item := by
  induction fs generalizing coins tail item with
  | nil =>
    rw [primes] at hit
    cases hit
    intro rs eq
    cases eq
    simp
  | cons pe rest ih =>
    rw [primes] at hit
    rcases hitSingle : source c a pe.1 coins with _|⟨value,left⟩
    · rw [hitSingle] at hit
      cases hit
    rw [hitSingle,Option.bind_some] at hit
    cases value with
    | failed =>
      cases hit
      intro rs eq
      cases eq
    | factor p proper =>
      cases hit
      intro rs eq
      cases eq
    | row word =>
      obtain ⟨⟨o,next⟩,reach,eq⟩ := Option.map_eq_some_iff.mp hit
      change (PrivateFactorSearchLoop.consReturned pe word o,next)=(item,tail) at eq
      cases eq
      cases o with
      | failed =>
        intro rs eq
        cases eq
      | factor p proper =>
        intro rs eq
        cases eq
      | row lower =>
        intro rs eq
        change Outcome.row ((pe,word)::lower)=Outcome.row rs at eq
        cases eq
        intro rec mem atom appears
        rcases List.mem_cons.mp mem with row | row
        · subst rec
          exact MainHybridReturnedRationalCm.source_factors c a geometry hitSingle atom appears
        · exact (ih reach lower rfl) rec row atom appears

theorem accepted {Q r : ℕ} (row : CappedPrivateDescendantSlotCm.Row N) {item : Outcome N Records}
    (cert : CertifiedRecord item) : CertifiedRecord (CappedPrivateDescendantSlotCm.result Q r row item) := by
  intro rs eq
  cases item with
  | failed => cases eq
  | factor p proper => cases eq
  | row returned =>
    change (if CappedPrivateDescendantSlotCm.accepted Q r row returned then Outcome.row returned else .failed)=Outcome.row rs at eq
    by_cases h : CappedPrivateDescendantSlotCm.accepted Q r row returned=true
    · rw [ite_eq_left h] at eq
      cases eq
      exact cert _ rfl
    · rw [ite_eq_right h] at eq
      cases eq

theorem recorded (c : Plan N) (a : Setting k N) (geometry : MainHybridParityCm.Geometry a)
    {field ctx : T} {lo hi Q r C W : ℕ} {i : ℕ}
    {rows : List (CappedPrivateDescendantSlotCm.Row N)} {receipts : List T} {coins tail : List Bool} {work : ℕ}
    (trace : CappedPrivateDescendantWalkCm.Trace field ctx lo hi Q r C W (source c a) i rows receipts coins tail work) :
    ∃ tagged : List (Record N),
      receipts=tagged.map (frame lo hi) ∧ tagged.map Prod.fst=List.range' i rows.length ∧
      ∀ t∈tagged,CertifiedRecord t.2 := by
  induction trace with
  | done => exact ⟨[],rfl,rfl,by simp⟩
  | @next i row rest receipts coins middle tail o later fits reached next ih =>
    obtain ⟨tags,printed,numbered,cert⟩ := ih
    refine ⟨(i,CappedPrivateDescendantSlotCm.result Q r row o)::tags,?_,?_,?_⟩
    · simp only [List.map_cons,←printed]
      rfl
    · simp only [List.map_cons,numbered,List.length_cons,List.range'_succ]
    · intro t ht
      rcases List.mem_cons.mp ht with same | old
      · subst t
        exact accepted row (scanned c a geometry row.factors reached)
      · exact cert t old

end MainHybridNumberedFactorProofCm

#print axioms MainHybridNumberedFactorProofCm.recorded
