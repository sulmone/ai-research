/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowPaidRationalCensusCm
public import NarrowReportMissCm

@[expose] public section

/-! The analytical ordinary rational reader runs on the same finite word
as the native rational census. It reads nothing at padded and malformed
ranks and preserves the actual unread suffix at every report. -/
noncomputable section
namespace NarrowRationalReaderReachedCm

open BitTape BitXCode
open FairStoppedSuffix (Reader)
open FairStoppedSuffix.Reader (execute_bind)
open FairCursorLaw (mapped)
open BitYSource.Rank (Request)
open NarrowCarrierRankWalkCm (fuel fuel_fits)
open NarrowGroupedStripRationalSoundCm (job)
open NarrowGroupedStripRankReplayCm (answer)
open NarrowRationalReadStepCm (flags)
open NarrowPaidRationalCensusCm (ReadCensus ReadRank)
open FifthPrintedGateWiring (Report)
open FifthOwnRationalPopulation (rationalCutoff)

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6750000

variable {N : ℕ}

def report (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (R : Request N) (bulk : Bool) (i : ℕ) :=
  NarrowReportMissCm.reader rh grh N R.params.y (job R bulk i).quotient.cofactor

def atRank (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (R : Request N) (bulk : Bool) (field i : ℕ) :
    Reader (Option (T×T)) :=
  if Trial.got R i=true then
    if (job R bulk i).valid=true then
      mapped (report rh grh R bulk i) (fun r=>answer bulk field R i (flags (job R bulk i) r) r)
    else .done none
  else .done none

def census (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (R : Request N) (bulk : Bool) (field : ℕ) :
    ℕ → ℕ → Reader (List (Option (T×T)))
  | _,0 => .done []
  | i,n+1 => (atRank rh grh R bulk field i).bind fun ans=>
    mapped (census rh grh R bulk field (i+1) n) (ans::·)

theorem split {α : Type} (r : Reader α) {bits tail : List Bool} {a : α}
    (seen : r.read bits=some (a,tail)) : ∃ used,bits=used++tail := by
  induction r generalizing bits with
  | done v =>
    have eq := congrArg Prod.snd (Option.some.inj seen)
    exact ⟨[],eq⟩
  | draw l u il iu =>
    cases bits with
    | nil => contradiction
    | cons b bits =>
      cases b
      · obtain ⟨used,eq⟩ := il seen
        exact ⟨false::used,congrArg (false::·) eq⟩
      · obtain ⟨used,eq⟩ := iu seen
        exact ⟨true::used,congrArg (true::·) eq⟩

theorem rank_observed {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {R : Request N} {bulk : Bool}
    {field i : ℕ} {word tail : List Bool} {ans : Option (T×T)}
    (inside : i<fuel R.s) (seen : (atRank rh grh R bulk field i).read word=some (ans,tail)) :
    ∃ used,word=used++tail ∧ ReadRank rh grh R bulk field i ans used := by
  have index := fuel_fits R.s i inside
  unfold atRank at seen
  cases got : Trial.got R i with
  | false =>
    simp only [got,Bool.false_eq_true,ite_false,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
    obtain ⟨rfl,rfl⟩ := seen
    exact ⟨[],rfl,.padding index got⟩
  | true =>
    simp only [got,ite_true] at seen
    cases valid : (job R bulk i).valid with
    | false =>
      simp only [valid,Bool.false_eq_true,ite_false,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
      obtain ⟨rfl,rfl⟩ := seen
      exact ⟨[],rfl,.invalid index got valid⟩
    | true =>
      simp only [valid,ite_true,mapped,execute_bind] at seen
      cases reached : (report rh grh R bulk i).read word with
      | none => simp [reached] at seen
      | some reply =>
        obtain ⟨rat,suffix⟩ := reply
        simp only [reached,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
        obtain ⟨rfl,rfl⟩ := seen
        obtain ⟨used,eq⟩ := split (report rh grh R bulk i) reached
        refine ⟨used,eq,.report (left:=suffix) index got valid ?_⟩
        rw [←eq,←NarrowReportMissCm.read_eq]
        exact reached

theorem observed {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {R : Request N} {bulk : Bool}
    {field i n : ℕ} {word tail : List Bool} {answers : List (Option (T×T))}
    (inside : i+n ≤ fuel R.s) (seen : (census rh grh R bulk field i n).read word=some (answers,tail)) :
    ∃ used,word=used++tail ∧ answers.length=n ∧ ReadCensus rh grh R bulk field i answers used := by
  induction n generalizing i word tail answers with
  | zero =>
    simp only [census,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
    obtain ⟨rfl,rfl⟩ := seen
    exact ⟨[],rfl,rfl,.done i⟩
  | succ n ih =>
    simp only [census,execute_bind,mapped] at seen
    cases head : (atRank rh grh R bulk field i).read word with
    | none => simp [head] at seen
    | some y =>
      obtain ⟨ans,rest⟩ := y
      simp only [head,execute_bind] at seen
      cases later : (census rh grh R bulk field (i+1) n).read rest with
      | none => simp [later] at seen
      | some z =>
        obtain ⟨xs,suffix⟩ := z
        simp only [later,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
        obtain ⟨rfl,rfl⟩ := seen
        obtain ⟨first,e,read⟩ := rank_observed (by omega) head
        obtain ⟨last,f,len,scan⟩ := ih (by omega) later
        exact ⟨first++last,by rw [e,f,List.append_assoc],by simp [len],.next read scan⟩

theorem physical {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {R : Request N} {bulk : Bool}
    {entry ctx : T} {field L C cap : ℕ} {word tail : List Bool} {answers : List (Option (T×T))}
    (ready : Trial.Ok entry (.pair (num field) ctx) R L) (stock : R.params.y ≤ rationalCutoff N)
    (depth : (fuel R.s).size ≤ C) (slots : cap.size ≤ C)
    (read : (census rh grh R bulk field 0 (fuel R.s)).read word=some (answers,tail)) :
    ∃ used, word=used++tail ∧ answers.length=fuel R.s ∧
      NarrowGroupedStripRationalTranscriptCm.Scan entry ctx bulk R field L
        (NarrowRationalCallbackFareCm.fare entry bulk N L C) 0 cap answers used := by
  obtain ⟨used,eq,len,ran⟩ := observed (by simp) read
  exact ⟨used,eq,len,NarrowPaidRationalCensusCm.full ready stock depth slots len ran⟩

end NarrowRationalReaderReachedCm

#print axioms NarrowRationalReaderReachedCm.observed
#print axioms NarrowRationalReaderReachedCm.physical
