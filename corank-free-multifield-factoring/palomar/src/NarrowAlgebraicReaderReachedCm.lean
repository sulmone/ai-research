/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowRationalReaderReachedCm
public import NarrowGroupedStripBatchCm

@[expose] public section

/-! Run each algebraic report on the actual field occurrence at a
retained rational carrier. Its analytical reader agrees with the
original ordinary or combined native report on every finite suffix. -/
noncomputable section
namespace NarrowAlgebraicReaderReachedCm

open BitTape BitXCode
open FairStoppedSuffix (Reader)
open FairStoppedSuffix.Reader (execute_bind)
open FairCursorLaw (mapped)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (Report)
open NarrowCensusFieldsScreenCm (Carrier Field reply)
open NarrowGroupedStripAlgebraicTranscriptCm (job accepted Scan)
open NarrowGroupedStripBatchCm (Read)

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 6800000

def reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (r : BandScreenCm.Request) : Reader Report :=
  if r.fast then
    if h : 0<r.cofactor ∧ r.cofactor ≤ r.N^3 then
      (ReachedFastGateDraft.combinedReader rh grh NativeLiteralPrimeTest.test
        (r.N^3) r.N.size r.base r.cutoff r.N.size r.cofactor h.1).bind
        fun t=>.done (BitPrivateReportInput.emit r.cutoff t)
    else .done (BitPrivateReportInput.empty r.cofactor r.cutoff)
  else NarrowReportMissCm.reader rh grh r.N r.cutoff r.cofactor

theorem read_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (r : BandScreenCm.Request) :
    (reader rh grh r).read=BitYSource.read rh grh r.fast r.N r.base r.cutoff r.cofactor := by
  cases fast : r.fast with
  | false => simpa only [reader,fast,Bool.false_eq_true,ite_false] using
      NarrowReportMissCm.read_eq rh grh r.N r.base r.cutoff r.cofactor
  | true =>
    by_cases live : 0<r.cofactor ∧ r.cofactor ≤ r.N^3
    · simpa only [reader,BitYSource.read,fast,ite_true,dif_pos live] using
        (BitPrivateReportInput.combined_eq rh grh BitCantorBudgetedTrial.execute
          (BitCantorBudgetedTrial.exact_trial rh grh) r.N r.base r.cutoff r.cofactor live).symm
    · simp only [reader,BitYSource.read,fast,ite_true,dif_neg live,BitPrivateReportInput.combined] <;> rfl

variable {N : ℕ} {entry : T} {R : Request N}

def field (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (f : Field entry R) :
    List (Carrier R)→Reader (List T)
  | [] => .done []
  | r::rs => (reader rh grh (job f r)).bind fun a=>
    mapped (field rh grh f rs) (reply f r (accepted f r a) a::·)

theorem field_reached {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {f : Field entry R}
    {rs : List (Carrier R)} {w : Stream} {word tail : List Bool} {ys : List T}
    (fair : Draw.Covers w 0 word) (seen : (field rh grh f rs).read word=some (ys,tail)) :
    ∃ used, word=used++tail ∧ Scan f rh grh rs ys w used := by
  induction rs generalizing w word tail ys with
  | nil =>
    simp only [field,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
    obtain ⟨rfl,rfl⟩ := seen
    exact ⟨[],rfl,.done _⟩
  | cons r rs ih =>
    simp only [field,mapped,execute_bind] at seen
    cases head : (reader rh grh (job f r)).read word with
    | none => simp [head] at seen
    | some a =>
      obtain ⟨rat,rest⟩ := a
      simp only [head,execute_bind] at seen
      cases later : (field rh grh f rs).read rest with
      | none => simp [later] at seen
      | some z =>
        obtain ⟨xs,suffix⟩ := z
        simp only [later,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
        obtain ⟨rfl,rfl⟩ := seen
        obtain ⟨first,eq⟩ := NarrowRationalReaderReachedCm.split (reader rh grh (job f r)) head
        rw [eq] at fair
        obtain ⟨firstCovered,tailCovered⟩ := Draw.covers_append.mp fair
        have after : Draw.Covers (Fair.drop first.length w) 0 rest :=
          (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero,Nat.zero_add] using tailCovered)
        obtain ⟨last,eq',ran⟩ := ih after later
        rw [read_eq,eq] at head
        exact ⟨first++last,by rw [eq,eq',List.append_assoc],.next head firstCovered ran⟩

def allFields (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (rs : List (Carrier R)) :
    List (Field entry R) → Reader (List (List T))
  | [] => .done []
  | f::fs => (field rh grh f rs).bind fun ys=>mapped (allFields rh grh rs fs) (ys::·)

theorem batch_reached {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {rs : List (Carrier R)}
    {fs : List (Field entry R)} {w : Stream} {word tail : List Bool} {ys : List (List T)}
    (fair : Draw.Covers w 0 word) (seen : (allFields rh grh rs fs).read word=some (ys,tail)) :
    ∃ used,word=used++tail ∧ Read entry R rs rh grh fs ys w used := by
  induction fs generalizing w word tail ys with
  | nil =>
    simp only [allFields,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
    obtain ⟨rfl,rfl⟩ := seen
    exact ⟨[],rfl,.done _⟩
  | cons f fs ih =>
    simp only [allFields,mapped,execute_bind] at seen
    cases head : (field rh grh f rs).read word with
    | none => simp [head] at seen
    | some a =>
      obtain ⟨row,rest⟩ := a
      simp only [head,execute_bind] at seen
      cases later : (allFields rh grh rs fs).read rest with
      | none => simp [later] at seen
      | some z =>
        obtain ⟨xs,suffix⟩ := z
        simp only [later,Reader.read,Option.some.injEq,Prod.mk.injEq] at seen
        obtain ⟨rfl,rfl⟩ := seen
        obtain ⟨first,eq,ran⟩ := field_reached fair head
        rw [eq] at fair
        have suffix := (Draw.covers_append.mp fair).2
        have after : Draw.Covers (Fair.drop first.length w) 0 rest :=
          (Fair.covers_drop _ _ _ _).mpr (by simpa only [Nat.add_zero,Nat.zero_add] using suffix)
        obtain ⟨last,eq',finish⟩ := ih after later
        exact ⟨first++last,by rw [eq,eq',List.append_assoc],.next ran finish⟩

end NarrowAlgebraicReaderReachedCm

#print axioms NarrowAlgebraicReaderReachedCm.read_eq
#print axioms NarrowAlgebraicReaderReachedCm.batch_reached
