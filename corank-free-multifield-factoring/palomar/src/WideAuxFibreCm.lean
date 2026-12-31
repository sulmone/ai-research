module

public import WideAuxSourceCm
public import LateAuxiliaryReturnedWord
public import LateAuxiliaryExecutedOriginal
import all LateAuxiliaryReturnedWord
import all LateAuxiliaryExecutedOriginal

@[expose] public section

/-! Identify the actual wide-source reader on the reached resident
fibre with Brown's existing finite source tape. -/
noncomputable section
namespace WideAuxFibreCm

open Filter Real Finset
open BitTape.Public (Field)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthIncoming (fieldPrimes offsets)
open FairStoppedSuffix FairStoppedSuffix.Reader FiniteExpectation
open LateAuxiliaryFloorTree (sourceLaw)
open LateAuxiliaryExecutedTree (SourceTape)
open LateAuxiliarySchedule (fieldHeight)
open MainInternalDepthFirst (budgetScale)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3900000

variable {N k p : ℕ}

structure Fibre (f : Field N) (k : ℕ) : Prop where
  valid : f.Valid k
  positive : 0<N
  Q : f.Q ∈ fieldPrimes (fieldHeight k N)
  r : f.r ∈ offsets (fieldHeight k N)
  height : 16≤fieldHeight k N

def reader (f : Field N) (k p : ℕ) :=
  ReachedAuxiliarySource.source f.rh f.grh k N f.Q f.r p f.F f.bad

theorem reader_eq (f : Field N) (ready : Fibre f k) :
    f.top p = (reader f k p).read :=
  WideAuxSourceCm.reader_eq f ready.valid p ready.positive ready.Q ready.r

private theorem supported {X : Type} (r : Reader X) {bits tail : List Bool} {out : X}
    (hit : r.read bits = some (out,tail)) :
    0 < r.mean (fun x => if x=out then 1 else 0) := by
  have nonneg (s : Reader X) : 0 ≤ s.mean (fun x => if x=out then 1 else 0) := by
    calc
      0 = s.mean (fun _ => 0) := (s.mean_const 0).symm
      _ ≤ _ := PrintedDovetailRound.mean_mono _ (fun x => by split <;> norm_num)
  induction r generalizing bits with
  | done x =>
    have same := (Prod.mk.inj (Option.some.inj hit)).1
    subst x
    simp [Reader.mean]
  | draw l r a b =>
    cases bits with
    | nil => cases hit
    | cons bit rest =>
      cases bit
      · have live := a hit
        simp only [Reader.mean]
        linarith only [live, nonneg r]
      · have live := b hit
        simp only [Reader.mean]
        linarith only [live, nonneg l]

theorem realized (f : Field N) (ready : Fibre f k) {bits tail : List Bool} {out : Outcome N Word}
    (hit : f.top p bits=some (out,tail)) :
    ∃ t : SourceTape k N f.Q f.r p, LateAuxiliaryExecutedTree.source k N f.Q f.r p f.F f.bad t = out := by
  rw [reader_eq f ready] at hit
  have positive := supported (reader f k p) hit
  rw [reader, ReachedAuxiliarySource.source_mean] at positive
  obtain ⟨reindex, same⟩ := sourceLaw f.F f.bad ready.Q ready.r ready.height p
  by_contra! absent
  have zero : (fun t : SourceTape k N f.Q f.r p =>
      if LateAuxiliaryFloorTree.source k N f.Q f.r p f.F f.bad t = out then (1:ℝ) else 0) =
        fun _ => 0 := by
    funext t
    rw [same, ite_eq_right (absent (reindex t))]
  rw [zero] at positive
  simp [ReachedProductMeanDraft.avg] at positive

theorem shape (f : Field N) (ready : Fibre f k) {bits tail : List Bool} {word : Word}
    (hit : f.top p bits=some (.row word,tail)) :
    ∃ head rest report, word=head::rest ∧ head.rational=(p,1)::report ∧
      (∀ e ∈ report,e.1≤LateAuxiliarySchedule.baseCut k N) ∧
      (∀ a ∈ rest, ∀ e ∈ a.rational,e.1≤LateAuxiliarySchedule.baseCut k N) := by
  obtain ⟨t, actual⟩ := realized f ready hit
  obtain ⟨a, tail, rat, w, head, accepted, _, _, _, _, _, sides⟩ :=
    LateAuxiliaryReturnedWord.sourceShape f.F f.bad t word actual
  exact ⟨a,tail,rat,w,head,fun e mem => (accepted.2.1 e mem).2.1,
    fun z seen e mem => (((sides z seen).2).2.1 e mem).2.1⟩

theorem executed_mean (f : Field N) (ready : Fibre f k) (p : ℕ) (pay : Outcome N Word → ℝ) :
    (reader f k p).mean pay =
      ReachedProductMeanDraft.avg
        (fun t : SourceTape k N f.Q f.r p => pay (LateAuxiliaryExecutedTree.source k N f.Q f.r p f.F f.bad t)) := by
  rw [reader, ReachedAuxiliarySource.source_mean]
  obtain ⟨reindex, same⟩ := sourceLaw f.F f.bad ready.Q ready.r ready.height p
  simp_rw [same]
  let targetEnum : Fintype (SourceTape k N f.Q f.r p) := inferInstance
  exact @ReachedProductMeanDraft.avg_equiv _ _
    (ReachedAuxiliarySource.finiteSource k N f.Q f.r p) targetEnum reindex
    (fun t => pay (LateAuxiliaryExecutedTree.source k N f.Q f.r p f.F f.bad t))

/-- The bound used at this particular accepted fibre is the literal
failure card of its Brown source tape, without a new independent pool. -/
theorem debit (f : Field N) (ready : Fibre f k) (p : ℕ)
    (paid : budgetScale N *
      ((univ : Finset (SourceTape k N f.Q f.r p)).filter
        (fun t => (LateAuxiliaryExecutedTree.source k N f.Q f.r p f.F f.bad t).failedFlag=true)).card ≤
      Fintype.card (SourceTape k N f.Q f.r p)) :
    (reader f k p).mean (fun o => if o.failedFlag then 1 else 0) ≤ 1/(budgetScale N:ℝ) := by
  rw [executed_mean f ready, ReachedProductMeanDraft.avg]
  have count : (∑ t : SourceTape k N f.Q f.r p,
      if (LateAuxiliaryExecutedTree.source k N f.Q f.r p f.F f.bad t).failedFlag then (1:ℝ) else 0) =
      (((univ : Finset (SourceTape k N f.Q f.r p)).filter
        (fun t => (LateAuxiliaryExecutedTree.source k N f.Q f.r p f.F f.bad t).failedFlag=true)).card:ℝ) := by
    rw [←Finset.sum_filter]
    simp
  rw [count]
  have budget : (0:ℝ)<budgetScale N := Nat.cast_pos.mpr (by unfold budgetScale; positivity)
  by_cases absent : Fintype.card (SourceTape k N f.Q f.r p)=0
  · rw [absent]
    simp [le_of_lt budget]
  · have positive : 0<(Fintype.card (SourceTape k N f.Q f.r p):ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero absent)
    apply (div_le_div_iff₀ positive budget).mpr
    simpa only [Nat.cast_mul, one_mul, mul_comm] using (show
      ((budgetScale N *
        ((univ : Finset (SourceTape k N f.Q f.r p)).filter
          (fun t => (LateAuxiliaryExecutedTree.source k N f.Q f.r p f.F f.bad t).failedFlag=true)).card : ℕ):ℝ) ≤
        (Fintype.card (SourceTape k N f.Q f.r p):ℝ) by exact_mod_cast paid)

end WideAuxFibreCm

#print axioms WideAuxFibreCm.realized
#print axioms WideAuxFibreCm.shape

#print axioms WideAuxFibreCm.debit
