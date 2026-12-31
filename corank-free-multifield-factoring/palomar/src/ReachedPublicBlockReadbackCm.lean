/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ReachedPublicBlockReaderCm
public import Batteries.Tactic.OpenPrivate
import all ReachedPublicBlockReaderCm

@[expose] public section

/-! Read back a successful bounded public observation as a native draw
trace. Its terminal store includes the auxiliary tapes of the rule. -/
noncomputable section
namespace ReachedPublicBlockReadbackCm

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open ReachedPublicBlockReaderCm (instruction reader)
open private next terminal_read from ReachedPublicBlockReaderCm

set_option maxRecDepth 32500
set_option maxHeartbeats 5300000

section Rule

variable {I Γ Q : Type} [DecidableEq Q]

omit [DecidableEq Q] in
private theorem step_runs (P : Draw.Rule I Γ Q) (q : Q) (m : Store I Γ) (b : Bool) :
    Draw.Runs P q m (next P q m b).1 (next P q m b).2 (if (P q (peek m)).1 then [b] else []) 1 :=
  Draw.Runs.one b rfl rfl (fun _=>rfl)

private theorem toss_instruction (P : Draw.Rule I Γ Q) (done q : Q) (m : Store I Γ)
    (live : q ≠ done) (draws : (P q (peek m)).1 = true) :
    instruction P done (q,m) = .toss (next P q m false) (next P q m true) := by
  simp only [instruction,ite_eq_right live,ite_eq_left draws]

private theorem advance_instruction (P : Draw.Rule I Γ Q) (done q : Q) (m : Store I Γ)
    (live : q ≠ done) (pure : (P q (peek m)).1 = false) :
    instruction P done (q,m) = .advance (next P q m false) := by
  simp only [instruction,ite_eq_right live,ite_eq_right (Bool.eq_false_iff.mp pure)]

private theorem stopped_readback (P : Draw.Rule I Γ Q) (done : Q) (m out : Store I Γ)
    (budget : ℕ) {bits tail : List Bool}
    (read : (bounded (instruction P done) budget (done,m)).read bits = some (some out,tail)) :
    ∃ used work, bits=used++tail ∧ work≤budget ∧ Draw.Runs P done m done out used work := by
  rw [terminal_read] at read
  obtain ⟨same,rest⟩ := Prod.mk.inj (Option.some.inj read)
  have store := Option.some.inj same
  subst out
  exact ⟨[],0,rest,Nat.zero_le _,Draw.Runs.refl _ _⟩

/-- Every present internal return uses one unit per native transition,
with one bit consumed exactly at each toss and no bit at a pure step. -/
theorem bounded_runs (P : Draw.Rule I Γ Q) (done : Q) (budget : ℕ)
    {q : Q} {m out : Store I Γ} {bits tail : List Bool}
    (read : (bounded (instruction P done) budget (q,m)).read bits = some (some out,tail)) :
    ∃ used work, bits=used++tail ∧ work≤budget ∧ Draw.Runs P q m done out used work := by
  induction budget generalizing q m bits with
  | zero =>
    by_cases finished : q = done
    · subst q
      exact stopped_readback P done m out 0 read
    · by_cases draws : (P q (peek m)).1 = true
      · rw [bounded,toss_instruction P done q m finished draws] at read
        cases read
      · have pure : (P q (peek m)).1 = false := Bool.eq_false_iff.mpr draws
        rw [bounded,advance_instruction P done q m finished pure] at read
        cases read
  | succ budget ih =>
    by_cases finished : q = done
    · subst q
      exact stopped_readback P done m out (budget+1) read
    · by_cases draws : (P q (peek m)).1 = true
      · have command := toss_instruction P done q m finished draws
        cases bits with
        | nil =>
          rw [bounded,command] at read
          cases read
        | cons b rest =>
          have branch : (bounded (instruction P done) (budget+1) (q,m)).read (b::rest) =
              (bounded (instruction P done) budget (next P q m b)).read rest := by
            rw [bounded,command]
            cases b <;> rfl
          rw [branch] at read
          obtain ⟨used,work,restCut,fits,run⟩ := ih (q:=(next P q m b).1) (m:=(next P q m b).2) read
          have first := step_runs P q m b
          rw [ite_eq_left draws] at first
          exact ⟨b::used,1+work,congrArg (List.cons b) restCut,by omega,first.trans run⟩
      · have pure : (P q (peek m)).1 = false := Bool.eq_false_iff.mpr draws
        rw [bounded,advance_instruction P done q m finished pure] at read
        obtain ⟨used,work,cut,fits,run⟩ := ih (q:=(next P q m false).1) (m:=(next P q m false).2) read
        have first := step_runs P q m false
        rw [ite_eq_right draws] at first
        exact ⟨used,1+work,cut,by omega,by simpa only [List.nil_append] using first.trans run⟩

end Rule

/-- Start the same public observer from a reached control and full store. -/
def readerAt {Tape Public : Type} (P : Draw.Block Tape) (q : P.PC)
    (m : Store (Tape ⊕ P.Aux) Cell) (budget : ℕ) (observe : Store Tape Cell→Public) : Reader (Option Public) :=
  (bounded (instruction P.rule P.done) budget (q,m)).bind
    (fun out=>.done (out.map (fun s=>observe (fun i=>s (.inl i)))))

/-- Invert the public projection without assuming a particular state on
auxiliary tapes at the end of the recovered execution. -/
theorem readback_at {Tape Public : Type} (P : Draw.Block Tape) (q : P.PC)
    (m : Store (Tape ⊕ P.Aux) Cell) (budget : ℕ) (observe : Store Tape Cell→Public)
    {bits tail : List Bool} {observed : Public}
    (read : (readerAt P q m budget observe).read bits = some (some observed,tail)) :
    ∃ (out : Store (Tape ⊕ P.Aux) Cell) (used : List Bool) (work : ℕ),
      bits=used++tail ∧ work≤budget ∧ Draw.Runs P.rule q m P.done out used work ∧
      observe (fun i=>out (.inl i))=observed := by
  rw [readerAt,Reader.execute_bind] at read
  generalize raw : (bounded (instruction P.rule P.done) budget (q,m)).read bits = result at read
  rcases result with (_|⟨(_|out),rest⟩)
  · cases read
  · cases read
  · change some (some (observe (fun i=>out (.inl i))),rest)=some (some observed,tail) at read
    obtain ⟨seen,suffix⟩ := Prod.mk.inj (Option.some.inj read)
    subst rest
    obtain ⟨used,work,cut,fits,ran⟩ := bounded_runs P.rule P.done budget raw
    exact ⟨out,used,work,cut,fits,ran,Option.some.inj seen⟩

/-- Read back the checked entry reader, retaining its full final store. -/
theorem readback {Tape Public : Type} (P : Draw.Block Tape) (input : Store Tape Cell)
    (budget : ℕ) (observe : Store Tape Cell→Public) {bits tail : List Bool} {observed : Public}
    (read : (reader P input budget observe).read bits = some (some observed,tail)) :
    ∃ (out : Store (Tape ⊕ P.Aux) Cell) (used : List Bool) (work : ℕ),
      bits=used++tail ∧ work≤budget ∧
      Draw.Runs P.rule P.start (Block.fill P.Aux input) P.done out used work ∧
      observe (fun i=>out (.inl i))=observed :=
  readback_at P P.start (Block.fill P.Aux input) budget observe read

end ReachedPublicBlockReadbackCm

#print axioms ReachedPublicBlockReadbackCm.bounded_runs
#print axioms ReachedPublicBlockReadbackCm.readback_at
#print axioms ReachedPublicBlockReadbackCm.readback
