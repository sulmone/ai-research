/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPublicForwardClockCm
public import Batteries.Tactic.OpenPrivate
import all ReachedPublicBlockReaderCm
import all ReachedPublicBlockReadbackCm

@[expose] public section

/-! A false production public observation is either a complete rejected
native suffix or an actual live deadline on the same finite word. -/
noncomputable section
namespace CofinalProductionPublicNegativeClockCm

open BitTape FairStoppedSuffix FairStoppedSuffix.Reader
open ReachedPublicBlockReaderCm (instruction)
open ReachedPublicBlockReadbackCm (readerAt)
open CofinalPublicWinningTailCm (Checked Landing Full finish factorFlag)
open private next terminal_read from ReachedPublicBlockReaderCm
open private toss_instruction advance_instruction from ReachedPublicBlockReadbackCm

set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 6200000

/-- No advertised idle padding occurs in this live prefix. -/
inductive Ticks {I Γ Q : Type} (rule : Draw.Rule I Γ Q) (done : Q) :
    (Q × Store I Γ) → (Q × Store I Γ) → List Bool → ℕ → Prop
  | nil (state : Q × Store I Γ) : Ticks rule done state state [] 0
  | step {m s out : Q × Store I Γ} {first more : List Bool} {budget : ℕ}
      (coin : Bool) (live : m.1 ≠ done)
      (tick : Draw.step rule m.1 m.2 coin = (s.1,s.2,first))
      (remaining : Ticks rule done s out more budget) :
      Ticks rule done m out (first++more) (budget+1)

theorem deadline {I Γ Q : Type} [DecidableEq Q] (rule : Draw.Rule I Γ Q) (done : Q) (budget : ℕ)
    {q : Q} {m : Store I Γ} {bits tail : List Bool}
    (read : (bounded (instruction rule done) budget (q,m)).read bits = some (none,tail)) :
    ∃ (cut : Q) (state : Store I Γ) (used : List Bool),
      bits=used++tail ∧ cut ≠ done ∧ Ticks rule done (q,m) (cut,state) used budget := by
  induction budget generalizing q m bits with
  | zero =>
    by_cases stopped : q=done
    · subst q
      rw [terminal_read] at read
      cases read
    · by_cases toss : (rule q (peek m)).1=true
      · rw [bounded, toss_instruction rule done q m stopped toss] at read
        have equal := (Prod.mk.inj (Option.some.inj read)).2
        exact ⟨q,m,[],equal,stopped,Ticks.nil _⟩
      · have pure : (rule q (peek m)).1=false := Bool.eq_false_iff.mpr toss
        rw [bounded, advance_instruction rule done q m stopped pure] at read
        have equal := (Prod.mk.inj (Option.some.inj read)).2
        exact ⟨q,m,[],equal,stopped,Ticks.nil _⟩
  | succ budget ih =>
    by_cases stopped : q=done
    · subst q
      rw [terminal_read] at read
      cases read
    · by_cases toss : (rule q (peek m)).1=true
      · have command := toss_instruction rule done q m stopped toss
        cases bits with
        | nil =>
          rw [bounded,command] at read
          cases read
        | cons bit rest =>
          have branch : (bounded (instruction rule done) (budget+1) (q,m)).read (bit::rest) =
              (bounded (instruction rule done) budget (next rule q m bit)).read rest := by
            rw [bounded,command]
            cases bit <;> rfl
          rw [branch] at read
          obtain ⟨cut,state,used,splitWord,live,trace⟩ := ih read
          have first : Draw.step rule q m bit =
              ((next rule q m bit).1,(next rule q m bit).2,[bit]) := by
            refine Prod.ext rfl (Prod.ext rfl ?_)
            simp only [Draw.step,toss,ite_true]
          exact ⟨cut,state,bit::used,congrArg (List.cons bit) splitWord,live,
            Ticks.step (m := (q,m)) (s := next rule q m bit) (first := [bit]) bit stopped first trace⟩
      · have pure : (rule q (peek m)).1=false := Bool.eq_false_iff.mpr toss
        rw [bounded,advance_instruction rule done q m stopped pure] at read
        obtain ⟨cut,state,used,splitWord,live,trace⟩ := ih read
        have first : Draw.step rule q m false =
            ((next rule q m false).1,(next rule q m false).2,[]) := by
          refine Prod.ext rfl (Prod.ext rfl ?_)
          simp only [Draw.step,ite_eq_right toss]
        exact ⟨cut,state,used,splitWord,live,Ticks.step (m := (q,m)) (s := next rule q m false) (first := []) false stopped first trace⟩

theorem ticks_read {I Γ Q : Type} [DecidableEq Q] {rule : Draw.Rule I Γ Q} {done : Q}
    {m out : Q × Store I Γ} {used : List Bool} {budget : ℕ}
    (run : Ticks rule done m out used budget) (liveEnd : out.1 ≠ done) (tail : List Bool) :
    (bounded (instruction rule done) budget m).read (used++tail) = some (none,tail) := by
  induction run with
  | nil m =>
    by_cases toss : (rule m.1 (peek m.2)).1 = true
    · simp [bounded, toss_instruction rule done m.1 m.2 liveEnd toss, Reader.read]
    · have pure : (rule m.1 (peek m.2)).1 = false := Bool.eq_false_iff.mpr toss
      simp [bounded, advance_instruction rule done m.1 m.2 liveEnd pure, Reader.read]
  | @step m s out first more budget coin live tick remaining ih =>
    have stepEq : next rule m.1 m.2 coin = s := by
      unfold next
      rw [tick]
    by_cases toss : (rule m.1 (peek m.2)).1 = true
    · have head : first=[coin] := by
        have eq := congrArg (fun data : Q × Store I Γ × List Bool => data.2.2) tick
        simpa only [Draw.step,toss,ite_true] using eq.symm
      rw [head, List.append_assoc, List.singleton_append, bounded,
        toss_instruction rule done m.1 m.2 live toss]
      cases coin <;> simpa only [Reader.read,stepEq] using ih liveEnd
    · have pure : (rule m.1 (peek m.2)).1 = false := Bool.eq_false_iff.mpr toss
      have head : first=[] := by
        have eq := congrArg (fun data : Q × Store I Γ × List Bool => data.2.2) tick
        simpa only [Draw.step,ite_eq_right toss] using eq.symm
      have none : next rule m.1 m.2 false = s := by
        rw [←stepEq]
        simp only [next,Draw.step,ite_eq_right toss]
      rw [head, List.nil_append, bounded, advance_instruction rule done m.1 m.2 live pure, none]
      exact ih liveEnd

inductive Stop (C : Checked) (land : Landing C) (budget : ℕ) (bits tail : List Bool) : Prop
  | rejected (state : Store (Full C) Cell) (used : List Bool) (work : ℕ)
      (cut : bits=used++tail) (fits : work ≤ budget)
      (ran : Draw.Runs C.raw.rule land.pc land.store C.raw.done state used work)
      (noFactor : state (.inl Compact.Stack.flag) ≠ [Cell.bit true])
  | censored (q : C.raw.PC) (state : Store (Full C) Cell) (used : List Bool)
      (cut : bits=used++tail) (live : q ≠ C.raw.done)
      (ran : Ticks C.raw.rule C.raw.done (land.pc,land.store) (q,state) used budget)

theorem read_false (C : Checked) (land : Landing C) (budget : ℕ) {bits tail : List Bool}
    (lost : (finish C land budget).read bits = some (false,tail)) :
    Stop C land budget bits tail := by
  have read := lost
  unfold finish at read
  rw [Reader.execute_bind] at read
  cases observed : (readerAt C.raw land.pc land.store budget factorFlag).read bits with
  | none =>
    rw [observed] at read
    cases read
  | some r =>
    obtain ⟨answer,rest⟩ := r
    rw [observed] at read
    cases answer with
    | none =>
      have eq : rest=tail := (Prod.mk.inj (Option.some.inj read)).2
      subst rest
      unfold readerAt at observed
      rw [Reader.execute_bind] at observed
      cases boundedRead : (bounded (instruction C.raw.rule C.raw.done) budget (land.pc,land.store)).read bits with
      | none => rw [boundedRead] at observed; cases observed
      | some p =>
        obtain ⟨state,rest⟩ := p
        rw [boundedRead] at observed
        cases state with
        | some _ => cases observed
        | none =>
          have eq : rest=tail := (Prod.mk.inj (Option.some.inj observed)).2
          subst rest
          obtain ⟨q,store,used,cut,live,run⟩ := deadline C.raw.rule C.raw.done budget boundedRead
          exact .censored q store used cut live run
    | some hasFactor =>
      obtain ⟨noFactor,eq⟩ := Prod.mk.inj (Option.some.inj read)
      change hasFactor=false at noFactor
      subst hasFactor
      subst rest
      obtain ⟨state,used,work,cut,fits,ran,seen⟩ :=
        ReachedPublicBlockReadbackCm.readback_at C.raw land.pc land.store budget factorFlag observed
      have rejected : state (.inl Compact.Stack.flag) ≠ [Cell.bit true] := by
        intro yes
        simp [factorFlag,yes] at seen
      exact .rejected state used work cut fits ran rejected

theorem stop_false (C : Checked) (land : Landing C) (budget : ℕ) {bits tail : List Bool}
    (stop : Stop C land budget bits tail) :
    (finish C land budget).read bits=some (false,tail) := by
  cases stop with
  | rejected state used work cut fits ran noFactor =>
    have read := CofinalPublicForwardClockCm.read_at C.raw land.pc land.store budget factorFlag ran fits tail
    have verdict : factorFlag (fun i=>state (.inl i))=false := by simp [factorFlag, noFactor]
    rw [cut, finish, Reader.execute_bind, read, verdict]
    rfl
  | censored q state used cut live ran =>
    have read := ticks_read ran live tail
    rw [cut, finish, Reader.execute_bind, readerAt, Reader.execute_bind, read]
    rfl

/-- A phase's successful continuation cannot coexist with the negative
observation if it uses the same suffix and meets the exact clock. -/
theorem excludes_success (C : Checked) (land : Landing C) (budget : ℕ) {bits tail : List Bool}
    (lost : (finish C land budget).read bits = some (false,tail))
    {state : Store (Full C) Cell} {used extra : List Bool} {work : ℕ}
    (cut : bits=used++extra)
    (ran : Draw.Runs C.raw.rule land.pc land.store C.raw.done state used work)
    (fits : work ≤ budget) (factor : state (.inl Compact.Stack.flag)=[Cell.bit true]) : False := by
  have won := CofinalPublicForwardClockCm.winner C land budget ran fits factor extra
  rw [cut,won] at lost
  cases lost

end CofinalProductionPublicNegativeClockCm

#print axioms CofinalProductionPublicNegativeClockCm.deadline
#print axioms CofinalProductionPublicNegativeClockCm.read_false
#print axioms CofinalProductionPublicNegativeClockCm.excludes_success
#print axioms CofinalProductionPublicNegativeClockCm.stop_false
