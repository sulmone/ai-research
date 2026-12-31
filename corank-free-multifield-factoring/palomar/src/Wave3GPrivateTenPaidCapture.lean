/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GPrivateTenPaidDebit

@[expose] public section

noncomputable section
namespace Wave3GPrivateTenPaidCapture

open Filter Finset
open scoped Classical Topology
open Wave3GPrivateTenPaidReport (Coins advance)
open Wave3GPrivateTenPaidScan
open Wave3GPrivateTenPaidDebit (Within withinResult printed_prefix printed_accounted)
open Wave3GPrivateTenCenteredPrefix (quotaForms)
open Wave3GPrivateTenCenteredVisit (before)
open MainPrivateScreenReports (State initial)
open MainPrivateCounterReserve (debit)
open MainPrivateQuotaRun (count count_succ)
open MainPrivateStoppedDriver (DescentReply)
open KalaiClassLaw

set_option maxHeartbeats 4000000
set_option maxRecDepth 17000

abbrev Callback (N : ℕ) (Row : Type*) :=
  List (Reduced N) → (z : Reduced N) → (s : State z.a) → launchable N s → DescentReply N Row

inductive Outcome (N : ℕ) (Row : Type*)
  | rows (used : Counts) (rows : List Row)
  | factor (d : {d : ℕ // KalaiCompositeHalving.proper N d})
  | rawExhaustion
  | visitExhaustion (j : Fin 10)

def productive {N : ℕ} {Row : Type*} (need : ℕ) : Outcome N Row→Prop
  | .rows _ output => need≤output.length
  | .factor _ => True
  | .rawExhaustion => False
  | .visitExhaustion _ => False

def run {N : ℕ} {B : ℚ} {Row : Type*} (caps : Counts) (need : ℕ) (descend : Callback N Row) :
    (n : ℕ) → (Fin n→Reduced N) → (Fin n→Tape N B order) →
      List (Reduced N) → Counts → List Row → Outcome N Row
  | 0, _, _, _, used, output =>
    if need≤output.length then .rows used output else .rawExhaustion
  | n+1, data, tapes, history, used, output =>
    if need≤output.length then .rows used output else
      let z := data 0
      let rest : Fin n→Reduced N := fun i=>data i.succ
      let suffix : Fin n→Tape N B order := fun i=>tapes i.succ
      let next := z::history
      match scan caps order used (initial z.a z.positive) (tapes 0) with
      | .exhausted j => .visitExhaustion j
      | .discarded w => run caps need descend n rest suffix next w output
      | .launch w result proper =>
        match descend history z result proper with
        | .discarded => run caps need descend n rest suffix next w output
        | .completed row => run caps need descend n rest suffix next w (row::output)
        | .factor d => .factor d

def ArrayReserve {N n : ℕ} (caps used : Counts) (data : Fin n→Reduced N) : Prop :=
  ∀ j,used j+count (fun z => z∈quotaForms N (before j)) data≤caps j

def GoodSlot {N : ℕ} {B : ℚ} {Row : Type*} (descend : Callback N Row)
    (history : List (Reduced N)) (z : Reduced N) (g : Tape N B order) : Prop :=
  let s := initial z.a z.positive
  safeAlong order s g ∧
    ∀ proof,MainPrivateQuotaRun.usable (descend history z (along order s g) proof)

def GoodTape {N : ℕ} {B : ℚ} {Row : Type*} (descend : Callback N Row) (good : Reduced N→Prop) :
    {n : ℕ} → (Fin n→Reduced N) → (Fin n→Tape N B order) → List (Reduced N) → Prop
  | 0, _, _, _ => True
  | _+1, data, tapes, history =>
    (good (data 0) → GoodSlot descend history (data 0) (tapes 0)) ∧
      GoodTape descend good (fun i=>data i.succ) (fun i=>tapes i.succ) (data 0::history)

private theorem reached_state {N a : ℕ} {B : ℚ} (caps : Counts) (l : List (Fin 10))
    (used : Counts) (s : State a) (g : Tape N B l)
    {final : Counts} {state : State a} {cert : launchable N state}
    (h : scan caps l used s g = .launch final state cert) : state=along l s g := by
  induction l generalizing used s with
  | nil =>
    unfold scan at h
    split at h
    · cases h; rfl
    · contradiction
  | cons j rest ih =>
    unfold scan at h
    split at h
    · dsimp only [] at h
      split at h
      · exact ih _ _ _ h
      · contradiction
    · contradiction

private theorem credit {N n : ℕ} {caps used : Counts} {data : Fin (n+1)→Reduced N}
    (r : ArrayReserve caps used data) :
    ∀ j,used j+debit (data 0∈quotaForms N (before j))≤caps j := by
  intro j
  have h := r j
  rw [count_succ] at h
  omega

private theorem reserve_tail {N n : ℕ} {caps used final : Counts} {data : Fin (n+1)→Reduced N}
    (r : ArrayReserve caps used data) (w : Within N (data 0).a order used final) :
    ArrayReserve caps final (fun i=>data i.succ) := by
  intro j
  have b := r j
  rw [count_succ] at b
  have h := w j
  rw [printed_prefix] at h
  omega

private theorem counts_room {N : ℕ} {z : Reduced N} {caps used : Counts}
    (credit : ∀ j,used j+debit (z∈quotaForms N (before j))≤caps j)
    (quota : ∀ J,z∈quotaForms N J) : ∀ j,used j<caps j := by
  intro j
  have h := credit j
  simp only [debit,ite_eq_left (quota (before j))] at h
  exact Nat.lt_of_succ_le h

theorem capture {N : ℕ} {B : ℚ} {Row : Type*} (caps : Counts) (need : ℕ)
    (descend : Callback N Row) (good : Reduced N→Prop)
    (sources : ∀ z,good z→ (∀ J,z∈quotaForms N J) ∧
      (∀ p : ℕ,p.Prime → p∣z.a → ∃ j : Fin 10,
        p∈Wave3GPrivateTenCentered.primes N j ∧ p≤Wave3GPrivateTenCutoffs.target N j))
    (cut : ∀ i : Wave3GPrivateTenBoxes.Bin N,i.2.val≤Wave3GPrivateTenCutoffs.bits N i.1) :
    ∀ {n : ℕ} (data : Fin n→Reduced N) (tapes : Fin n→Tape N B order)
      (history : List (Reduced N)) (used : Counts) (output : List Row),
    GoodTape descend good data tapes history → ArrayReserve caps used data →
    need≤output.length+count good data →
      productive need (run caps need descend n data tapes history used output) := by
  intro n
  induction n with
  | zero =>
    intro data tapes history used output _ _ enough
    have ready : need≤output.length := by simpa [count] using enough
    simp [run,productive,ready]
  | succ n ih =>
    intro data tapes history used output certificates reserve enough
    by_cases ready : need≤output.length
    · simp [run,productive,ready]
    have c := credit reserve
    let z := data 0
    let start := initial z.a z.positive
    have acc := printed_accounted z caps used start (tapes 0) c
    have q := count_succ good data
    have entry : (good z→GoodSlot descend history z (tapes 0)) ∧
        GoodTape descend good (fun i=>data i.succ) (fun i=>tapes i.succ) (z::history) := certificates
    have launch (h : good z) :
        ∃ f st vc,scan caps order used start (tapes 0)=.launch f st vc := by
      obtain ⟨quota,support⟩ := sources z h
      exact scan_launch cut quota support caps used start (tapes 0) (counts_room c quota) (entry.1 h).1
    have impossible {f : Counts} (h : scan caps order used start (tapes 0)=.discarded f) : ¬good z := by
      intro yes
      obtain ⟨_,_,_,e⟩ := launch yes
      rw [h] at e
      contradiction
    have noLoss (h : ¬good z) : need≤output.length+count good (fun i=>data i.succ) := by
      rw [q] at enough
      change need≤output.length+(debit (good z)+count good (fun i=>data i.succ)) at enough
      simpa only [debit,ite_eq_right h,Nat.zero_add] using enough
    have gain (row : Row) : need≤(row::output).length+count good (fun i=>data i.succ) := by
      rw [q] at enough
      change need≤output.length+(debit (good z)+count good (fun i=>data i.succ)) at enough
      have d : debit (good z)≤1 := by unfold debit; split <;> decide
      simp only [List.length_cons]
      omega
    unfold run
    rw [ite_eq_right ready]
    change productive need (match scan caps order used start (tapes 0) with
      | .exhausted j => .visitExhaustion j
      | .discarded f =>
        run caps need descend n (fun i=>data i.succ) (fun i=>tapes i.succ) (z::history) f output
      | .launch f st vc =>
        match descend history z st vc with
        | .discarded =>
          run caps need descend n (fun i=>data i.succ) (fun i=>tapes i.succ) (z::history) f output
        | .completed row =>
          run caps need descend n (fun i=>data i.succ) (fun i=>tapes i.succ) (z::history) f (row::output)
        | .factor d => .factor d)
    cases event : scan caps order used start (tapes 0) with
    | exhausted j =>
      rw [event] at acc
      exact acc.elim
    | discarded f =>
      rw [event] at acc
      exact ih _ _ _ f output entry.2 (reserve_tail reserve acc) (noLoss (impossible event))
    | launch f st vc =>
      rw [event] at acc
      have seen := reached_state caps order used start (tapes 0) event
      subst st
      cases endp : descend history z (along order start (tapes 0)) vc with
      | factor d => simp only [endp,productive]
      | discarded =>
        have bad : ¬good z := by
          intro g
          have h := (entry.1 g).2 vc
          rw [endp] at h
          exact h
        simpa only [endp] using ih _ _ _ f output entry.2 (reserve_tail reserve acc) (noLoss bad)
      | completed row =>
        simpa only [endp] using ih _ _ _ f (row::output) entry.2 (reserve_tail reserve acc) (gain row)

/-- Exact capped capture for the centered physical private rows. The
remaining local premise is the reached descendant callback on good slots. -/
theorem represented_capture :
    ∀ᶠ N : ℕ in atTop,∀ {B : ℚ} {Row : Type} (mask : Wave3GPrivateTenMask.Mask N),
      ∀ {n : ℕ} (caps : Counts) (need : ℕ) (descend : Callback N Row)
      (data : Fin n→Reduced N) (tapes : Fin n→Tape N B order),
      GoodTape descend (·∈Wave3GPrivateTenMask.represented mask) data tapes [] →
      ArrayReserve caps (fun _=>0) data →
      need≤count (·∈Wave3GPrivateTenMask.represented mask) data →
      productive need (run caps need descend n data tapes [] (fun _=>0) []) := by
  filter_upwards [Wave3GPrivateTenBoxes.cutoffs,Wave3GPrivateTenCovered.covered_norm]
    with N ⟨_,hi,_⟩ covers
  intro B Row mask n caps need descend data tapes ht cr enough
  exact capture caps need descend (·∈Wave3GPrivateTenMask.represented mask)
    (covers mask) (fun i => (hi i).2) data tapes [] (fun _ => 0) [] ht cr (by simpa using enough)

end Wave3GPrivateTenPaidCapture

#print axioms Wave3GPrivateTenPaidCapture.represented_capture
