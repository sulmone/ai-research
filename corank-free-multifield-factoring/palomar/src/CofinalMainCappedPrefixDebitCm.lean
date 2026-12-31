/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainCascadeDebitCm
public import MainOutcomeBitsCm
public import MainFactorPickCm
public import Batteries.Tactic.OpenPrivate
import all MainJoinedSignedDriverCm

@[expose] public section

/-! The Main charge only needs the actual capped rows that meet the
reached field test. Count the other rows against the rank surplus. -/
noncomputable section
namespace CofinalMainCappedPrefixDebitCm

open BitTape BitXCode
open FairStoppedSuffix FairStoppedSuffix.Reader
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantWalkCm (receipt)
open MainHybridFairReaderCm (root)
open MainStreamedDebitCm (parse SoundSource)
open MainJoinedSignedDriverCm (readRows failedReceipt failures)
open MainInternalChildLoop (Outcome)
open CappedPrivateDescendantDemandCm (Record frame)
open PrivateWordProduct (Records)
open MainOutcomeBitsCm (flags)
open MainFactorPickCm (pick)
open private row_debit from MainJoinedSignedDriverCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 35500
set_option maxHeartbeats 7800000

def charged {N : ℕ} (eligible : Row N→Prop) : List (Row N)→List T→ℝ
  | a::as,r::rs=>(if eligible a then failedReceipt r else 0)+charged eligible as rs
  | _,_=>0

def excluded {N : ℕ} (eligible : Row N→Prop) (rows : List (Row N)) : ℕ :=
  (rows.filter (fun row=>¬eligible row)).length

theorem expected {N k : ℕ} (c : Plan N) (a : Setting k N) (lo hi : ℕ)
    (eligible : Row N→Prop) {ε : ℝ} (ε0 : 0≤ε) :
    ∀ (rows : List (Row N)),(∀ row∈rows,row.original.endpoint.a≤N) →
      (∀ row∈rows,SoundSource a.s.Q a.s.r (MainHybridReaderCm.source c a) row.factors) →
      (∀ row∈rows,eligible row → ∀ pe∈row.factors,
        (root c a pe.1).mean MainStreamedDebitCm.failed≤ε) →
      ∀ i,(readRows c a lo hi i rows).mean (charged eligible rows)≤(rows.length:ℝ)*((N.size:ℝ)*ε) := by
  intro rows
  induction rows with
  | nil => intro _ _ _ i; simp [readRows,charged,Reader.mean]
  | cons row rows ih =>
    intro fits sound good i
    let head := parse (root c a) row.factors
    let tail := readRows c a lo hi (i+1) rows
    let bill (o : Outcome N Records) :=
      if eligible row then failedReceipt (receipt lo hi i a.s.Q a.s.r row o) else 0
    have localBill : head.mean bill≤(N.size:ℝ)*ε := by
      by_cases yes : eligible row
      · simpa only [head,bill,ite_eq_left yes] using
          row_debit c a lo hi i row (fits row List.mem_cons_self) (sound row List.mem_cons_self)
            ε0 (good row List.mem_cons_self yes)
      · simpa only [bill,ite_eq_right yes,Reader.mean_const] using
          (mul_nonneg (Nat.cast_nonneg N.size) ε0)
    have remaining := ih (fun row h=>fits row (List.mem_cons_of_mem _ h))
      (fun row h=>sound row (List.mem_cons_of_mem _ h)) (fun row h=>good row (List.mem_cons_of_mem _ h)) (i+1)
    have tailMean (o : Outcome N Records) :
        (tail.bind fun rs=>.done (receipt lo hi i a.s.Q a.s.r row o::rs)).mean
          (charged eligible (row::rows))=bill o+tail.mean (charged eligible rows) := by
      rw [Reader.mean_bind]
      change tail.mean (fun rs=>bill o+charged eligible rows rs)=_
      rw [Reader.mean_add,Reader.mean_const]
    rw [readRows,Reader.mean_bind]
    change head.mean (fun o=>(tail.bind fun rs=>.done (receipt lo hi i a.s.Q a.s.r row o::rs)).mean
        (charged eligible (row::rows))) ≤ _
    simp_rw [tailMean,Reader.mean_add,Reader.mean_const]
    exact (add_le_add localBill remaining).trans_eq (by simp only [List.length_cons,Nat.cast_succ]; ring)

private theorem receipt_bit {N : ℕ} (lo hi : ℕ) (r : Record N) :
    failedReceipt (frame lo hi r)=(if r.2.failedFlag then (1:ℝ) else 0) := by
  obtain ⟨i,o⟩ := r
  cases o with
  | failed =>
    change (if T.tag 0=T.tag 0 then (1:ℝ) else 0)=1
    exact ite_eq_left rfl
  | factor d proper =>
    change (if T.tag 2=T.tag 0 then (1:ℝ) else 0)=0
    exact ite_eq_right (by intro h; cases h)
  | row rows =>
    change (if T.tag 1=T.tag 0 then (1:ℝ) else 0)=0
    exact ite_eq_right (by intro h; cases h)

theorem failure_count {N : ℕ} (lo hi : ℕ) (records : List (Record N))
    (noFactor : MainFactorPickCm.first records=none) :
    failures (records.map (frame lo hi)) + ((flags records).count true:ℝ) = records.length := by
  induction records with
  | nil => simp [failures,flags]
  | cons head tail ih =>
    obtain ⟨i,o⟩ := head
    cases o with
    | failed =>
      have tailNo : MainFactorPickCm.first tail=none := by
        simpa [MainFactorPickCm.first,pick] using noFactor
      have accumulated := ih tailNo
      change failedReceipt (frame lo hi (i,.failed))+failures (tail.map (frame lo hi))+
        ((false::flags tail).count true:ℝ) = _
      rw [receipt_bit]
      simp [Outcome.failedFlag]
      linarith only [accumulated]
    | factor d proper =>
      simp [MainFactorPickCm.first,pick] at noFactor
    | row rows =>
      have tailNo : MainFactorPickCm.first tail=none := by
        simpa [MainFactorPickCm.first,pick] using noFactor
      have accumulated := ih tailNo
      change failedReceipt (frame lo hi (i,.row rows))+failures (tail.map (frame lo hi))+
        ((true::flags tail).count true:ℝ) = _
      rw [receipt_bit]
      simp [Outcome.failedFlag]
      linarith only [accumulated]

theorem accounting {N : ℕ} (eligible : Row N→Prop) :
    ∀ (rows : List (Row N)) (receipts : List T),receipts.length=rows.length →
      failures receipts≤charged eligible rows receipts+(excluded eligible rows:ℝ) := by
  intro rows
  induction rows with
  | nil =>
    intro receipts h
    have empty := List.length_eq_zero_iff.mp h
    subst receipts
    simp [failures,charged,excluded]
  | cons row rows ih =>
    intro receipts h
    cases receipts with
    | nil => simp at h
    | cons r rs =>
      have tail := ih rs (Nat.succ.inj h)
      have one : failedReceipt r≤1 := by unfold failedReceipt; split <;> norm_num
      by_cases yes : eligible row
      · have same : excluded eligible (row::rows)=excluded eligible rows := by simp [excluded,yes]
        rw [same]
        change failedReceipt r + failures rs ≤ (if eligible row then failedReceipt r else 0)+
          charged eligible rows rs + (excluded eligible rows:ℝ)
        rw [ite_eq_left yes,add_assoc]
        exact add_le_add (le_refl _) tail
      · have next : excluded eligible (row::rows)=excluded eligible rows+1 := by simp [excluded,yes]
        rw [next,Nat.cast_succ]
        change failedReceipt r+failures rs≤(if eligible row then failedReceipt r else 0)+
          charged eligible rows rs + ((excluded eligible rows:ℝ)+1)
        rw [ite_eq_right yes,zero_add]
        linarith only [tail,one]

theorem capped_surplus {N : ℕ} (eligible : Row N→Prop) (lo hi columns : ℕ)
    (rows : List (Row N)) (records : List (Record N)) (length : records.length=rows.length)
    (cap : rows.length=64*columns) (excludedFits : excluded eligible rows≤16*columns)
    (noUnexpected : charged eligible rows (records.map (frame lo hi))=0) (noFactor : MainFactorPickCm.first records=none) :
    48*columns≤(flags records).count true := by
  have paid := accounting eligible rows (records.map (frame lo hi)) (by simpa only [List.length_map] using length)
  rw [noUnexpected,zero_add] at paid
  have exact := failure_count lo hi records noFactor
  have count := length.trans cap
  have cast : (records.length:ℝ)=64*(columns:ℝ) := by exact_mod_cast count
  have fee : (excluded eligible rows:ℝ)≤16*(columns:ℝ) := by exact_mod_cast excludedFits
  exact_mod_cast (show (48:ℝ)*columns≤((flags records).count true:ℝ) by linarith only [paid,exact,cast,fee])

end CofinalMainCappedPrefixDebitCm

#print axioms CofinalMainCappedPrefixDebitCm.expected
#print axioms CofinalMainCappedPrefixDebitCm.failure_count
#print axioms CofinalMainCappedPrefixDebitCm.capped_surplus
