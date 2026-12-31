/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainTotalSampleSettingCm
public import CofinalMainCappedPrefixDebitCm
public import CofinalOversampleMainTrimCm
public import MainHybridFairReaderCm

@[expose] public section

/-! Bridge between the Cascade reader and the trimmed Main surplus:
packet irrelevance for the fair reader, and the oversampled trimmed
surplus count. -/
noncomputable section
namespace Wave3GConcreteCascadeCleanBridgeCm

open BitTape BitXCode
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan routes)
open CappedPrivateDescendantSlotCm (Row)
open CappedPrivateDescendantDemandCm (Record frame)
open MainInternalChildLoop (Outcome)
open MainOutcomeBitsCm (flags)
open MainFactorPickCm (first pick)
open MainJoinedSignedDriverCm (failedReceipt failures)
open InitialMainSignedLedgerCm (ReachedRow)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

variable {N k : ℕ}

/-! ### Part 1: packet irrelevance for the fair reader -/

theorem child_key_irrelevant (c : Plan N) (a : Setting k N) (key : T)
    (inside : Bool) (h j q : ℕ) (s : ZMod q) :
    MainHybridFairReaderCm.child c ({a with key := key} : Setting k N) inside h j q s =
      MainHybridFairReaderCm.child c a inside h j q s := by
  unfold MainHybridFairReaderCm.child
  by_cases lo : q ≤ 2 ^ c.schedule.terminal
  · rw [ite_eq_left lo, ite_eq_left lo]
  · rw [ite_eq_right lo, ite_eq_right lo]
    by_cases hi : q ≤ 2 ^ c.schedule.maxLabel
    · rw [ite_eq_left hi, ite_eq_left hi]
      exact CofinalMainTotalSampleSettingCm.inner_key_irrelevant c a key h j q s
    · rw [ite_eq_right hi, ite_eq_right hi]

theorem branch_key_irrelevant (c : Plan N) (a : Setting k N) (key : T)
    (inside : Bool) (h j : ℕ) :
    MainHybridReaderCm.branch c ({a with key := key} : Setting k N) inside h j =
      MainHybridReaderCm.branch c a inside h j := by
  funext q s
  rw [← MainHybridFairReaderCm.child_eq, ← MainHybridFairReaderCm.child_eq]
  exact congrArg FairStoppedSuffix.Reader.read
    (child_key_irrelevant c a key inside h j q s)

theorem root_key_irrelevant (c : Plan N) (a : Setting k N) (key : T) (p : ℕ) :
    MainHybridFairReaderCm.root c ({a with key := key} : Setting k N) p =
      MainHybridFairReaderCm.root c a p := by
  unfold MainHybridFairReaderCm.root
  have hbr := branch_key_irrelevant c a key false N.size.size (routes (c.tag p))
  have hfirst : c.first ({a with key := key} : Setting k N) p = c.first a p := rfl
  have hchild : MainHybridFairReaderCm.child c ({a with key := key} : Setting k N) false
      N.size.size (routes (c.tag p)) =
      MainHybridFairReaderCm.child c a false N.size.size (routes (c.tag p)) := by
    funext q s
    exact child_key_irrelevant c a key false N.size.size (routes (c.tag p)) q s
  simp only [hbr, hfirst, hchild]

theorem root_packet_irrelevant {n : ℕ} {built : T}
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (good : BitYBaseCalls.Coefficients N n built)
    (numeric probes numeric' probes' : T) (z : PhysicalRootedLaw.Tape)
    (c : Plan N) (p : ℕ) :
    MainHybridFairReaderCm.root c
        (CofinalMainTotalSampleSettingCm.total (k := k) rh grh good numeric' probes' z) p =
      MainHybridFairReaderCm.root c
        (CofinalMainTotalSampleSettingCm.total (k := k) rh grh good numeric probes z) p := by
  let a := CofinalMainTotalSampleSettingCm.total (k := k) rh grh good numeric probes z
  let b := CofinalMainTotalSampleSettingCm.total (k := k) rh grh good numeric' probes' z
  change MainHybridFairReaderCm.root c {a with key := b.key} p =
      MainHybridFairReaderCm.root c a p
  exact root_key_irrelevant c a b.key p

/-! ### Part 2: oversampled trimmed surplus -/

private theorem failedReceipt_nonneg (r : T) : 0 ≤ failedReceipt r := by
  unfold failedReceipt
  split <;> norm_num

private theorem charged_nonneg {N : ℕ} (eligible : Row N → Prop) :
    ∀ (rows : List (Row N)) (receipts : List T),
      0 ≤ CofinalMainCappedPrefixDebitCm.charged eligible rows receipts
  | [], _ => le_rfl
  | _ :: _, [] => le_rfl
  | row :: rows, r :: rs => by
    change 0 ≤ (if eligible row then failedReceipt r else 0) +
      CofinalMainCappedPrefixDebitCm.charged eligible rows rs
    have h1 : 0 ≤ (if eligible row then failedReceipt r else 0) := by
      split
      · exact failedReceipt_nonneg r
      · exact le_rfl
    exact add_nonneg h1 (charged_nonneg eligible rows rs)

private theorem failedReceipt_frame_failed {N : ℕ} (lo hi : ℕ) (i : ℕ) :
    failedReceipt (frame lo hi (i, (Outcome.failed : Outcome N _))) = 1 := by
  unfold failedReceipt frame
  simp [PrivateDescendantTagsCm.output, CappedPrivateDescendantSlotCm.output,
    BitTape.Private.FactorScan.tree, T.left, T.right, T.tag]

theorem eligible_success_count {N : ℕ} (eligible : Row N → Prop) (lo hi : ℕ) :
    ∀ (rows : List (Row N)) (records : List (Record N)),
      records.length = rows.length →
      CofinalMainCappedPrefixDebitCm.charged eligible rows
        (records.map (frame lo hi)) = 0 →
      MainFactorPickCm.first records = none →
      (rows.filter (fun r => decide (eligible r))).length ≤ (flags records).count true := by
  intro rows
  induction rows with
  | nil =>
    intro records hlen _ _
    have : records = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst this
    simp
  | cons row rows ih =>
    intro records hlen hcharged hfirst
    cases records with
    | nil => simp at hlen
    | cons head tail =>
      obtain ⟨i, o⟩ := head
      have hlen' : tail.length = rows.length := by simpa using hlen
      have hmap : (List.map (frame lo hi) ((i, o) :: tail)) =
          (frame lo hi (i, o)) :: tail.map (frame lo hi) := rfl
      rw [hmap] at hcharged
      have hsplit : CofinalMainCappedPrefixDebitCm.charged eligible (row :: rows)
          ((frame lo hi (i, o)) :: tail.map (frame lo hi)) =
          (if eligible row then failedReceipt (frame lo hi (i, o)) else 0) +
            CofinalMainCappedPrefixDebitCm.charged eligible rows (tail.map (frame lo hi)) := rfl
      rw [hsplit] at hcharged
      have htail0 : CofinalMainCappedPrefixDebitCm.charged eligible rows
          (tail.map (frame lo hi)) = 0 := by
        have h1 : 0 ≤ (if eligible row then failedReceipt (frame lo hi (i, o)) else 0) := by
          split
          · exact failedReceipt_nonneg _
          · exact le_rfl
        have h2 : 0 ≤ CofinalMainCappedPrefixDebitCm.charged eligible rows
            (tail.map (frame lo hi)) := charged_nonneg eligible rows _
        linarith only [hcharged, h1, h2]
      have hhead0 : (if eligible row then failedReceipt (frame lo hi (i, o)) else 0) = 0 := by
        have h1 : 0 ≤ (if eligible row then failedReceipt (frame lo hi (i, o)) else 0) := by
          split
          · exact failedReceipt_nonneg _
          · exact le_rfl
        have h2 : 0 ≤ CofinalMainCappedPrefixDebitCm.charged eligible rows
            (tail.map (frame lo hi)) := charged_nonneg eligible rows _
        linarith only [hcharged, h1, h2]
      cases o with
      | failed =>
        have htailfirst : MainFactorPickCm.first tail = none := by
          simpa [MainFactorPickCm.first, pick] using hfirst
        have htail := ih tail hlen' htail0 htailfirst
        have hno : ¬ eligible row := by
          intro hel
          rw [ite_eq_left hel, failedReceipt_frame_failed] at hhead0
          norm_num at hhead0
        have hfilt : (row :: rows).filter (fun r => decide (eligible r)) =
            rows.filter (fun r => decide (eligible r)) := by
          simp [hno]
        rw [hfilt]
        have hflags : flags ((i, Outcome.failed) :: tail) =
            false :: flags tail := rfl
        rw [hflags, List.count_cons]
        simp
        exact htail
      | factor d proper =>
        simp [MainFactorPickCm.first, pick] at hfirst
      | row rs =>
        have htailfirst : MainFactorPickCm.first tail = none := by
          simpa [MainFactorPickCm.first, pick] using hfirst
        have htail := ih tail hlen' htail0 htailfirst
        have hflags : flags ((i, Outcome.row rs) :: tail) =
            true :: flags tail := rfl
        rw [hflags, List.count_cons]
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hel : eligible row
        · have hfilt : (row :: rows).filter (fun r => decide (eligible r)) =
              row :: rows.filter (fun r => decide (eligible r)) := by
            simp [hel]
          rw [hfilt, List.length_cons]
          omega
        · have hfilt : (row :: rows).filter (fun r => decide (eligible r)) =
              rows.filter (fun r => decide (eligible r)) := by
            simp [hel]
          rw [hfilt]
          omega

private theorem zip_filter_length {N : ℕ} (records : List (Record N)) :
    ((records.zip (flags records)).filter Prod.snd).length = (flags records).count true := by
  induction records with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨i, o⟩ := head
    cases o with
    | failed =>
      have hflags : flags ((i, Outcome.failed) :: tail) = false :: flags tail := rfl
      rw [hflags]
      simp [ih]
    | factor d proper =>
      have hflags : flags ((i, Outcome.factor d proper) :: tail) = false :: flags tail := rfl
      rw [hflags]
      simp [ih]
    | row rs =>
      have hflags : flags ((i, Outcome.row rs) :: tail) = true :: flags tail := rfl
      rw [hflags]
      simp [ih]

private theorem zip_filter_take_length {N : ℕ} (records : List (Record N)) (cap : ℕ)
    (hcap : cap ≤ (flags records).count true) :
    (((records.zip (flags records)).filter Prod.snd).take cap).length = cap := by
  rw [List.length_take, zip_filter_length]
  omega

private theorem flags_trimmed_count {N : ℕ} (records : List (Record N)) (cap : ℕ)
    (hcap : cap ≤ (flags records).count true) :
    (flags ((((records.zip (flags records)).filter Prod.snd).take cap).map Prod.fst)).count true
      = cap := by
  induction records generalizing cap with
  | nil =>
    have h0 : cap = 0 := by
      have hf0 : flags ([] : List (Record N)) = [] := rfl
      rw [hf0, List.count_nil] at hcap
      omega
    subst h0
    rfl
  | cons head tail ih =>
    obtain ⟨i, o⟩ := head
    cases o with
    | failed =>
      have hflags : flags ((i, Outcome.failed) :: tail) = false :: flags tail := rfl
      rw [hflags] at hcap ⊢
      simp only [List.zip_cons_cons, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact ih cap (by simpa [List.count_cons] using hcap)
    | factor d proper =>
      have hflags : flags ((i, Outcome.factor d proper) :: tail) = false :: flags tail := rfl
      rw [hflags] at hcap ⊢
      simp only [List.zip_cons_cons, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact ih cap (by simpa [List.count_cons] using hcap)
    | row rs =>
      have hflags : flags ((i, Outcome.row rs) :: tail) = true :: flags tail := rfl
      rw [hflags] at hcap ⊢
      simp only [List.zip_cons_cons, List.filter_cons, ↓reduceIte]
      cases cap with
      | zero => rfl
      | succ cap' =>
        have hcap' : cap' ≤ (flags tail).count true := by
          simpa [List.count_cons] using hcap
        have htail := ih cap' hcap'
        simp only [List.take_succ_cons, List.map_cons]
        have hcons : flags ((i, Outcome.row rs) ::
            ((((tail.zip (flags tail)).filter Prod.snd).take cap').map Prod.fst)) =
            true :: flags ((((tail.zip (flags tail)).filter Prod.snd).take cap').map Prod.fst) := rfl
        rw [hcons, List.count_cons, htail]
        simp

private theorem filter_snd_length_eq_count {α : Type} (l : List (α × Bool)) :
    (l.filter Prod.snd).length = (l.map Prod.snd).count true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    cases b <;> simp [ih]

private theorem zip_map_snd_eq {α β : Type} (xs : List α) (ys : List β)
    (h : xs.length = ys.length) :
    (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons, Prod.snd]
      rw [ih ys (by simpa using h)]

theorem picked_length_eq {N : ℕ} (ss : List (ReachedRow N)) (records : List (Record N))
    (cap : ℕ) (hlen : ss.length = records.length)
    (hcap : cap ≤ (flags records).count true) :
    (((ss.zip (flags records)).filter Prod.snd).take cap).length = cap := by
  have hfl : (flags records).length = records.length := by
    unfold flags
    simp
  have hmap : (ss.zip (flags records)).map Prod.snd = flags records :=
    zip_map_snd_eq ss (flags records) (hlen.trans hfl.symm)
  have hfilter : ((ss.zip (flags records)).filter Prod.snd).length =
      (flags records).count true := by
    rw [filter_snd_length_eq_count, hmap]
  rw [List.length_take, hfilter]
  omega

theorem oversampled_trimmed_surplus {N : ℕ} (eligible : Row N → Prop) (lo hi columns : ℕ)
    (rows : List (Row N)) (records : List (Record N))
    (hlen : records.length = rows.length)
    (hcharged : CofinalMainCappedPrefixDebitCm.charged eligible rows
      (records.map (frame lo hi)) = 0)
    (hfirst : MainFactorPickCm.first records = none)
    (hrows : 64 * columns ≤ (rows.filter (fun r => decide (eligible r))).length) :
    64 * columns ≤ (flags records).count true ∧
      ((((records.zip (flags records)).filter Prod.snd).take (64 * columns)).length
        = 64 * columns) ∧
      (flags ((((records.zip (flags records)).filter Prod.snd).take (64 * columns)).map
        Prod.fst)).count true = 64 * columns ∧
      48 * columns ≤
        (flags ((((records.zip (flags records)).filter Prod.snd).take (64 * columns)).map
          Prod.fst)).count true := by
  have hcount := eligible_success_count eligible lo hi rows records hlen hcharged hfirst
  have hcap : 64 * columns ≤ (flags records).count true := le_trans hrows hcount
  refine ⟨hcap, ?_, ?_, ?_⟩
  · exact zip_filter_take_length records (64 * columns) hcap
  · exact flags_trimmed_count records (64 * columns) hcap
  · rw [flags_trimmed_count records (64 * columns) hcap]
    omega

end Wave3GConcreteCascadeCleanBridgeCm

#print axioms Wave3GConcreteCascadeCleanBridgeCm.child_key_irrelevant
#print axioms Wave3GConcreteCascadeCleanBridgeCm.branch_key_irrelevant
#print axioms Wave3GConcreteCascadeCleanBridgeCm.root_key_irrelevant
#print axioms Wave3GConcreteCascadeCleanBridgeCm.root_packet_irrelevant
#print axioms Wave3GConcreteCascadeCleanBridgeCm.eligible_success_count
#print axioms Wave3GConcreteCascadeCleanBridgeCm.picked_length_eq
#print axioms Wave3GConcreteCascadeCleanBridgeCm.oversampled_trimmed_surplus
