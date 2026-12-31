/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseWorkCm
public import Wave3GConcreteGoldenFibreCloseBridgeCm
public import BitPublicOrderClock
public import BitPublicModularClock
public import Batteries.Tactic.OpenPrivate
import all BitPublicOrderClock
import all BitPublicModularClock
public import PrivateRadixQueriesCm
import all PrivateRadixQueriesCm
public import PrivateRadixTableCm
import all PrivateRadixTableCm
public import ExpandedSignedParityCm
import all Wave3GConcreteGoldenMasterCloseWorkCm
import all CascadeTerminalWireCm
import all NarrowBandWindowRequestsCm
import all SuccessfulDescendantMaskCm
import all CorrectedBandTargetQueueCm
import all DescendantRadixQueriesCm

public section

/-! Concrete Stage-4 `LedgersBounds`, `DriverWorkBounds` (`fieldExecSum` via `∑ L_q^2 ≤ (∑ L_q)^2`),
`DriverWorkFit`, `driverWorkCap_rate`, and master `stage4TotalStagesWorkCap_fits_publicBudget_eventual`
discharging `ConcreteFibreReplayData.hBillFits` for `Wave3GConcreteGoldenMasterCloseCm`. -/

noncomputable section
namespace Wave3GConcreteGoldenMasterCloseWorkCm

open Filter Real BitTape BitXCode BitYCost BitYBackend BitTape.Packing
open TreeIO (tape width word)
open FixedCofinalParametersCm (Parameters privateQuery)
open CofinalPrivateSizeRatesCm (B ζ)
open CofinalGeneratedRoomCm (Room)
open RationalBandSpecsCm (value)
open ScheduledNativeClockCm (gen)
open CofinalScheduledWinsCm (coefficient)
open CofinalScheduleBudgetSplitCm (publicBudget)
open NativeMixedLedger (Family FieldSlot slotID)
open InitialMainSignedLedgerCm (ReachedRow)
open PostPeelSignedArchiveCm (SignedRow)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open PrivateMixedDriverTailCm (Ledger SolveFit RecoverFit)
open Wave3GConcreteOpeningWiringCm
  (nMain MMain nGrp MGrp nWide MWide auxCount auxGroups SetupOpened)
open Wave3GConcreteGoldenStage4Cm (stage4TotalStagesWork)
open Wave3GConcreteGoldenFibreMemberCm (stage2ScanFeeCap stage4TotalStagesWorkCap)
open Wave3GConcreteGoldenFibreCloseBridgeCm (resumeCopyWorkCap)
open private plainFast from PrivateRadixQueriesCm
open private emitFast from PrivateRadixTableCm
open ExpandedSignedParityCm (keyFee)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 180000

/-! ### Section S4.1. Elementary Sum-of-Squares & Distinct-Field Atom Partition Bounds -/

theorem sum_sq_le_sq_sum (xs : List ℕ) :
    (xs.map fun k => k ^ 2).sum ≤ xs.sum ^ 2 := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hSq : (a + tl.sum) ^ 2 = a ^ 2 + 2 * a * tl.sum + tl.sum ^ 2 := by ring
    omega

theorem sum_list_le_mul_max {α : Type*} (f : α → ℕ) (xs : List α) (M : ℕ)
    (h : ∀ x ∈ xs, f x ≤ M) :
    (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem sum_filter_disjoint_fields {α : Type*} (key : α → ℕ) :
    ∀ (fields : List ℕ) (xs : List α),
      fields.Nodup →
      (fields.map fun j => (xs.filter fun x => decide (key x = j)).length).sum ≤ xs.length := by
  intro fields
  induction fields with
  | nil => intro _ _; simp
  | cons j rest ih =>
    intro xs hNd
    obtain ⟨hNotMem, hNdRest⟩ := List.nodup_cons.mp hNd
    simp only [List.map_cons, List.sum_cons]
    let xsNe := xs.filter fun x => decide (key x ≠ j)
    have hSplit : (xs.filter fun x => decide (key x = j)).length + xsNe.length = xs.length := by
      clear ih hNotMem hNdRest
      induction xs with
      | nil => simp [xsNe]
      | cons a tl ihx =>
        dsimp only [xsNe] at ihx ⊢
        simp only [ne_eq] at ihx ⊢
        by_cases h : key a = j
        · simp only [List.filter_cons, h, decide_true, decide_false, not_true_eq_false,
            List.length_cons, ↓reduceIte, Bool.false_eq_true]
          omega
        · simp only [List.filter_cons, h, decide_false, decide_true, not_false_eq_true,
            List.length_cons, ↓reduceIte, Bool.false_eq_true]
          omega
    have hRestEq : ∀ k ∈ rest,
        (xs.filter fun x => decide (key x = k)).length =
        (xsNe.filter fun x => decide (key x = k)).length := by
      intro k hk
      have hne : k ≠ j := fun heq => hNotMem (heq ▸ hk)
      congr 1
      dsimp only [xsNe]
      rw [List.filter_filter]
      refine List.filter_congr fun x _ => ?_
      by_cases hxk : key x = k
      · simp [hxk, hne]
      · simp [hxk]
    have hMapEq : (rest.map fun k => (xs.filter fun x => decide (key x = k)).length) =
        (rest.map fun k => (xsNe.filter fun x => decide (key x = k)).length) :=
      List.map_congr_left hRestEq
    rw [hMapEq]
    have hRec := ih xsNe hNdRest
    omega

/-- Across any `Nodup` list of field recipes `rs`, the sum of `(SelectedExpandedFieldCm.selected rows q.field reply).length`
is bounded by `rows.length * atomCap`! -/
theorem sum_selected_atoms_le {N : ℕ}
    (rs : List (SelectedSignedFieldPacketCm.Recipe N))
    (rows : List SignedRow) (reply : Pick.Answer) (atomCap : ℕ)
    (hNd : (rs.map SelectedSignedFieldPacketCm.Recipe.field).Nodup)
    (hAtoms : ∀ s ∈ rows, (ExpandedSignedSplitCm.atomPart s.entries).length ≤ atomCap) :
    (rs.map fun q => (SelectedExpandedFieldCm.selected rows q.field reply).length).sum ≤
      rows.length * atomCap := by
  let chosen := SelectedRationalRootsCm.chosen rows reply
  let allAtoms : List ExpandedSignedSplitCm.SignedAtom :=
    chosen.flatMap (fun s => ExpandedSignedSplitCm.atomPart s.entries)
  have hSub : chosen.Sublist rows := by
    dsimp only [chosen]
    unfold SelectedRationalRootsCm.chosen
    clear allAtoms chosen hAtoms hNd
    generalize reply.getD [] = marks
    induction rows generalizing marks with
    | nil => simp [Pick.chosen]
    | cons a tl ih =>
      cases marks with
      | nil => simp [Pick.chosen]
      | cons m ms =>
        by_cases hit : m.2 = 1
        · simp only [Pick.chosen, List.zip_cons_cons, List.filterMap_cons, hit, ite_true]
          exact List.Sublist.cons_cons _ (ih ms)
        · simp only [Pick.chosen, List.zip_cons_cons, List.filterMap_cons, hit, ite_false]
          exact List.Sublist.cons _ (ih ms)
  have hChosenSub : ∀ s ∈ chosen, s ∈ rows := fun s hs => hSub.subset hs
  have hChosenLen : chosen.length ≤ rows.length := hSub.length_le
  have hAllLen : allAtoms.length ≤ rows.length * atomCap := by
    dsimp only [allAtoms]
    rw [List.length_flatMap]
    exact (sum_list_le_mul_max (fun s => (ExpandedSignedSplitCm.atomPart s.entries).length) chosen atomCap
      (fun s hs => hAtoms s (hChosenSub s hs))).trans (Nat.mul_le_mul_right _ hChosenLen)
  have hSelEq : ∀ q : SelectedSignedFieldPacketCm.Recipe N,
      (SelectedExpandedFieldCm.selected rows q.field reply).length =
      (allAtoms.filter fun a => decide (a.1.field = q.field)).length := by
    intro q
    unfold SelectedExpandedFieldCm.selected SelectedExpandedFieldCm.fieldAtoms
    dsimp only [allAtoms, chosen]
    congr 1
    induction SelectedRationalRootsCm.chosen rows reply with
    | nil => rfl
    | cons s tl ih =>
      simp only [List.flatMap_cons, List.filter_append, ih]
      rfl
  have hMapEq : (rs.map fun q => (SelectedExpandedFieldCm.selected rows q.field reply).length) =
      ((rs.map SelectedSignedFieldPacketCm.Recipe.field).map fun j =>
        (allAtoms.filter fun a => decide (a.1.field = j)).length) := by
    rw [List.map_map]
    exact List.map_congr_left fun q _ => hSelEq q
  rw [hMapEq]
  exact (sum_filter_disjoint_fields (fun a : ExpandedSignedSplitCm.SignedAtom => a.1.field)
    (rs.map SelectedSignedFieldPacketCm.Recipe.field) allAtoms hNd).trans hAllLen

/-! ### Section S4.2. `Rate 0` Peeling Step & Intermediate Tree Width Bounds -/

theorem entryTree_width_le {Atom : Type} (encode : Atom → T) (keyW atomW expSz : ℕ)
    (e : SignedPeelingSubstitutionCm.Entry Atom)
    (hKey : ∀ k, e.1 = .inl k → width (PhysicalSignedPeelingCm.label encode (.inl k)) ≤ keyW)
    (hAtom : ∀ a, e.1 = .inr a → width (encode a) ≤ atomW)
    (hExp : e.2.natAbs.size ≤ expSz) :
    width (PhysicalSignedPeelingCm.entryTree encode e) ≤ max keyW (atomW + 5) + 4 * expSz + 15 := by
  unfold PhysicalSignedPeelingCm.entryTree
  rw [TreeIO.pair_width]
  have hInt : width (integer e.2) ≤ 4 * expSz + 10 := by
    cases h : e.2 with
    | ofNat m =>
      unfold integer
      rw [TreeIO.pair_width]
      have h1 := BitTape.Genus.width_num m
      have h2 : width (T.bit false) ≤ 3 := by decide
      have h3 : m.size ≤ expSz := by simpa [h] using hExp
      omega
    | negSucc m =>
      unfold integer
      rw [TreeIO.pair_width]
      have h1 := BitTape.Genus.width_num m
      have h2 : width (T.bit true) ≤ 3 := by decide
      have h3 : m.size ≤ expSz := (Nat.size_le_size (Nat.le_succ m)).trans (by simpa [h] using hExp)
      omega
  have hLbl : width (PhysicalSignedPeelingCm.label encode e.1) ≤ max keyW (atomW + 5) := by
    cases h : e.1 with
    | inl k => exact (hKey k h).trans (le_max_left _ _)
    | inr a =>
      unfold PhysicalSignedPeelingCm.label
      rw [TreeIO.pair_width]
      have hB : width (T.bit true) ≤ 3 := by decide
      have hA := hAtom a h
      omega
  omega

theorem wordTree_width_le {Atom : Type} (encode : Atom → T) (entW : ℕ)
    (es : List (SignedPeelingSubstitutionCm.Entry Atom))
    (hEnt : ∀ e ∈ es, width (PhysicalSignedPeelingCm.entryTree encode e) ≤ entW) :
    width (PhysicalSignedPeelingCm.wordTree encode es) ≤ es.length * (entW + 1) + 1 := by
  induction es with
  | nil => simp [PhysicalSignedPeelingCm.wordTree, BitYPrivate.listTree, TreeIO.nil_width]
  | cons e tl ih =>
    have h1 := hEnt e List.mem_cons_self
    have h2 := ih (fun x hx => hEnt x (List.mem_cons_of_mem _ hx))
    simp only [PhysicalSignedPeelingCm.wordTree, BitYPrivate.listTree, List.foldr_cons, TreeIO.pair_width,
      List.length_cons, Nat.succ_mul] at h2 ⊢
    omega

theorem scaleFee_le {Atom : Type} (n : ℤ) (word : List (SignedPeelingSubstitutionCm.Entry Atom))
    (expSz nSz : ℕ) (hn : n.natAbs.size ≤ nSz)
    (hW : ∀ e ∈ word, e.2.natAbs.size ≤ expSz) :
    PhysicalSignedPeelingCm.scaleFee n word ≤
      word.length * (BitYArithmetic.intMulCost expSz nSz + 35) + 8 := by
  have hMulMono : ∀ a₁ a₂ b₁ b₂, a₁ ≤ a₂ → b₁ ≤ b₂ →
      BitYArithmetic.intMulCost a₁ b₁ ≤ BitYArithmetic.intMulCost a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    unfold BitYArithmetic.intMulCost
    have h1 := Nat.mul_le_mul ha (show 64 * b₁ + 60 ≤ 64 * b₂ + 60 by omega)
    omega
  induction word with
  | nil => simp [PhysicalSignedPeelingCm.scaleFee]
  | cons e tl ih =>
    have h1 := hW e List.mem_cons_self
    have h2 := ih (fun x hx => hW x (List.mem_cons_of_mem _ hx))
    have hM := hMulMono e.2.natAbs.size expSz n.natAbs.size nSz h1 hn
    simp only [PhysicalSignedPeelingCm.scaleFee, List.length_cons, Nat.succ_mul] at h2 ⊢
    omega

theorem substitutionFee_le {Atom : Type} (key : FifthSignedSourceWord.RationalKey)
    (word es : List (SignedPeelingSubstitutionCm.Entry Atom))
    (codeSz wordLen wordExpSz rowExpSz : ℕ)
    (hCode : (LiteralPublicRational.code key).size ≤ codeSz)
    (hWordLen : word.length ≤ wordLen)
    (hWordExp : ∀ w ∈ word, w.2.natAbs.size ≤ wordExpSz)
    (hRowExp : ∀ e ∈ es, e.2.natAbs.size ≤ rowExpSz)
    (hRowKey : ∀ e ∈ es, ∀ k, e.1 = .inl k → (LiteralPublicRational.code k).size ≤ codeSz) :
    PhysicalSignedPeelingCm.substitutionFee key word es ≤
      es.length * (76 * codeSz + wordLen * (BitYArithmetic.intMulCost wordExpSz rowExpSz + 35) + 160) + 8 := by
  induction es with
  | nil => simp [PhysicalSignedPeelingCm.substitutionFee]
  | cons e tl ih =>
    have hTl := ih (fun x hx => hRowExp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hRowKey x (List.mem_cons_of_mem _ hx))
    have hRE := hRowExp e List.mem_cons_self
    rcases e with ⟨(k | a), exp⟩
    · simp only [PhysicalSignedPeelingCm.substitutionFee, List.length_cons, Nat.succ_mul] at hTl ⊢
      have hMin : min (LiteralPublicRational.code key).size (LiteralPublicRational.code k).size ≤ codeSz :=
        (min_le_left _ _).trans hCode
      by_cases hEq : key = k
      · subst hEq
        simp only [ite_true]
        have hSc := scaleFee_le exp word wordExpSz rowExpSz hRE hWordExp
        have hScLe : word.length * (BitYArithmetic.intMulCost wordExpSz rowExpSz + 35) ≤
            wordLen * (BitYArithmetic.intMulCost wordExpSz rowExpSz + 35) :=
          Nat.mul_le_mul_right _ hWordLen
        omega
      · simp only [hEq, ite_false]; omega
    · simp only [PhysicalSignedPeelingCm.substitutionFee, List.length_cons, Nat.succ_mul] at hTl ⊢
      omega

/-- Explicit `Rate 0` upper bound on `Wave3GConcreteGoldenExecInstCm.peelStepMax` from uniform
intermediate entry-length / exponent / width bounds across all prefixes of `rs`! -/
theorem peelStepMax_le_of_prefix_bounds {Atom : Type} (encode : Atom → T)
    (rs : List (OrderedPhysicalPeelCm.Rule Atom))
    (row : PhysicalSignedPeelingCm.Row Atom)
    (idW ruleMaxW maxEntries codeSz wordLen wordExpSz rowExpSz entW : ℕ)
    (hId : width row.identity ≤ idW)
    (hRuleW : ∀ r ∈ rs, width (OrderedPhysicalPeelCm.ruleTree encode r) ≤ ruleMaxW ∧
      (LiteralPublicRational.code r.1).size ≤ codeSz ∧
      r.2.length ≤ wordLen ∧
      (∀ w ∈ r.2, w.2.natAbs.size ≤ wordExpSz))
    (hPrefixes : ∀ k : ℕ,
      let es := SignedPeelingSubstitutionCm.peel (rs.take k) row.entries
      es.length ≤ maxEntries ∧
      (∀ e ∈ es, e.2.natAbs.size ≤ rowExpSz ∧
        width (PhysicalSignedPeelingCm.entryTree encode e) ≤ entW ∧
        ∀ k', e.1 = .inl k' → (LiteralPublicRational.code k').size ≤ codeSz)) :
    Wave3GConcreteGoldenExecInstCm.peelStepMax encode rs row ≤
      max ruleMaxW (max (idW + maxEntries * (entW + 1) + 2)
        (maxEntries * (76 * codeSz + wordLen * (BitYArithmetic.intMulCost wordExpSz rowExpSz + 35) + 160) + 30)) := by
  let B := max ruleMaxW (max (idW + maxEntries * (entW + 1) + 2)
    (maxEntries * (76 * codeSz + wordLen * (BitYArithmetic.intMulCost wordExpSz rowExpSz + 35) + 160) + 30))
  have go : ∀ (rem : List (OrderedPhysicalPeelCm.Rule Atom)) (cur : PhysicalSignedPeelingCm.Row Atom) (off : ℕ),
      cur.identity = row.identity →
      cur.entries = SignedPeelingSubstitutionCm.peel (rs.take off) row.entries →
      rem = rs.drop off →
      Wave3GConcreteGoldenExecInstCm.peelStepMax encode rem cur ≤ B := by
    intro rem
    induction rem with
    | nil => intro _ _ _ _ _; exact Nat.zero_le _
    | cons r tl ih =>
      intro cur off hIdEq hEntEq hDrop
      have hrIn : r ∈ rs := by
        have : r ∈ rs.drop off := hDrop ▸ List.mem_cons_self
        exact List.mem_of_mem_drop this
      obtain ⟨hRW, hRC, hRL, hRE⟩ := hRuleW r hrIn
      have hP0 := hPrefixes off
      have hTakeNext : rs.take (off + 1) = rs.take off ++ [r] := by
        have hLt : off < rs.length := by
          by_contra hGe; push Not at hGe
          have hNil : rs.drop off = [] := List.drop_eq_nil_of_le hGe
          rw [hNil] at hDrop; cases hDrop
        have hGet : rs[off]'hLt = r := by
          have h1 : (rs.drop off).head? = some r := by rw [← hDrop]; rfl
          have h2 : (rs.drop off).head? = some (rs[off]'hLt) := by
            rw [List.drop_eq_getElem_cons hLt]; rfl
          exact Option.some.inj (h2.symm.trans h1)
        rw [List.take_add_one, List.getElem?_eq_getElem hLt, hGet]
        simp
      have hP1 := hPrefixes (off + 1)
      have hPeelNext : SignedPeelingSubstitutionCm.peel (rs.take (off + 1)) row.entries =
          SignedPeelingSubstitutionCm.substitute r.1 r.2 cur.entries := by
        rw [hTakeNext]
        have hApp : ∀ (xs ys : List (OrderedPhysicalPeelCm.Rule Atom)) (es : List (SignedPeelingSubstitutionCm.Entry Atom)),
            SignedPeelingSubstitutionCm.peel (xs ++ ys) es =
            SignedPeelingSubstitutionCm.peel ys (SignedPeelingSubstitutionCm.peel xs es) := by
          intro xs ys; induction xs with
          | nil => intro _; rfl
          | cons _ _ ihx => intro _; exact ihx _
        rw [hApp, ← hEntEq]; rfl
      have hCurTree : width (cur.tree encode) ≤ idW + maxEntries * (entW + 1) + 2 := by
        unfold PhysicalSignedPeelingCm.Row.tree
        rw [TreeIO.pair_width, hIdEq]
        have hW := wordTree_width_le encode entW cur.entries (fun e he => (hP0.2 e (hEntEq ▸ he)).2.1)
        have hL : cur.entries.length ≤ maxEntries := hEntEq ▸ hP0.1
        have hMul := Nat.mul_le_mul_right (entW + 1) hL
        omega
      have hNextTree : width ((cur.after r.1 r.2).tree encode) ≤ idW + maxEntries * (entW + 1) + 2 := by
        unfold PhysicalSignedPeelingCm.Row.tree PhysicalSignedPeelingCm.Row.after
        rw [TreeIO.pair_width]
        have hIdN : (PhysicalSignedPeelingCm.Row.mk cur.row cur.ordinal
            (SignedPeelingSubstitutionCm.substitute r.1 r.2 cur.entries)).identity = row.identity := hIdEq
        rw [hIdN]
        have hW := wordTree_width_le encode entW (SignedPeelingSubstitutionCm.substitute r.1 r.2 cur.entries)
          (fun e he => (hP1.2 e (hPeelNext ▸ he)).2.1)
        have hL : (SignedPeelingSubstitutionCm.substitute r.1 r.2 cur.entries).length ≤ maxEntries :=
          hPeelNext ▸ hP1.1
        have hMul := Nat.mul_le_mul_right (entW + 1) hL
        dsimp only
        omega
      have hFee : OrderedPhysicalPeelCm.fee r cur ≤
          maxEntries * (76 * codeSz + wordLen * (BitYArithmetic.intMulCost wordExpSz rowExpSz + 35) + 160) + 30 := by
        unfold OrderedPhysicalPeelCm.fee
        have hSub := substitutionFee_le r.1 r.2 cur.entries codeSz wordLen wordExpSz rowExpSz
          hRC hRL hRE (fun e he => (hP0.2 e (hEntEq ▸ he)).1)
          (fun e he => (hP0.2 e (hEntEq ▸ he)).2.2)
        have hL : cur.entries.length ≤ maxEntries := hEntEq ▸ hP0.1
        have hMul := Nat.mul_le_mul_right
          (76 * codeSz + wordLen * (BitYArithmetic.intMulCost wordExpSz rowExpSz + 35) + 160) hL
        omega
      have hDropNext : tl = rs.drop (off + 1) := by
        have h1 : rs.drop off = r :: tl := hDrop.symm
        have h2 : (rs.drop off).tail = rs.drop (off + 1) := by
          rw [List.tail_drop, Nat.add_comm]
        rw [← h2, h1]; rfl
      have hRest := ih (cur.after r.1 r.2) (off + 1) hIdEq hPeelNext.symm hDropNext
      unfold Wave3GConcreteGoldenExecInstCm.peelStepMax
      refine max_le (hRW.trans (le_max_left _ _))
        (max_le (hCurTree.trans ((le_max_left _ _).trans (le_max_right _ _)))
          (max_le (hNextTree.trans ((le_max_left _ _).trans (le_max_right _ _)))
            (max_le (hFee.trans ((le_max_right _ _).trans (le_max_right _ _))) hRest)))
  exact go rs row 0 rfl rfl (List.drop_zero.symm)

/-! ### Section S4.3. Quadratic-in-Atoms `productRun` & `answerCeiling` Bounds + `Rate (2 * b)` Sums -/

/-- `Rate 0` for `2 ^ (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 2)` via `BitYBackend.binary`! -/
theorem two_pow_max_field_deg_rate0 {X : ℕ → Type} (column : Parameters)
    (_hBcolLo : (9508 / 10000 : ℝ) ≤ (B column : ℝ))
    (hBcolHi : (B column : ℝ) ≤ 24 / 25) :
    Rate 0 (fun N (_ : X N) => 2 ^ (max (nMain N) (max (nWide (B column) N) (nGrp N)) + 2)) := by
  have h1 : BitYSparse.Small (fun N => 2 ^ ActualFieldDegree.degree 5 N) :=
    BitYBackend.binary (by norm_num : (0 : ℝ) < 5)
  have hMono : ∀ {δ : ℝ} (hδ : δ ≤ 5) (N : ℕ),
      ActualFieldDegree.degree δ N ≤ ActualFieldDegree.degree 5 N := by
    intro δ hδ N
    unfold ActualFieldDegree.degree
    have hRnd := ActualFieldDegree.rounding (ActualFieldDegree.target 5 N)
    refine ActualFieldDegree.least hRnd.1 hRnd.2.1 ?_
    have hBq0 : 0 ≤ (InputDegreeScale.bitQuot N) ^ (1 / 3 : ℝ) :=
      Real.rpow_nonneg (by unfold InputDegreeScale.bitQuot; positivity) _
    unfold ActualFieldDegree.target
    exact (mul_le_mul_of_nonneg_right hδ hBq0).trans hRnd.2.2.1
  have hM : ∀ᶠ N in atTop, nMain N + 2 ≤ ActualFieldDegree.degree 5 N := by
    refine Eventually.of_forall fun N => ?_
    have hge3 : 3 ≤ Wave3GPrivateTenMainInputs.degree N := (ActualFieldDegree.rounding _).2.1
    have hdn : nMain N + 2 = Wave3GPrivateTenMainInputs.degree N := by unfold nMain; omega
    rw [hdn]
    exact hMono (by norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10]) N
  have hG : ∀ᶠ N in atTop, nGrp N + 2 ≤ ActualFieldDegree.degree 5 N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hEq := Wave3GExactAuxDegree.exact N hN
    have hge3 : 3 ≤ Wave3GExactAuxDegree.degree N := by rw [hEq]; exact (ActualFieldDegree.rounding _).2.1
    have hdn : nGrp N + 2 = Wave3GExactAuxDegree.degree N := by unfold nGrp; omega
    rw [hdn, hEq]
    exact hMono (by linarith [Coppersmith.kappa_u_bounds.2]) N
  have hW : ∀ᶠ N in atTop, nWide (B column) N + 2 ≤ ActualFieldDegree.degree 5 N := by
    refine Eventually.of_forall fun N => ?_
    have hge3 : 3 ≤ ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N :=
      (ActualFieldDegree.rounding _).2.1
    have hdn : nWide (B column) N + 2 = ActualFieldDegree.degree (RetimedWideGeometryCm.degreeRate (B column)) N := by
      unfold nWide; omega
    rw [hdn]
    exact hMono (by unfold RetimedWideGeometryCm.degreeRate; linarith) N
  refine (BitYBackend.Rate.small (X := X) h1).mono ?_
  filter_upwards [hM, hG, hW] with N h1' h2' h3' _
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Elementary `Rate 0` coefficient multiplying `(args.length + 1)^2` for `BitPublicOrderClock.productRun`:
`(productRun A low args start).2 ≤ (args.length + 1)^2 * productQuadCoeff A dMax vMax bMax uMax`! -/
@[expose] def productQuadCoeff (A dMax vMax bMax uMax : ℕ) : ℕ :=
  let g := bMax + 2 * dMax * (vMax + 1)
  let B0 := uMax + g + 1
  let h0 := 128 * (A + 1) * (dMax + 2) * (vMax + 2) * (B0 + bMax + 1 + 2 * dMax * (vMax + 1) + 2)
  (dMax + 1) ^ 2 * (96 * (A + 1) * (B0 + 2) * (bMax + 3)) + (2 * dMax + 1) * h0 + (A + 1)

theorem productQuadCoeff_rate0 {X : ℕ → Type} {A dMax vMax bMax uMax : Cost X}
    (hA : Rate 0 A) (hd : Rate 0 dMax) (hv : Rate 0 vMax) (hb : Rate 0 bMax) (hu : Rate 0 uMax) :
    Rate 0 (fun N x => productQuadCoeff (A N x) (dMax N x) (vMax N x) (bMax N x) (uMax N x)) := by
  let c := Rate.c (X := X)
  have hg : Rate 0 (fun N x => bMax N x + 2 * dMax N x * (vMax N x + 1)) :=
    hb.add (((c 2).left hd).left (hv.add (c 1)))
  have hB0 : Rate 0 (fun N x => uMax N x + (bMax N x + 2 * dMax N x * (vMax N x + 1)) + 1) :=
    (hu.add hg).add (c 1)
  have hh0 : Rate 0 (fun N x =>
      128 * (A N x + 1) * (dMax N x + 2) * (vMax N x + 2) *
        ((uMax N x + (bMax N x + 2 * dMax N x * (vMax N x + 1)) + 1) + bMax N x + 1 +
          2 * dMax N x * (vMax N x + 1) + 2)) :=
    (((((c 128).left (hA.add (c 1))).left (hd.add (c 2))).left (hv.add (c 2))).left
      ((((hB0.add hb).add (c 1)).add (((c 2).left hd).left (hv.add (c 1)))).add (c 2)))
  unfold productQuadCoeff
  exact (((((hd.add (c 1)).pow 2).left ((((c 96).left (hA.add (c 1))).left (hB0.add (c 2))).left (hb.add (c 3)))).add
    ((((c 2).left hd).add (c 1)).left hh0)).add (hA.add (c 1)))

theorem productRun_quad_le (A : ℕ) (low : LiteralPublicOrder.Word) (pos : 0 < low.length)
    (args : List LiteralPublicOrder.Word) (start : LiteralPublicOrder.Word)
    (dMax vMax bMax uMax : ℕ)
    (hd : low.length ≤ dMax) (hv : (BitArchiveProductCost.mass low).size ≤ vMax)
    (hStartLen : start.length = low.length)
    (hStartMass : BitArchiveProductCost.mass start ≤ 2 ^ uMax)
    (hLeaves : ∀ w ∈ args, w.length ≤ low.length ∧ BitArchiveProductCost.mass w ≤ 2 ^ bMax) :
    (BitPublicOrderClock.productRun A low args start).2 ≤
      (args.length + 1) ^ 2 * productQuadCoeff A dMax vMax bMax uMax := by
  have h1Mass : (1 + BitArchiveProductCost.mass low).size ≤ vMax + 1 := by
    have hLt : 1 + BitArchiveProductCost.mass low < 2 ^ (vMax + 1) := by
      have h0 : BitArchiveProductCost.mass low < 2 ^ vMax :=
        (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) hv)
      rw [pow_succ']
      have hPos : 1 ≤ 2 ^ vMax := Nat.one_le_pow _ _ (by decide)
      omega
    exact Nat.size_le.mpr hLt
  let g := bMax + 2 * dMax * (vMax + 1)
  let B := uMax + args.length * g
  have hLim : uMax + args.length * (bMax + 2 * low.length * (1 + BitArchiveProductCost.mass low).size) ≤ B := by
    refine Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)) _
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) h1Mass
  have hPB := BitPublicOrderClock.product_bound A low pos args start bMax uMax B hStartLen hStartMass hLeaves hLim
  -- Bound `multiplyTicks ... (B + 1) ... ≤ (args.length + 1) * productQuadCoeff ...`
  have hBLe : B + 1 ≤ (args.length + 1) * (uMax + g + 1) := by
    dsimp only [B]; nlinarith
  have hB2Le : B + 1 + 2 ≤ (args.length + 1) * (uMax + g + 1 + 2) := by
    dsimp only [B]; nlinarith
  have hHorner : BitPublicOrderClock.hornerTicks A low.length (BitArchiveProductCost.mass low).size
      (B + 1 + (bMax + 1) + 2 * low.length * (1 + BitArchiveProductCost.mass low).size) ≤
      (args.length + 1) *
        (128 * (A + 1) * (dMax + 2) * (vMax + 2) *
          ((uMax + g + 1) + bMax + 1 + 2 * dMax * (vMax + 1) + 2)) := by
    unfold BitPublicOrderClock.hornerTicks
    have hArg : B + 1 + (bMax + 1) + 2 * low.length * (1 + BitArchiveProductCost.mass low).size + 2 ≤
        (args.length + 1) * ((uMax + g + 1) + bMax + 1 + 2 * dMax * (vMax + 1) + 2) := by
      have hT : 2 * low.length * (1 + BitArchiveProductCost.mass low).size ≤ 2 * dMax * (vMax + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) h1Mass
      have hRest : (bMax + 1) + 2 * dMax * (vMax + 1) + 2 ≤
          (args.length + 1) * (bMax + 1 + 2 * dMax * (vMax + 1) + 2) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos args.length)
      calc
        B + 1 + (bMax + 1) + 2 * low.length * (1 + BitArchiveProductCost.mass low).size + 2
            ≤ (B + 1) + ((bMax + 1) + 2 * dMax * (vMax + 1) + 2) := by omega
        _ ≤ (args.length + 1) * (uMax + g + 1) +
            (args.length + 1) * (bMax + 1 + 2 * dMax * (vMax + 1) + 2) := Nat.add_le_add hBLe hRest
        _ = (args.length + 1) * ((uMax + g + 1) + bMax + 1 + 2 * dMax * (vMax + 1) + 2) := by ring
    have hCoef : 128 * (A + 1) * (low.length + 2) * ((BitArchiveProductCost.mass low).size + 2) ≤
        128 * (A + 1) * (dMax + 2) * (vMax + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
    calc 128 * (A + 1) * (low.length + 2) * ((BitArchiveProductCost.mass low).size + 2) *
            (B + 1 + (bMax + 1) + 2 * low.length * (1 + BitArchiveProductCost.mass low).size + 2)
        ≤ (128 * (A + 1) * (dMax + 2) * (vMax + 2)) *
            ((args.length + 1) * ((uMax + g + 1) + bMax + 1 + 2 * dMax * (vMax + 1) + 2)) :=
          Nat.mul_le_mul hCoef hArg
      _ = (args.length + 1) *
            (128 * (A + 1) * (dMax + 2) * (vMax + 2) *
              ((uMax + g + 1) + bMax + 1 + 2 * dMax * (vMax + 1) + 2)) := by ring
  have hMulT : BitPublicOrderClock.multiplyTicks A low.length (BitArchiveProductCost.mass low).size
      (B + 1) (bMax + 1) (1 + BitArchiveProductCost.mass low).size + (A + 1) ≤
      (args.length + 1) * productQuadCoeff A dMax vMax bMax uMax := by
    unfold BitPublicOrderClock.multiplyTicks productQuadCoeff
    dsimp only [g] at hHorner hB2Le ⊢
    have hPart1 : (low.length + 1) ^ 2 * (96 * (A + 1) * (B + 1 + 2) * (bMax + 1 + 2)) ≤
        (args.length + 1) * ((dMax + 1) ^ 2 * (96 * (A + 1) * (uMax + g + 1 + 2) * (bMax + 3))) := by
      have hD2 : (low.length + 1) ^ 2 ≤ (dMax + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hMid : 96 * (A + 1) * (B + 1 + 2) ≤ (args.length + 1) * (96 * (A + 1) * (uMax + g + 1 + 2)) := by
        calc 96 * (A + 1) * (B + 1 + 2)
            ≤ 96 * (A + 1) * ((args.length + 1) * (uMax + g + 1 + 2)) := Nat.mul_le_mul_left _ hB2Le
          _ = (args.length + 1) * (96 * (A + 1) * (uMax + g + 1 + 2)) := by ring
      calc (low.length + 1) ^ 2 * (96 * (A + 1) * (B + 1 + 2) * (bMax + 1 + 2))
          ≤ (dMax + 1) ^ 2 * (((args.length + 1) * (96 * (A + 1) * (uMax + g + 1 + 2))) * (bMax + 3)) :=
            Nat.mul_le_mul hD2 (Nat.mul_le_mul hMid (by omega))
        _ = (args.length + 1) * ((dMax + 1) ^ 2 * (96 * (A + 1) * (uMax + g + 1 + 2) * (bMax + 3))) := by ring
    have hPart2 : (2 * low.length + 1) *
        BitPublicOrderClock.hornerTicks A low.length (BitArchiveProductCost.mass low).size
          (B + 1 + (bMax + 1) + 2 * low.length * (1 + BitArchiveProductCost.mass low).size) ≤
        (args.length + 1) * ((2 * dMax + 1) *
          (128 * (A + 1) * (dMax + 2) * (vMax + 2) *
            ((uMax + g + 1) + bMax + 1 + 2 * dMax * (vMax + 1) + 2))) := by
      calc (2 * low.length + 1) * _
          ≤ (2 * dMax + 1) * ((args.length + 1) * _) := Nat.mul_le_mul (by omega) hHorner
        _ = (args.length + 1) * ((2 * dMax + 1) * _) := by ring
    have hPart3 : A + 1 ≤ (args.length + 1) * (A + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    calc _ ≤ (args.length + 1) * _ + (args.length + 1) * _ + (args.length + 1) * (A + 1) :=
          Nat.add_le_add (Nat.add_le_add hPart1 hPart2) hPart3
      _ = (args.length + 1) * _ := by ring
  calc (BitPublicOrderClock.productRun A low args start).2
      ≤ (args.length + 1) * _ := hPB
    _ ≤ (args.length + 1) * ((args.length + 1) * productQuadCoeff A dMax vMax bMax uMax) :=
        Nat.mul_le_mul_left _ hMulT
    _ = (args.length + 1) ^ 2 * productQuadCoeff A dMax vMax bMax uMax := by ring

/-! ### Section S4.4. Master `stage4TotalStagesWorkCap_fits_publicBudget_eventual` (`ConcreteFibreReplayData.hBillFits`) -/

/-- Master 1-call theorem discharging `ConcreteFibreReplayData.hBillFits` for EVERY fibre member
from the `Rate` bounds of all Stage-1/2/3/4 work caps! -/
theorem stage4TotalStagesWorkCap_fits_publicBudget_eventual
    {target : ℝ} {g : ℕ} (room : Room target g)
    {X : ℕ → Type}
    (column privateRates : Parameters) (z margin : ℚ) (kClock : ℕ)
    (zp : 0 < (z : ℝ)) (zSmall : (z : ℝ) ≤ 1 / 4000)
    (mp : 0 < (margin : ℝ)) (mr : (margin : ℝ) ≤ room.reserve)
    (genEq : gen kClock = g)
    (colEq : value column.base = room.common)
    (privateSlack : value privateRates.slack = z)
    (marginBase : (value column.base : ℝ) < value privateRates.base)
    (hclock : 2 * (value privateRates.base : ℝ) + (z : ℝ) < coefficient kClock)
    (hBprivPos : 0 < (B privateRates : ℝ))
    (h158 : (15 / 8 : ℝ) ≤ 2 * (B privateRates : ℝ) + (z : ℝ) / 2)
    (M receiptsLen wFirst wGrouped wPrelude wMainCap wRecCap wPrepCap
      wWideVal wScan1Val wMirVal wInstVal wNarVal wScan2Val
      srcFirstMixBound copyCap drvCap : Cost X)
    (hM : Rate 0 M)
    (hRcp : Rate (B privateRates) receiptsLen)
    (hFirst : Rate (15 / 8) wFirst)
    (hGrouped : Rate (15 / 8) wGrouped)
    (hPrelude : Rate (15 / 8) wPrelude)
    (hMain : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wMainCap)
    (hRec : Rate (B privateRates) wRecCap)
    (hPrep : Rate (B privateRates) wPrepCap)
    (hWide : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wWideVal)
    (hScan1 : Rate (B privateRates) wScan1Val)
    (hMir : Rate (B privateRates) wMirVal)
    (hInst : Rate (B privateRates) wInstVal)
    (hNar : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) wNarVal)
    (hScan2 : Rate (B privateRates) wScan2Val)
    (hMix : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) srcFirstMixBound)
    (hCopy : Rate (B privateRates) copyCap)
    (hDrv : Rate (2 * (B privateRates : ℝ) + (z : ℝ) / 2) drvCap) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      Wave3GConcreteRunsFromLandingCm.landingBill N
        (Wave3GConcretePrivMaxRateCm.sourceEnvelope kClock N)
        (Wave3GConcretePrivMaxRateCm.privEnvelope column privateRates margin kClock N)
        (stage4TotalStagesWorkCap (M N x) (receiptsLen N x)
          (wFirst N x) (wGrouped N x) (wPrelude N x)
          (wMainCap N x) (wRecCap N x) (wPrepCap N x)
          (wWideVal N x) (wScan1Val N x) (wMirVal N x) (wInstVal N x) (wNarVal N x) (wScan2Val N x)
          (srcFirstMixBound N x) (copyCap N x + 1 + drvCap N x)) ≤
        publicBudget kClock N := by
  let a : ℝ := 2 * (B privateRates : ℝ) + (z : ℝ) / 2
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have hba : (B privateRates : ℝ) ≤ a := by dsimp only [a]; linarith
  let c := Rate.c (X := X)
  have hScanFee : Rate (B privateRates) (fun N x => stage2ScanFeeCap (M N x) (receiptsLen N x)) := by
    unfold stage2ScanFeeCap
    have hW := Walk.price_rate MainFactorPickCm.program hM hRcp
    exact (hW.add ((c 4).left (hRcp.right (hM.add (c 1))))).add ((c 20).widen hBprivPos.le) |>.mono
      (Eventually.of_forall fun _ _ => by dsimp only; omega)
  have hTotal : Rate a (fun N x =>
      stage4TotalStagesWorkCap (M N x) (receiptsLen N x)
        (wFirst N x) (wGrouped N x) (wPrelude N x)
        (wMainCap N x) (wRecCap N x) (wPrepCap N x)
        (wWideVal N x) (wScan1Val N x) (wMirVal N x) (wInstVal N x) (wNarVal N x) (wScan2Val N x)
        (srcFirstMixBound N x) (copyCap N x + 1 + drvCap N x)) := by
    have hS1 : Rate a (fun N x => wFirst N x + wGrouped N x + wPrelude N x) :=
      ((hFirst.widen h158).add (hGrouped.widen h158)).add (hPrelude.widen h158)
    have hS2 : Rate a (fun N x => wMainCap N x + wRecCap N x + stage2ScanFeeCap (M N x) (receiptsLen N x) + wPrepCap N x) :=
      ((hMain.add (hRec.widen hba)).add (hScanFee.widen hba)).add (hPrep.widen hba)
    have hS3 : Rate a (fun N x => wWideVal N x + wScan1Val N x + wMirVal N x + wInstVal N x + wNarVal N x + wScan2Val N x) :=
      ((((hWide.add (hScan1.widen hba)).add (hMir.widen hba)).add (hInst.widen hba)).add hNar).add (hScan2.widen hba)
    have hS4 : Rate a (fun N x => srcFirstMixBound N x + (copyCap N x + 1 + drvCap N x)) :=
      hMix.add (((hCopy.widen hba).add ((c 1).widen ha)).add hDrv)
    exact (((hS1.add hS2).add hS3).add hS4).add ((c 60).widen ha) |>.mono
      (Eventually.of_forall fun N x => by
        unfold stage4TotalStagesWorkCap
        dsimp only
        have hNil : (TreeIO.tape T.nil).length ≤ 4 := by decide
        omega)
  exact landingBill_total_fits_publicBudget_eventual room column privateRates z margin kClock
    zp zSmall mp mr genEq colEq privateSlack marginBase hclock _ hTotal

set_option maxHeartbeats 16000000 in
/-- Scaling homogeneity for `BitPublicFieldReserve.answerCeiling`: for any `1 ≤ k`, `g`, and `tMax`
with `(heightLimit low (k * g)).size ≤ tMax`,
`answerCeiling A N low (k * g) (k * g) ≤ k^2 * (tMax + 1) * answerCeiling A N low g g`!
Allows bounding `∑_q answerCeiling q` at `Rate (2 * b)` directly via `BitYBackend.Room.answer` at `Rate 0`! -/
theorem answerCeiling_scale_sq (A N : ℕ) (low : LiteralPublicOrder.Word) (k g tMax : ℕ)
    (hk : 1 ≤ k) (ht : (BitPublicFieldReserve.heightLimit low (k * g)).size ≤ tMax) :
    BitPublicFieldReserve.answerCeiling A N low (k * g) (k * g) ≤
      k ^ 2 * (tMax + 1) * BitPublicFieldReserve.answerCeiling A N low g g := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk2Pos : 1 ≤ k ^ 2 := by nlinarith
  have hkt : 1 ≤ tMax + 1 := Nat.succ_pos _
  have hLinK : ∀ a b c : ℕ, a ≤ k * b → a + c ≤ k * (b + c) := fun a b c hab => by
    rw [Nat.mul_add]; exact Nat.add_le_add hab (Nat.le_mul_of_pos_left c hk)
  have hLinK2 : ∀ a b c : ℕ, a ≤ k ^ 2 * b → a + c ≤ k ^ 2 * (b + c) := fun a b c hab => by
    rw [Nat.mul_add]; exact Nat.add_le_add hab (Nat.le_mul_of_pos_left c hk2Pos)
  have hMulSc : ∀ (d v L u₁ w₁ u₂ w₂ : ℕ), u₁ ≤ k * u₂ → w₁ ≤ k * w₂ →
      BitPublicOrderClock.multiplyTicks A d v u₁ w₁ L ≤
        k ^ 2 * BitPublicOrderClock.multiplyTicks A d v u₂ w₂ L := by
    intro d v L u₁ w₁ u₂ w₂ hu hw
    unfold BitPublicOrderClock.multiplyTicks BitPublicOrderClock.hornerTicks
    have h1 : (u₁ + 2) * (w₁ + 2) ≤ k ^ 2 * ((u₂ + 2) * (w₂ + 2)) := by
      have ha : u₁ + 2 ≤ k * (u₂ + 2) := hLinK u₁ u₂ 2 hu
      have hb : w₁ + 2 ≤ k * (w₂ + 2) := hLinK w₁ w₂ 2 hw
      calc (u₁ + 2) * (w₁ + 2) ≤ (k * (u₂ + 2)) * (k * (w₂ + 2)) := Nat.mul_le_mul ha hb
        _ = k ^ 2 * ((u₂ + 2) * (w₂ + 2)) := by ring
    have h2 : u₁ + w₁ + 2 * d * L + 2 ≤ k ^ 2 * (u₂ + w₂ + 2 * d * L + 2) := by
      have hu2 : u₁ ≤ k ^ 2 * u₂ := hu.trans (Nat.mul_le_mul_right _ hk2)
      have hw2 : w₁ ≤ k ^ 2 * w₂ := hw.trans (Nat.mul_le_mul_right _ hk2)
      have hRest : 2 * d * L + 2 ≤ k ^ 2 * (2 * d * L + 2) := Nat.le_mul_of_pos_left _ hk2Pos
      calc u₁ + w₁ + 2 * d * L + 2 = u₁ + w₁ + (2 * d * L + 2) := by omega
        _ ≤ k ^ 2 * u₂ + k ^ 2 * w₂ + k ^ 2 * (2 * d * L + 2) := Nat.add_le_add (Nat.add_le_add hu2 hw2) hRest
        _ = k ^ 2 * (u₂ + w₂ + 2 * d * L + 2) := by ring
    have hP1 : (d + 1) ^ 2 * (96 * (A + 1) * (u₁ + 2) * (w₁ + 2)) ≤
        k ^ 2 * ((d + 1) ^ 2 * (96 * (A + 1) * (u₂ + 2) * (w₂ + 2))) := by
      have : (d + 1) ^ 2 * (96 * (A + 1) * (u₁ + 2) * (w₁ + 2)) =
          ((d + 1) ^ 2 * (96 * (A + 1))) * ((u₁ + 2) * (w₁ + 2)) := by ring
      rw [this]
      calc _ ≤ ((d + 1) ^ 2 * (96 * (A + 1))) * (k ^ 2 * ((u₂ + 2) * (w₂ + 2))) := Nat.mul_le_mul_left _ h1
        _ = k ^ 2 * ((d + 1) ^ 2 * (96 * (A + 1) * (u₂ + 2) * (w₂ + 2))) := by ring
    have hP2 : (2 * d + 1) * (128 * (A + 1) * (d + 2) * (v + 2) * (u₁ + w₁ + 2 * d * L + 2)) ≤
        k ^ 2 * ((2 * d + 1) * (128 * (A + 1) * (d + 2) * (v + 2) * (u₂ + w₂ + 2 * d * L + 2))) := by
      have : (2 * d + 1) * (128 * (A + 1) * (d + 2) * (v + 2) * (u₁ + w₁ + 2 * d * L + 2)) =
          ((2 * d + 1) * (128 * (A + 1) * (d + 2) * (v + 2))) * (u₁ + w₁ + 2 * d * L + 2) := by ring
      rw [this]
      calc _ ≤ _ * (k ^ 2 * (u₂ + w₂ + 2 * d * L + 2)) := Nat.mul_le_mul_left _ h2
        _ = k ^ 2 * ((2 * d + 1) * (128 * (A + 1) * (d + 2) * (v + 2) * (u₂ + w₂ + 2 * d * L + 2))) := by ring
    exact (Nat.add_le_add hP1 hP2).trans_eq (Nat.mul_add _ _ _).symm
  have hMapSc : ∀ (d u₁ v₁ u₂ v₂ : ℕ), u₁ ≤ k * u₂ → v₁ ≤ k * v₂ →
      BitPublicLiftPrice.mapPrice A d u₁ v₁ ≤ k ^ 2 * BitPublicLiftPrice.mapPrice A d u₂ v₂ := by
    intro d u₁ v₁ u₂ v₂ hu hv
    unfold BitPublicLiftPrice.mapPrice
    have hSq : (u₁ + v₁ + 1) ^ 2 ≤ k ^ 2 * (u₂ + v₂ + 1) ^ 2 := by
      have h1 : u₁ + v₁ + 1 ≤ k * (u₂ + v₂ + 1) := by
        have := Nat.add_le_add (Nat.add_le_add hu hv) (Nat.le_mul_of_pos_left 1 hk)
        linarith
      calc (u₁ + v₁ + 1) ^ 2 ≤ (k * (u₂ + v₂ + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = k ^ 2 * (u₂ + v₂ + 1) ^ 2 := by ring
    have hP1 : A + 1 ≤ k ^ 2 * (A + 1) := Nat.le_mul_of_pos_left _ hk2Pos
    have hP2 : d * (16 * (A + 1) * (u₁ + v₁ + 1) ^ 2) ≤ k ^ 2 * (d * (16 * (A + 1) * (u₂ + v₂ + 1) ^ 2)) := by
      calc d * (16 * (A + 1) * (u₁ + v₁ + 1) ^ 2)
          ≤ d * (16 * (A + 1) * (k ^ 2 * (u₂ + v₂ + 1) ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSq)
        _ = k ^ 2 * (d * (16 * (A + 1) * (u₂ + v₂ + 1) ^ 2)) := by ring
    exact (Nat.add_le_add hP1 hP2).trans_eq (Nat.mul_add _ _ _).symm
  have hLinSc : ∀ (d w₁ w₂ : ℕ), w₁ ≤ k * w₂ →
      BitPublicLiftPrice.addPrice A d w₁ ≤ k ^ 2 * BitPublicLiftPrice.addPrice A d w₂ ∧
      BitPublicLiftPrice.scalePrice A d w₁ ≤ k ^ 2 * BitPublicLiftPrice.scalePrice A d w₂ ∧
      BitPublicLiftPrice.subPrice A d w₁ ≤ k ^ 2 * BitPublicLiftPrice.subPrice A d w₂ := by
    intro d w₁ w₂ hw
    unfold BitPublicLiftPrice.subPrice BitPublicLiftPrice.scalePrice BitPublicLiftPrice.addPrice BitPublicLiftPrice.linearPrice
    have hA : 2 * w₁ + 3 ≤ k ^ 2 * (2 * w₂ + 3) := hLinK2 (2 * w₁) (2 * w₂) 3 (by nlinarith)
    have hS : 4 * (w₁ + 2) ≤ k ^ 2 * (4 * (w₂ + 2)) := by nlinarith
    have h1 : (d + 1) * (16 * (A + 1) * (2 * w₁ + 3)) ≤ k ^ 2 * ((d + 1) * (16 * (A + 1) * (2 * w₂ + 3))) := by
      calc _ ≤ (d + 1) * (16 * (A + 1) * (k ^ 2 * (2 * w₂ + 3))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)
        _ = _ := by ring
    have h2 : (d + 1) * (16 * (A + 1) * (4 * (w₁ + 2))) ≤ k ^ 2 * ((d + 1) * (16 * (A + 1) * (4 * (w₂ + 2)))) := by
      calc _ ≤ (d + 1) * (16 * (A + 1) * (k ^ 2 * (4 * (w₂ + 2)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS)
        _ = _ := by ring
    exact ⟨h1, h2, (Nat.add_le_add h2 h1).trans_eq (Nat.mul_add _ _ _).symm⟩
  have hEvalSc : ∀ (d w₁ w₂ : ℕ), w₁ ≤ k * w₂ →
      BitPublicFieldPrice.evaluationPrice A N d w₁ ≤ k ^ 2 * BitPublicFieldPrice.evaluationPrice A N d w₂ := by
    intro d w₁ w₂ hw
    unfold BitPublicFieldPrice.evaluationPrice
    have hSq : (w₁ + N.size + 3) ^ 2 ≤ k ^ 2 * (w₂ + N.size + 3) ^ 2 := by
      have h1 : w₁ + N.size + 3 ≤ k * (w₂ + N.size + 3) := by
        have := hLinK w₁ w₂ (N.size + 3) hw; omega
      calc (w₁ + N.size + 3) ^ 2 ≤ (k * (w₂ + N.size + 3)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = k ^ 2 * (w₂ + N.size + 3) ^ 2 := by ring
    have hP1 : A + 1 ≤ k ^ 2 * (A + 1) := Nat.le_mul_of_pos_left _ hk2Pos
    have hP2 : d * (16 * (A + 1) * (w₁ + N.size + 3) ^ 2 + BitPublicModularClock.unitTicks A N) ≤
        k ^ 2 * (d * (16 * (A + 1) * (w₂ + N.size + 3) ^ 2 + BitPublicModularClock.unitTicks A N)) := by
      have hIn : 16 * (A + 1) * (w₁ + N.size + 3) ^ 2 + BitPublicModularClock.unitTicks A N ≤
          k ^ 2 * (16 * (A + 1) * (w₂ + N.size + 3) ^ 2 + BitPublicModularClock.unitTicks A N) := by
        refine (Nat.add_le_add ?_ (Nat.le_mul_of_pos_left _ hk2Pos)).trans_eq (Nat.mul_add _ _ _).symm
        calc _ ≤ 16 * (A + 1) * (k ^ 2 * (w₂ + N.size + 3) ^ 2) := Nat.mul_le_mul_left _ hSq
          _ = _ := by ring
      calc _ ≤ d * (k ^ 2 * (16 * (A + 1) * (w₂ + N.size + 3) ^ 2 + BitPublicModularClock.unitTicks A N)) :=
            Nat.mul_le_mul_left _ hIn
        _ = _ := by ring
    exact (Nat.add_le_add hP1 hP2).trans_eq (Nat.mul_add _ _ _).symm
  have hH : BitPublicFieldReserve.heightLimit low (k * g) ≤ k * BitPublicFieldReserve.heightLimit low g := by
    unfold BitPublicFieldReserve.heightLimit
    have h1 := hLinK (k * g) g
      (low.length.size + low.length * ((1 + BitArchiveProductCost.mass low).size + (1 + (1 + BitArchiveProductCost.mass low)).size) + 6)
      le_rfl
    calc low.length.size + k * g +
            low.length * ((1 + BitArchiveProductCost.mass low).size + (1 + (1 + BitArchiveProductCost.mass low)).size) + 6
        = k * g + (low.length.size +
            low.length * ((1 + BitArchiveProductCost.mass low).size + (1 + (1 + BitArchiveProductCost.mass low)).size) + 6) := by omega
      _ ≤ k * (g + (low.length.size +
            low.length * ((1 + BitArchiveProductCost.mass low).size + (1 + (1 + BitArchiveProductCost.mass low)).size) + 6)) := h1
      _ = k * (low.length.size + g +
            low.length * ((1 + BitArchiveProductCost.mass low).size + (1 + (1 + BitArchiveProductCost.mass low)).size) + 6) := by ring
  have hU : BitPublicFieldReserve.seedLimit low (k * g) ≤ k * BitPublicFieldReserve.seedLimit low g := by
    unfold BitPublicFieldReserve.seedLimit BitPublicFieldReserve.targetLimit
    refine max_le (by nlinarith [le_max_left 2 (max low.length.size (2 * BitPublicRootPrice.derivativeWidth low + 2 * BitPublicSeedPrice.shiftWidth low + g))])
      (max_le (by nlinarith [le_max_left low.length.size (2 * BitPublicRootPrice.derivativeWidth low + 2 * BitPublicSeedPrice.shiftWidth low + g),
          le_max_right 2 (max low.length.size (2 * BitPublicRootPrice.derivativeWidth low + 2 * BitPublicSeedPrice.shiftWidth low + g))])
        (by nlinarith [le_max_right low.length.size (2 * BitPublicRootPrice.derivativeWidth low + 2 * BitPublicSeedPrice.shiftWidth low + g),
          le_max_right 2 (max low.length.size (2 * BitPublicRootPrice.derivativeWidth low + 2 * BitPublicSeedPrice.shiftWidth low + g))]))
  have hW : BitPublicFieldReserve.liftLimit low (k * g) ≤ k * BitPublicFieldReserve.liftLimit low g := by
    unfold BitPublicFieldReserve.liftLimit
    refine max_le ?_ ?_
    · have h1 := le_max_left (low.length.size + 2 * BitPublicFieldReserve.heightLimit low g + 2)
        (2 * BitPublicFieldReserve.seedLimit low g + BitPublicSeedPrice.shiftWidth low + 2)
      nlinarith
    · have h2 := le_max_right (low.length.size + 2 * BitPublicFieldReserve.heightLimit low g + 2)
        (2 * BitPublicFieldReserve.seedLimit low g + BitPublicSeedPrice.shiftWidth low + 2)
      nlinarith
  have hTarg : BitPublicFieldReserve.targetCeiling A low (k * g) ≤
      k ^ 2 * BitPublicFieldReserve.targetCeiling A low g := by
    unfold BitPublicFieldReserve.targetCeiling
    have h1 : BitPublicOrderClock.multiplyTicks A low.length (BitArchiveProductCost.mass low).size
        (BitPublicRootPrice.derivativeWidth low) (BitPublicRootPrice.derivativeWidth low) (1 + BitArchiveProductCost.mass low).size ≤
        k ^ 2 * _ := Nat.le_mul_of_pos_left _ hk2Pos
    have h2 := hMulSc low.length (BitArchiveProductCost.mass low).size (1 + BitArchiveProductCost.mass low).size
      (2 * BitPublicRootPrice.derivativeWidth low + BitPublicSeedPrice.shiftWidth low) (k * g)
      (2 * BitPublicRootPrice.derivativeWidth low + BitPublicSeedPrice.shiftWidth low) g
      (Nat.le_mul_of_pos_left _ hk) le_rfl
    have h3 : 32 * (A + 1) * (low.length + 1) ^ 2 * ((BitArchiveProductCost.mass low).size + 1) * (low.length.size + 1) ≤
        k ^ 2 * _ := Nat.le_mul_of_pos_left _ hk2Pos
    exact (Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans_eq (by ring)
  have hStep : BitPublicLiftPrice.stepPrice A low (BitPublicFieldReserve.liftLimit low (k * g)) ≤
      k ^ 2 * BitPublicLiftPrice.stepPrice A low (BitPublicFieldReserve.liftLimit low g) := by
    have hInt : BitPublicLiftPrice.intermediateWidth low (BitPublicFieldReserve.liftLimit low (k * g)) ≤
        k * BitPublicLiftPrice.intermediateWidth low (BitPublicFieldReserve.liftLimit low g) := by
      unfold BitPublicLiftPrice.intermediateWidth
      have h1 := hLinK (5 * BitPublicFieldReserve.liftLimit low (k * g)) (5 * BitPublicFieldReserve.liftLimit low g)
        (4 * (2 * low.length * (1 + BitArchiveProductCost.mass low).size + 1) + 7) (by nlinarith)
      linarith
    unfold BitPublicLiftPrice.stepPrice
    have h1 := hMulSc low.length (BitArchiveProductCost.mass low).size (1 + BitArchiveProductCost.mass low).size _ _ _ _ hInt hInt
    have hL := hLinSc low.length _ _ hInt
    have hSq : (BitPublicFieldReserve.liftLimit low (k * g) + 2) ^ 2 ≤
        k ^ 2 * (BitPublicFieldReserve.liftLimit low g + 2) ^ 2 := by
      have : BitPublicFieldReserve.liftLimit low (k * g) + 2 ≤ k * (BitPublicFieldReserve.liftLimit low g + 2) := by nlinarith
      calc _ ≤ (k * (BitPublicFieldReserve.liftLimit low g + 2)) ^ 2 := Nat.pow_le_pow_left this 2
        _ = _ := by ring
    have hMap := hMapSc low.length
      (BitPublicLiftPrice.intermediateWidth low (BitPublicFieldReserve.liftLimit low (k * g)) + 1)
      (2 * BitPublicFieldReserve.liftLimit low (k * g) + 1)
      (BitPublicLiftPrice.intermediateWidth low (BitPublicFieldReserve.liftLimit low g) + 1)
      (2 * BitPublicFieldReserve.liftLimit low g + 1)
      (hLinK _ _ 1 hInt)
      (hLinK (2 * BitPublicFieldReserve.liftLimit low (k * g)) (2 * BitPublicFieldReserve.liftLimit low g) 1 (by nlinarith))
    have h5 : 16 * (A + 1) * (BitPublicFieldReserve.liftLimit low (k * g) + 2) ^ 2 ≤
        k ^ 2 * (16 * (A + 1) * (BitPublicFieldReserve.liftLimit low g + 2) ^ 2) := by
      calc _ ≤ 16 * (A + 1) * (k ^ 2 * (BitPublicFieldReserve.liftLimit low g + 2) ^ 2) := Nat.mul_le_mul_left _ hSq
        _ = _ := by ring
    have h6 : 16 * (A + 1) * (low.length + 1) ≤ k ^ 2 * (16 * (A + 1) * (low.length + 1)) :=
      Nat.le_mul_of_pos_left _ hk2Pos
    nlinarith [h1, hL.1, hL.2.1, hL.2.2, h5, hMap, h6]
  have hSeed : BitPublicBranchPrice.seedPrice A low
        (BitPublicFieldReserve.seedLimit low (k * g))
        (BitPublicFieldReserve.liftLimit low (k * g))
        (BitPublicFieldReserve.heightLimit low (k * g)).size ≤
      k ^ 2 * (tMax + 1) * BitPublicBranchPrice.seedPrice A low
        (BitPublicFieldReserve.seedLimit low g)
        (BitPublicFieldReserve.liftLimit low g)
        (BitPublicFieldReserve.heightLimit low g).size := by
    have hHszPos : 1 ≤ (BitPublicFieldReserve.heightLimit low g).size := by
      have h6 : 0 < BitPublicFieldReserve.heightLimit low g := by unfold BitPublicFieldReserve.heightLimit; omega
      exact Nat.size_pos.mpr h6
    have hChk : BitPublicSeedPrice.checkPrice A low (BitPublicFieldReserve.seedLimit low (k * g)) ≤
        k ^ 2 * BitPublicSeedPrice.checkPrice A low (BitPublicFieldReserve.seedLimit low g) := by
      have hCW : BitPublicSeedPrice.checkWidth low (BitPublicFieldReserve.seedLimit low (k * g)) ≤
          k * BitPublicSeedPrice.checkWidth low (BitPublicFieldReserve.seedLimit low g) := by
        unfold BitPublicSeedPrice.checkWidth; nlinarith
      unfold BitPublicSeedPrice.checkPrice
      have h1 := hMulSc low.length (BitArchiveProductCost.mass low).size (1 + BitArchiveProductCost.mass low).size _ _ _ _ hCW hCW
      have hL := hLinSc low.length _ _ hCW
      have hM := hMapSc low.length
        (BitPublicSeedPrice.checkWidth low (BitPublicFieldReserve.seedLimit low (k * g)) + 1) 4
        (BitPublicSeedPrice.checkWidth low (BitPublicFieldReserve.seedLimit low g) + 1) 4
        (hLinK _ _ 1 hCW)
        (Nat.le_mul_of_pos_left 4 hk)
      have h4 : 16 * (A + 1) * (low.length + 1) ≤ k ^ 2 * (16 * (A + 1) * (low.length + 1)) :=
        Nat.le_mul_of_pos_left _ hk2Pos
      nlinarith [h1, hL.2.2, hM, h4]
    have hBrW : BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low (k * g)) ≤
        k * BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low g) := by
      unfold BitPublicBranchPrice.branchWidth; nlinarith
    have hBr : BitPublicBranchPrice.branchPrice A low
          (BitPublicFieldReserve.liftLimit low (k * g))
          (BitPublicFieldReserve.heightLimit low (k * g)).size ≤
        k ^ 2 * (tMax + 1) * BitPublicBranchPrice.branchPrice A low
          (BitPublicFieldReserve.liftLimit low g)
          (BitPublicFieldReserve.heightLimit low g).size := by
      unfold BitPublicBranchPrice.branchPrice
      have h1 := hMulSc low.length (BitArchiveProductCost.mass low).size (1 + BitArchiveProductCost.mass low).size _ _ _ _ hW hW
      have h2 := hLinSc low.length _ _ hW
      have h3 := hMapSc low.length
        (BitPublicFieldReserve.liftLimit low (k * g) + 1) 4
        (BitPublicFieldReserve.liftLimit low g + 1) 4
        (hLinK _ _ 1 hW)
        (Nat.le_mul_of_pos_left 4 hk)
      have h4 : (BitPublicFieldReserve.heightLimit low (k * g)).size *
          (BitPublicLiftPrice.stepPrice A low (BitPublicFieldReserve.liftLimit low (k * g)) + (A + 1)) ≤
          k ^ 2 * (tMax + 1) * ((BitPublicFieldReserve.heightLimit low g).size *
            (BitPublicLiftPrice.stepPrice A low (BitPublicFieldReserve.liftLimit low g) + (A + 1))) := by
        have hTLe : (BitPublicFieldReserve.heightLimit low (k * g)).size ≤
            (tMax + 1) * (BitPublicFieldReserve.heightLimit low g).size := by nlinarith
        have hSLe : BitPublicLiftPrice.stepPrice A low (BitPublicFieldReserve.liftLimit low (k * g)) + (A + 1) ≤
            k ^ 2 * (BitPublicLiftPrice.stepPrice A low (BitPublicFieldReserve.liftLimit low g) + (A + 1)) := by
          have : A + 1 ≤ k ^ 2 * (A + 1) := Nat.le_mul_of_pos_left _ hk2Pos
          rw [Nat.mul_add]; exact Nat.add_le_add hStep this
        calc _ ≤ ((tMax + 1) * (BitPublicFieldReserve.heightLimit low g).size) *
              (k ^ 2 * (BitPublicLiftPrice.stepPrice A low (BitPublicFieldReserve.liftLimit low g) + (A + 1))) :=
              Nat.mul_le_mul hTLe hSLe
          _ = _ := by ring
      have h5 := hMapSc low.length
        (BitPublicFieldReserve.liftLimit low (k * g) + 1)
        (BitPublicFieldReserve.liftLimit low (k * g) + 1)
        (BitPublicFieldReserve.liftLimit low g + 1)
        (BitPublicFieldReserve.liftLimit low g + 1)
        (hLinK _ _ 1 hW) (hLinK _ _ 1 hW)
      have h6 := hLinSc low.length _ _ hBrW
      have hA1 : A + 1 ≤ k ^ 2 * (tMax + 1) * (A + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      have hKtMul : ∀ x y : ℕ, x ≤ k ^ 2 * y → x ≤ k ^ 2 * (tMax + 1) * y := fun x y hxy =>
        hxy.trans (by nlinarith)
      have h1' := hKtMul _ _ h1
      have h2' := hKtMul _ _ h2.2.2
      have h3' := hKtMul _ _ h3
      have h5' := hKtMul _ _ h5
      have h6s' := hKtMul _ _ h6.2.1
      have h6a' := hKtMul _ _ h6.1
      nlinarith
    have hM2 := hMulSc low.length (BitArchiveProductCost.mass low).size (1 + BitArchiveProductCost.mass low).size _ _ _ _ hBrW hBrW
    have hCmp : BitPublicBranchPrice.comparisonPrice A low.length
          (2 * BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low (k * g)) + BitPublicSeedPrice.shiftWidth low)
          (BitPublicFieldReserve.seedLimit low (k * g)) ≤
        k ^ 2 * BitPublicBranchPrice.comparisonPrice A low.length
          (2 * BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low g) + BitPublicSeedPrice.shiftWidth low)
          (BitPublicFieldReserve.seedLimit low g) := by
      unfold BitPublicBranchPrice.comparisonPrice
      have hIn : (2 * BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low (k * g)) +
            BitPublicSeedPrice.shiftWidth low) + BitPublicFieldReserve.seedLimit low (k * g) + 3 ≤
          k ^ 2 * ((2 * BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low g) +
            BitPublicSeedPrice.shiftWidth low) + BitPublicFieldReserve.seedLimit low g + 3) := by nlinarith
      have hP1 : A + 1 ≤ k ^ 2 * (A + 1) := Nat.le_mul_of_pos_left _ hk2Pos
      have hP2 : low.length * (16 * (A + 1) *
            ((2 * BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low (k * g)) +
              BitPublicSeedPrice.shiftWidth low) + BitPublicFieldReserve.seedLimit low (k * g) + 3)) ≤
          k ^ 2 * (low.length * (16 * (A + 1) *
            ((2 * BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low g) +
              BitPublicSeedPrice.shiftWidth low) + BitPublicFieldReserve.seedLimit low g + 3))) := by
        calc _ ≤ low.length * (16 * (A + 1) *
              (k ^ 2 * ((2 * BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low g) +
                BitPublicSeedPrice.shiftWidth low) + BitPublicFieldReserve.seedLimit low g + 3))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hIn)
          _ = _ := by ring
      exact (Nat.add_le_add hP1 hP2).trans_eq (by ring)
    unfold BitPublicBranchPrice.seedPrice
    have hKtMul : ∀ x y : ℕ, x ≤ k ^ 2 * y → x ≤ k ^ 2 * (tMax + 1) * y := fun x y hxy =>
      hxy.trans (by nlinarith)
    have hChk' := hKtMul _ _ hChk
    have hM2' := hKtMul _ _ hM2
    have hCmp' := hKtMul _ _ hCmp
    have hA1 : A + 1 ≤ k ^ 2 * (tMax + 1) * (A + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    nlinarith
  have hRoot : BitPublicFieldReserve.rootCeiling A low (k * g) ≤
      k ^ 2 * (tMax + 1) * BitPublicFieldReserve.rootCeiling A low g := by
    unfold BitPublicFieldReserve.rootCeiling
    have hTarg' : BitPublicFieldReserve.targetCeiling A low (k * g) ≤
        k ^ 2 * (tMax + 1) * BitPublicFieldReserve.targetCeiling A low g := hTarg.trans (by nlinarith)
    have hPow : (BitPublicFieldReserve.heightLimit low (k * g) + 1) ^ 2 ≤
        k ^ 2 * (BitPublicFieldReserve.heightLimit low g + 1) ^ 2 := by
      have : BitPublicFieldReserve.heightLimit low (k * g) + 1 ≤ k * (BitPublicFieldReserve.heightLimit low g + 1) := by nlinarith
      calc _ ≤ (k * (BitPublicFieldReserve.heightLimit low g + 1)) ^ 2 := Nat.pow_le_pow_left this 2
        _ = _ := by ring
    have hMid : (2 ^ low.length + 1) ^ 3 * (BitPublicBranchPrice.seedPrice A low
          (BitPublicFieldReserve.seedLimit low (k * g)) (BitPublicFieldReserve.liftLimit low (k * g))
          (BitPublicFieldReserve.heightLimit low (k * g)).size + 32 * (A + 1) * (low.length + 1) ^ 2) ≤
        k ^ 2 * (tMax + 1) * ((2 ^ low.length + 1) ^ 3 * (BitPublicBranchPrice.seedPrice A low
          (BitPublicFieldReserve.seedLimit low g) (BitPublicFieldReserve.liftLimit low g)
          (BitPublicFieldReserve.heightLimit low g).size + 32 * (A + 1) * (low.length + 1) ^ 2)) := by
      have hIn : BitPublicBranchPrice.seedPrice A low
            (BitPublicFieldReserve.seedLimit low (k * g)) (BitPublicFieldReserve.liftLimit low (k * g))
            (BitPublicFieldReserve.heightLimit low (k * g)).size + 32 * (A + 1) * (low.length + 1) ^ 2 ≤
          k ^ 2 * (tMax + 1) * (BitPublicBranchPrice.seedPrice A low
            (BitPublicFieldReserve.seedLimit low g) (BitPublicFieldReserve.liftLimit low g)
            (BitPublicFieldReserve.heightLimit low g).size + 32 * (A + 1) * (low.length + 1) ^ 2) :=
        (Nat.add_le_add hSeed (Nat.le_mul_of_pos_left _ (by positivity))).trans_eq (Nat.mul_add _ _ _).symm
      calc _ ≤ (2 ^ low.length + 1) ^ 3 * (k ^ 2 * (tMax + 1) * (BitPublicBranchPrice.seedPrice A low
              (BitPublicFieldReserve.seedLimit low g) (BitPublicFieldReserve.liftLimit low g)
              (BitPublicFieldReserve.heightLimit low g).size + 32 * (A + 1) * (low.length + 1) ^ 2)) :=
            Nat.mul_le_mul_left _ hIn
        _ = _ := by ring
    have hEnd : 128 * (A + 1) * (low.length + 1) ^ 3 * (BitPublicFieldReserve.heightLimit low (k * g) + 1) ^ 2 ≤
        k ^ 2 * (tMax + 1) * (128 * (A + 1) * (low.length + 1) ^ 3 * (BitPublicFieldReserve.heightLimit low g + 1) ^ 2) := by
      calc _ ≤ 128 * (A + 1) * (low.length + 1) ^ 3 * (k ^ 2 * (BitPublicFieldReserve.heightLimit low g + 1) ^ 2) :=
            Nat.mul_le_mul_left _ hPow
        _ = k ^ 2 * (1 * (128 * (A + 1) * (low.length + 1) ^ 3 * (BitPublicFieldReserve.heightLimit low g + 1) ^ 2)) := by ring
        _ ≤ k ^ 2 * ((tMax + 1) * (128 * (A + 1) * (low.length + 1) ^ 3 * (BitPublicFieldReserve.heightLimit low g + 1) ^ 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hkt)
        _ = k ^ 2 * (tMax + 1) * (128 * (A + 1) * (low.length + 1) ^ 3 * (BitPublicFieldReserve.heightLimit low g + 1) ^ 2) := by ring
    exact (Nat.add_le_add (Nat.add_le_add hTarg' hMid) hEnd).trans_eq (by ring)
  have hEvV := hEvalSc low.length (k * g) g le_rfl
  have hEvBr := hEvalSc low.length (BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low (k * g)))
    (BitPublicBranchPrice.branchWidth (BitPublicFieldReserve.liftLimit low g))
    (by unfold BitPublicBranchPrice.branchWidth; nlinarith)
  have hKtMul : ∀ x y : ℕ, x ≤ k ^ 2 * y → x ≤ k ^ 2 * (tMax + 1) * y := fun x y hxy =>
    hxy.trans (by nlinarith)
  have hConst : ∀ x : ℕ, x ≤ k ^ 2 * (tMax + 1) * x := fun x => Nat.le_mul_of_pos_left _ (by positivity)
  unfold BitPublicFieldReserve.answerCeiling
  have h1 := hConst (BitPublicFieldPrice.evaluationPrice A N (low.length + 1) (BitArchiveProductCost.mass low + 1).size)
  have h2 := hConst (BitPublicFieldPrice.evaluationPrice A N low.length (BitPublicRootPrice.derivativeWidth low))
  have h3 := hKtMul _ _ hEvV
  have h4 := hConst (2 * BitPublicFieldPrice.guardPrice A N)
  have h5 := hKtMul _ _ hEvBr
  have h6 := hConst (2 * BitPublicFieldPrice.inversePrice A N)
  have h7 := hConst (2 * BitPublicModularClock.unitTicks A N)
  have h8 := hConst (BitPublicFieldPrice.derivativePrice A low)
  have h9 := hConst ((low.length + 1) * (A + 1))
  have h10 := hConst (BitPublicModularClock.unitTicks A N)
  nlinarith

/-! ### Section S4.5. Origin-Independence of `SuccessfulDescendantMaskCm.mask` & Fibre `PreTrimSource` -/

/-- `SuccessfulDescendantMaskCm.mask` depends ONLY on certificate primes (`c.1`), so shifting the
Wide starting ordinal `ord` in `CofinalWideFirstErasureCm.wideCerts` leaves `mask` literally identical! -/
theorem successfulDescendantMask_origin_indep {N : ℕ}
    (main : List (CappedPrivateDescendantDemandCm.Record N))
    (report : List Bool) (ps : List ℕ) (ord₁ ord₂ : ℕ)
    (outs : List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word))
    (narrowCerts : List PrivateCompletionMaskCm.Certificate) (lo hi : ℕ) :
    SuccessfulDescendantMaskCm.mask main
      (WideCompletionGateCm.qualified report
        (CofinalWideFirstErasureCm.wideCerts ps 1 ord₁ outs) narrowCerts) lo hi =
    SuccessfulDescendantMaskCm.mask main
      (WideCompletionGateCm.qualified report
        (CofinalWideFirstErasureCm.wideCerts ps 1 ord₂ outs) narrowCerts) lo hi := by
  have hMapFst : ∀ (o₁ o₂ : ℕ) (ps' : List ℕ) (os' : List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word)),
      (CofinalWideFirstErasureCm.wideCerts ps' 1 o₁ os').map Prod.fst =
      (CofinalWideFirstErasureCm.wideCerts ps' 1 o₂ os').map Prod.fst := by
    intro o₁ o₂ ps' os'
    induction ps' generalizing o₁ o₂ os' with
    | nil => rfl
    | cons p pt ih =>
      cases os' with
      | nil => rfl
      | cons o ot =>
        cases o with
        | failed => exact ih (o₁ + 1) (o₂ + 1) ot
        | factor _ _ => exact ih (o₁ + 1) (o₂ + 1) ot
        | row w =>
          change p :: (CofinalWideFirstErasureCm.wideCerts pt 1 (o₁ + 1) ot).map Prod.fst =
            p :: (CofinalWideFirstErasureCm.wideCerts pt 1 (o₂ + 1) ot).map Prod.fst
          exact congrArg (p :: ·) (ih (o₁ + 1) (o₂ + 1) ot)
  have hFindMem : ∀ (cs : List PrivateCompletionMaskCm.Certificate) (p : ℕ),
      (PrivateCompletionMaskCm.find p cs).isSome = true ↔ p ∈ cs.map Prod.fst := by
    intro cs p
    induction cs with
    | nil => simp [PrivateCompletionMaskCm.find]
    | cons c tl ih =>
      unfold PrivateCompletionMaskCm.find
      by_cases h : p = c.1
      · simp [h]
      · simp [h, ih]
  have hCovEq : ∀ (c₁ c₂ : List PrivateCompletionMaskCm.Certificate),
      c₁.map Prod.fst = c₂.map Prod.fst →
      ∀ p, PrivateCompletionMaskCm.covered c₁ p = PrivateCompletionMaskCm.covered c₂ p := by
    intro c₁ c₂ hEq p
    unfold PrivateCompletionMaskCm.covered
    apply Bool.eq_iff_iff.mpr
    rw [hFindMem c₁ p, hFindMem c₂ p, hEq]
  have hQualFst :
      (WideCompletionGateCm.qualified report (CofinalWideFirstErasureCm.wideCerts ps 1 ord₁ outs) narrowCerts).map Prod.fst =
      (WideCompletionGateCm.qualified report (CofinalWideFirstErasureCm.wideCerts ps 1 ord₂ outs) narrowCerts).map Prod.fst := by
    unfold WideCompletionGateCm.qualified WideCompletionGateCm.eligible
    split_ifs <;> simp only [List.map_append, hMapFst ord₁ ord₂ ps outs]
  unfold SuccessfulDescendantMaskCm.mask
  congr 1
  unfold DescendantMaskCountCm.decisions
  refine List.map_congr_left fun r _ => ?_
  exact List.all_congr rfl fun p => hCovEq _ _ hQualFst p

/-- Pure canonical boolean screen flags determined solely by `(rh, cg, seed, draws, coins)`. -/
@[expose] def screensFlags (rh : RiemannHypothesis) (cg : CharacterAbel.GRH) {N : ℕ} (seed : KalaiClassLaw.Reduced N) :
    {n : ℕ} → (Fin n → KalaiClassLaw.Reduced N) → List Bool → List Bool
  | 0, _, _ => []
  | _ + 1, draws, coins =>
    match BitTape.Private.Endpoint.result seed (draws 0) with
    | .factor _ => []
    | .accepted row =>
      if hPos : 0 < row.endpoint.a then
        match (NumericPrivatePlanLawCm.screen rh cg row hPos).read coins with
        | none => []
        | some (reply, tail) => reply.isSome :: screensFlags rh cg seed (fun i => draws i.succ) tail
      else []

private theorem screens_visits_and_rows_aux (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (h4 : 4 ≤ N) (seed : KalaiClassLaw.Reduced N) :
    ∀ {n : ℕ} (draws : Fin n → KalaiClassLaw.Reduced N)
      (acc : CofinalPrivateHistoryPlanCm.History)
      (coins after : List Bool) (hFin : CofinalPrivateHistoryPlanCm.History),
      (CofinalIdealPrivatePrefixCm.screens rh cg seed draws acc).read coins = some (.complete hFin, after) →
      ∃ (vs : List (ScheduledPrivateTraceCm.Visit seed))
        (hLen : vs.length = n)
        (rows : List (CappedPrivateDescendantSlotCm.Row N)),
        (∀ i : Fin vs.length, (vs.get i).draw = draws (Fin.cast hLen i)) ∧
        hFin.rows = acc.rows ++ vs.filterMap (fun v => v.kept.map FullPrivateParityCm.augmented) ∧
        rows.map (fun r => FullPrivateParityCm.augmented r.retained) =
          vs.filterMap (fun v => v.kept.map FullPrivateParityCm.augmented) ∧
        rows.map CappedPrivateDescendantSlotCm.Row.original =
          vs.filterMap (fun v => v.response.map fun _ => v.row) ∧
        (∀ r ∈ rows, r.original.endpoint.a ≤ N ∧ r.original.endpoint.r.natAbs ≤ N) ∧
        vs.map (fun v => v.response.isSome) = screensFlags rh cg seed draws coins := by
  intro n
  induction n with
  | zero =>
    intro draws acc coins after hFin hRead
    simp only [CofinalIdealPrivatePrefixCm.screens, FairStoppedSuffix.Reader.read,
      Option.some.injEq, Prod.mk.injEq, CofinalIdealPrivatePrefixCm.Result.complete.injEq] at hRead
    refine ⟨[], rfl, [], fun i => (Nat.not_lt_zero _ i.isLt).elim, ?_, rfl, rfl, (fun _ h => by cases h), rfl⟩
    simp [hRead.1]
  | succ m ih =>
    intro draws acc coins after hFin hRead
    unfold CofinalIdealPrivatePrefixCm.screens at hRead
    cases hEnd : BitTape.Private.Endpoint.result seed (draws 0) with
    | factor d => simp [hEnd, FairStoppedSuffix.Reader.read] at hRead
    | accepted row =>
      simp only [hEnd] at hRead
      by_cases hPos : 0 < row.endpoint.a
      · rw [dite_eq_left hPos, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hRead
        obtain ⟨reply, mid, hScr, hRest⟩ := hRead
        obtain ⟨vsTl, hLenTl, rowsTl, hDrawTl, hRowsTl, hMapAugTl, hMapOrigTl, hBndTl, hFlagsTl⟩ :=
          ih (fun i => draws i.succ) (acc.record row reply) mid after hFin hRest
        obtain ⟨K, hK⟩ := BitTape.Private.Endpoint.endpoint seed (draws 0) (by omega) hEnd
        have hKa : K.a ≤ N := by
          have hCap : K.a ≤ KalaiClassLaw.cap N :=
            Nat.le_sqrt.mpr (by simpa only [pow_two] using K.leading_square_bound)
          unfold KalaiClassLaw.cap at hCap
          have h4N : 4 * N ≤ N * N := Nat.mul_le_mul_right N h4
          exact hCap.trans ((Nat.sqrt_le_sqrt h4N).trans (Nat.sqrt_eq N).le)
        have hKr : K.r.natAbs ≤ K.a := by have h1 := K.lower; have h2 := K.upper; omega
        have hFitA : row.endpoint.a ≤ N := by rw [hK]; exact hKa
        have hFitR : row.endpoint.r.natAbs ≤ N := by rw [hK]; exact hKr.trans hKa
        let pw := match reply with
          | none => 0
          | some st => (TenScreenPrivateParityCm.entries st.factors).foldr
              (fun (e : SparseParityRuns.Entry MultiFieldAlignmentCm.Column) a => max e.1.code.size a) 0
        have hColFit : ∀ s, reply = some s →
            ∀ (e : SparseParityRuns.Entry MultiFieldAlignmentCm.Column),
              e ∈ TenScreenPrivateParityCm.entries s.factors → e.1.code.size ≤ pw := by
          intro s hs e he
          dsimp only [pw]; rw [hs]; dsimp only
          clear hScr hRest hRowsTl hDrawTl hLenTl vsTl rowsTl hMapAugTl hMapOrigTl hBndTl hFlagsTl ih
          generalize TenScreenPrivateParityCm.entries s.factors = es at he ⊢
          induction es with
          | nil => cases he
          | cons hd tl iht =>
            rcases List.mem_cons.mp he with rfl | htl
            · exact le_max_left _ _
            · exact (iht htl).trans (le_max_right _ _)
        let v0 : ScheduledPrivateTraceCm.Visit seed := {
          remaining := 0, launched := 0, counts := ⟨0, 0, 0⟩, draw := draws 0, row := row,
          endpoint := hEnd, positive := hPos, fits := hFitA, response := reply,
          parityWidth := pw, columnsFit := hColFit }
        have hLen' : (v0 :: vsTl).length = m + 1 := by simp [hLenTl]
        have hDrawsAll : ∀ i : Fin (v0 :: vsTl).length, ((v0 :: vsTl).get i).draw = draws (Fin.cast hLen' i) := by
          intro i
          cases hi : i.val with
          | zero =>
            have h0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
            subst h0; rfl
          | succ j =>
            have hj : j < vsTl.length := by have := i.isLt; simp only [List.length_cons] at this; omega
            have hEq : i = (⟨j, hj⟩ : Fin vsTl.length).succ := Fin.ext hi
            have hCast : Fin.cast hLen' i = (Fin.cast hLenTl ⟨j, hj⟩).succ := Fin.ext (by simp [hi])
            rw [hCast, ← hDrawTl ⟨j, hj⟩, hEq]; rfl
        have hFl' : (v0 :: vsTl).map (fun v => v.response.isSome) = screensFlags rh cg seed draws coins := by
          unfold screensFlags
          simp only [hEnd, dite_eq_left hPos, hScr, List.map_cons]
          exact congrArg (reply.isSome :: ·) hFlagsTl
        cases reply with
        | none =>
          refine ⟨v0 :: vsTl, hLen', rowsTl, hDrawsAll, ?_, ?_, ?_, hBndTl, hFl'⟩
          · rw [hRowsTl]; simp [CofinalPrivateHistoryPlanCm.History.record, ScheduledPrivateTraceCm.Visit.kept, v0]
          · simpa [ScheduledPrivateTraceCm.Visit.kept, v0] using hMapAugTl
          · simpa [v0] using hMapOrigTl
        | some st =>
          have hScan : ConfigurablePrivateScreensCm.scan rh cg N
              (List.ofFn (TenScreenNumericCm.window N))
              (MainPrivateScreenReports.initial row.endpoint.a hPos) coins = some (some st, mid) := by
            rw [← ConfigurablePrivateScreenReaderCm.scan_eq]; exact hScr
          let r0 := CappedPrivateDescendantSlotCm.Row.fromScreen rh cg row hScan
          refine ⟨v0 :: vsTl, hLen', r0 :: rowsTl, hDrawsAll, ?_, ?_, ?_, ?_, hFl'⟩
          · rw [hRowsTl]
            simp [CofinalPrivateHistoryPlanCm.History.record, ScheduledPrivateTraceCm.Visit.kept,
              ScheduledFullPrivateSlotCm.row, v0, List.append_assoc]
          · simp only [List.map_cons, List.filterMap_cons, ScheduledPrivateTraceCm.Visit.kept, v0,
              Option.map_some, hMapAugTl]
            rfl
          · simp only [List.map_cons, List.filterMap_cons, v0, Option.map_some, hMapOrigTl]
            rfl
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | htl
            · exact ⟨hFitA, hFitR⟩
            · exact hBndTl r htl
      · rw [dite_eq_right hPos] at hRead
        simp [FairStoppedSuffix.Reader.read] at hRead

theorem screensFlags_eq_of_common (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {N : ℕ} (seed : KalaiClassLaw.Reduced N) :
    ∀ {n : ℕ} (left right : Fin n → KalaiClassLaw.Reduced N)
      (_common : ∀ i {x y : PrivateChronological.Row N},
        BitTape.Private.Endpoint.result seed (left i) = .accepted x →
        BitTape.Private.Endpoint.result seed (right i) = .accepted y → x.endpoint = y.endpoint)
      (acc₁ acc₂ fin₁ fin₂ : CofinalPrivateHistoryPlanCm.History)
      (coins after₁ after₂ : List Bool),
      (CofinalIdealPrivatePrefixCm.screens rh cg seed left acc₁).read coins = some (.complete fin₁, after₁) →
      (CofinalIdealPrivatePrefixCm.screens rh cg seed right acc₂).read coins = some (.complete fin₂, after₂) →
      screensFlags rh cg seed left coins = screensFlags rh cg seed right coins := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro left right common acc₁ acc₂ fin₁ fin₂ coins after₁ after₂ hA hB
    unfold CofinalIdealPrivatePrefixCm.screens at hA hB
    cases hL : BitTape.Private.Endpoint.result seed (left 0) with
    | factor _ => simp [hL, FairStoppedSuffix.Reader.read] at hA
    | accepted rowL =>
      cases hR : BitTape.Private.Endpoint.result seed (right 0) with
      | factor _ => simp [hR, FairStoppedSuffix.Reader.read] at hB
      | accepted rowR =>
        have hEq := common 0 hL hR
        rcases rowL with ⟨epL, sL⟩
        rcases rowR with ⟨epR, sR⟩
        change epL = epR at hEq
        subst hEq
        simp only [hL] at hA; simp only [hR] at hB
        by_cases hPos : 0 < epL.a
        · rw [dite_eq_left hPos, Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hA hB
          obtain ⟨repL, midL, hScL, hRestL⟩ := hA
          obtain ⟨repR, midR, hScR, hRestR⟩ := hB
          have hSame : NumericPrivatePlanLawCm.screen rh cg (N := N) ⟨epL, sL⟩ hPos =
              NumericPrivatePlanLawCm.screen rh cg (N := N) ⟨epL, sR⟩ hPos := rfl
          rw [← hSame, hScL] at hScR
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hScR)
          unfold screensFlags
          simp only [hL, hR, dite_eq_left hPos, ← hSame, hScL]
          exact congrArg (repL.isSome :: ·)
            (ih (fun i => left i.succ) (fun i => right i.succ)
              (fun i {_ _} hx hy => common i.succ hx hy) _ _ _ _ _ _ _ hRestL hRestR)
        · rw [dite_eq_right hPos] at hA; simp [FairStoppedSuffix.Reader.read] at hA

/-- Build BOTH the concrete bounded `rowsAll : List (CappedPrivateDescendantSlotCm.Row (u * v))` AND
a factory producing `PreTrimSource t 0 cap ss` (with `src.flags = screensFlags ...`) for ANY
`ss` whose rows equal `rowsAll.take cap` and indices equal `List.range' 0 ss.length`! -/
theorem preTrimSource_of_screens_read_flags (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {u v rawLen cap : ℕ} [Fact (2 < u)] [Fact (2 < v)]
    {startClass : KalaiCompositeRow.Classes u v} {ends : Fin rawLen → KalaiCompositeRow.Classes u v}
    (t : Wave3GCRTEndpointCertificate.Fibre startClass ends)
    (coins after : List Bool) (hT : CofinalPrivateHistoryPlanCm.History)
    (hRead : (CofinalIdealPrivatePrefixCm.screens rh cg (KalaiCompositeRow.classEquiv.symm startClass)
      (fun i => KalaiCompositeRow.classEquiv.symm (t i).val) CofinalPrivateHistoryPlanCm.empty).read coins =
        some (.complete hT, after)) :
    ∃ rowsAll : List (CappedPrivateDescendantSlotCm.Row (u * v)),
      rowsAll.map (fun r => FullPrivateParityCm.augmented r.retained) = hT.rows ∧
      (∀ r ∈ rowsAll, r.original.endpoint.a ≤ u * v ∧ r.original.endpoint.r.natAbs ≤ u * v) ∧
      ∀ (ss : List (ReachedRow (u * v))),
        ss.map ReachedRow.row = rowsAll.take cap →
        ss.map ReachedRow.index = List.range' 0 ss.length →
        ∃ src : Wave3GConcreteTrimmedAlignmentCm.PreTrimSource t 0 cap ss,
          src.flags = screensFlags rh cg (KalaiCompositeRow.classEquiv.symm startClass)
            (fun i => KalaiCompositeRow.classEquiv.symm (t i).val) coins := by
  have h4 : 4 ≤ u * v := by
    have hu : 2 < u := Fact.out; have hv : 2 < v := Fact.out; nlinarith
  obtain ⟨vs, hLen, rowsAll, hDraws, hRowsEq, hMapAug, hMapOrig, hBnd, hFlEq⟩ :=
    screens_visits_and_rows_aux rh cg h4 (KalaiCompositeRow.classEquiv.symm startClass)
      (fun i => KalaiCompositeRow.classEquiv.symm (t i).val)
      CofinalPrivateHistoryPlanCm.empty coins after hT hRead
  simp only [CofinalPrivateHistoryPlanCm.empty, List.nil_append] at hRowsEq
  have hClasses : ∀ i : Fin vs.length,
      KalaiCompositeRow.classEquiv (vs.get i).draw = (t (Fin.castLE hLen.le i)).val := by
    intro i; rw [hDraws i, Equiv.apply_symm_apply]; rfl
  refine ⟨rowsAll, hMapAug.trans hRowsEq.symm, hBnd, fun ss hRows hIdx => ?_⟩
  have hPayload : ss.map (fun r => r.row.original) =
      ((ReachedNarrowCRTTraceCm.fromVisits vs hLen.le startClass
        (Equiv.apply_symm_apply _ _) t hClasses).take cap).map (fun r => r.row) := by
    have hOrigEq : ss.map (fun r => r.row.original) =
        (rowsAll.take cap).map CappedPrivateDescendantSlotCm.Row.original := by
      rw [← hRows, List.map_map]; rfl
    rw [hOrigEq, List.map_take, hMapOrig]
    unfold ReachedNarrowCRTTraceCm.fromVisits
    rw [List.map_take, List.map_map]
    have hRight : (ScheduledPrivateFibreCm.exposed vs).map
        (fun p => (ReachedNarrowCRTTraceCm.capture vs hLen.le startClass
          (Equiv.apply_symm_apply _ _) t hClasses p.1).row) =
        (ScheduledPrivateFibreCm.exposed vs).map (fun p => (vs.get p.1).row) :=
      List.map_congr_left fun _ _ => rfl
    simp only [Function.comp_def]
    rw [hRight]
    unfold ScheduledPrivateFibreCm.exposed
    clear hClasses hDraws hLen hRowsEq hMapAug hMapOrig hBnd hFlEq hRows hIdx hOrigEq hRight
    have hGen : ∀ (xs : List (ScheduledPrivateTraceCm.Visit (KalaiCompositeRow.classEquiv.symm startClass))),
        xs.filterMap (fun v => v.response.map (fun _ => v.row)) =
        ((List.finRange xs.length).filterMap fun i =>
          (xs.get i).kept.map (fun row => (i, row))).map (fun p => (xs.get p.1).row) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons v tl ih =>
        rw [show List.finRange (v :: tl).length = (0 : Fin (v :: tl).length) :: (List.finRange tl.length).map Fin.succ
          from List.finRange_succ]
        simp only [List.filterMap_cons, List.filterMap_map, Function.comp_def, List.get_cons_zero]
        have hTailMap : ∀ js : List (Fin tl.length),
            (js.filterMap fun x => ((v :: tl).get x.succ).kept.map (fun row => (x.succ, row))).map
              (fun p : Fin (v :: tl).length × TenScreenPrivateParityCm.Row => ((v :: tl).get p.1).row) =
            (js.filterMap fun x => (tl.get x).kept.map (fun row => (x, row))).map
              (fun p : Fin tl.length × TenScreenPrivateParityCm.Row => (tl.get p.1).row) := by
          intro js; induction js with
          | nil => rfl
          | cons j jt ihj =>
            have hGet : (v :: tl).get j.succ = tl.get j := rfl
            simp only [List.filterMap_cons, hGet]
            cases hjk : (tl.get j).kept with
            | none => simpa only [Option.map_none] using ihj
            | some rw0 =>
              simp only [Option.map_some, List.map_cons, hGet]
              exact congrArg ((tl.get j).row :: ·) ihj
        cases hResp : v.response with
        | none =>
          have hKept : v.kept = none := by simp [ScheduledPrivateTraceCm.Visit.kept, hResp]
          simp only [hKept, Option.map_none, hTailMap]
          exact ih
        | some st =>
          have hKept : v.kept = some (TenScreenLiveParityCm.row v.row st) := by
            simp [ScheduledPrivateTraceCm.Visit.kept, hResp]
          simp only [hKept, Option.map_some, List.map_cons, List.get_cons_zero, hTailMap]
          exact congrArg (v.row :: ·) ih
    rw [hGen vs]
  exact ⟨{
    seed := KalaiCompositeRow.classEquiv.symm startClass
    visits := vs
    complete := hLen
    initial := Equiv.apply_symm_apply _ _
    classes := hClasses
    numbered := hIdx
    payload := hPayload
  }, hFlEq⟩

/-! ### Section S4.6. Exact Tight `LedgersBounds` & `DriverWorkBounds` (`LedgersFit` & `DriverWorkFit`) -/

private theorem foldr_max_ge_s4 {α : Type*} (f : α → ℕ) :
    ∀ (xs : List α) {x : α}, x ∈ xs → f x ≤ xs.foldr (fun y acc => max (f y) acc) 0
  | [], _, h => by cases h
  | hd :: tl, x, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact le_max_left _ _
    · exact (foldr_max_ge_s4 f tl htl).trans (le_max_right _ _)

@[irreducible] def rowMax {α : Type*} (xs : List α) (f : α → ℕ) : ℕ :=
  xs.foldr (fun y acc => max (f y) acc) 0

theorem le_rowMax_of {α : Type*} (xs : List α) (f : α → ℕ) {x : α} (h : x ∈ xs) :
    f x ≤ rowMax xs f := by
  unfold rowMax
  exact foldr_max_ge_s4 f xs h

theorem rowMax_le {α : Type*} {xs : List α} {f : α → ℕ} {M : ℕ} (h : ∀ x ∈ xs, f x ≤ M) :
    rowMax xs f ≤ M := by
  unfold rowMax
  induction xs with
  | nil => exact Nat.zero_le M
  | cons a tl ih =>
    simp only [List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Exact tight `PrivateMixedLedgersCm.LedgersBounds` for any `(c, ctx, lo, hi, report, original, rows)`
given explicit scalar caps `(mixedStepsCap, maxFlagCap)` for mounted/narrow atom traces! -/
@[expose] def exactLedgersBounds {N field limit : ℕ}
    (c : MixedMainFrameCallbackCm.Resident) (ctx : T) (lo hi : ℕ)
    (report : List Bool) (original : List (ReachedRow N))
    (rows : List (ReachedMixedLedgerCm.Ready (N := N) c field report limit))
    (mixedStepsCap maxFlagCap : ℕ) : PrivateMixedLedgersCm.LedgersBounds :=
  { origCount := original.length
    retCount := rows.length
    rawW := max
      (rowMax original fun r => width (r.output field lo hi))
      (rowMax rows fun r => width (ReachedMixedLedgerCm.Ready.raw lo hi r))
    ctxW := width ctx
    jobW := rowMax rows fun r => width (RetainedMainSignedJobCm.job r.source r.signed)
    outW := rowMax rows fun r => width ((PrivateMixedLedgersCm.result r).tree atomTree)
    oidW := rowMax rows fun r => width (RetainedMainSignedJobCm.identity r.source)
    skelW := rowMax rows fun r => width (PrivateMixedLedgersCm.rowSkeleton r)
    wideLen := c.wide.length
    narrowLen := c.narrow.length
    wideCells := (OrderedPhysicalPeelCm.frames atomTree c.wide).length
    narrowCells := (OrderedPhysicalPeelCm.frames atomTree c.narrow).length
    peelLimit := limit
    reportLen := (LaterBandTargetLatchCm.latch (LaterBandTargetLatchCm.missed report)).length
    outEntries := rowMax rows fun r => (PrivateMixedLedgersCm.result r).entries.length
    atomCap := rowMax rows fun r => (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries).length
    ratEntries := rowMax rows fun r => (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries).length
    ordCap := rowMax rows fun r => rowMax (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries) fun a => a.1.ordinal.size
    atomExpCap := rowMax rows fun r => rowMax (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries) fun a => a.2.natAbs.size
    ratKeyCap := rowMax rows fun r => rowMax (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries) fun e => keyFee e.1
    ratExpCap := rowMax rows fun r => rowMax (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries) fun e => e.2.natAbs.size
    baseSz := c.probes.base.size
    wideBaseSz := c.probes.wideBase.size
    wideBase := c.probes.wideBase
    arcLen := c.probes.archive.length
    arcW := rowMax c.probes.archive fun x => width (CorrectedPublicLowerDemandCm.frame x)
    mixedTreeW := width c.probes.mixed.tree
    mixedCostMax := c.probes.mixed.cost
    mixedStepsMax := mixedStepsCap
    maxFlagLen := maxFlagCap
    expFrameW := rowMax rows fun r => width (ExpandedLedgerSurveyCm.frame r.expanded) }

theorem exactLedgersFit {N field limit : ℕ}
    (c : MixedMainFrameCallbackCm.Resident) (ctx : T) (lo hi : ℕ)
    (report : List Bool) (original : List (ReachedRow N))
    (rows : List (ReachedMixedLedgerCm.Ready (N := N) c field report limit))
    (mixedStepsCap maxFlagCap : ℕ)
    (hMounted : ∀ r ∈ rows, ∀ {a rest out sp},
      MixedExpandedFlagsCm.Trace c.probes (a :: rest) out sp →
      ∀ (m : MainExpandedFlagsCm.Mounted c.probes.mixed a),
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsCap ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagCap)
    (hNarrow : ∀ r ∈ rows, ∀ {a rest out sp},
      MixedExpandedFlagsCm.Trace c.probes (a :: rest) out sp →
      ∀ (n : MixedExpandedFlagsCm.Narrow c.probes a), n.flags.length ≤ maxFlagCap) :
    PrivateMixedLedgersCm.LedgersFit c ctx lo hi report original rows
      (exactLedgersBounds c ctx lo hi report original rows mixedStepsCap maxFlagCap) := by
  constructor
  · exact le_rfl
  · exact le_rfl
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact (le_rowMax_of original (fun r => width (r.output field lo hi)) hr).trans (le_max_left _ _)
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · intro _ hx; dsimp only [exactLedgersBounds]
    exact le_rowMax_of c.probes.archive (fun x => width (CorrectedPublicLowerDemandCm.frame x)) hx
  · exact le_rfl
  · exact le_rfl
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact (le_rowMax_of rows (fun r => width (ReachedMixedLedgerCm.Ready.raw lo hi r)) hr).trans (le_max_right _ _)
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact le_rowMax_of rows (fun r => width (RetainedMainSignedJobCm.job r.source r.signed)) hr
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact le_rowMax_of rows (fun r => width ((PrivateMixedLedgersCm.result r).tree atomTree)) hr
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact le_rowMax_of rows (fun r => width (RetainedMainSignedJobCm.identity r.source)) hr
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact le_rowMax_of rows (fun r => width (PrivateMixedLedgersCm.rowSkeleton r)) hr
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact le_rowMax_of rows (fun r => (PrivateMixedLedgersCm.result r).entries.length) hr
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact le_rowMax_of rows (fun r => (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries).length) hr
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact le_rowMax_of rows (fun r => (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries).length) hr
  · intro _ hr _ ha
    dsimp only [exactLedgersBounds]
    exact ⟨(le_rowMax_of _ (fun a : ExpandedSignedSplitCm.SignedAtom => a.1.ordinal.size) ha).trans
             (le_rowMax_of rows (fun r => rowMax (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries) fun a => a.1.ordinal.size) hr),
           (le_rowMax_of _ (fun a : ExpandedSignedSplitCm.SignedAtom => a.2.natAbs.size) ha).trans
             (le_rowMax_of rows (fun r => rowMax (ExpandedSignedSplitCm.atomPart (PrivateMixedLedgersCm.result r).entries) fun a => a.2.natAbs.size) hr)⟩
  · intro _ hr _ he
    dsimp only [exactLedgersBounds]
    exact ⟨(le_rowMax_of _ (fun e : FifthSignedSourceWord.RationalKey × ℤ => keyFee e.1) he).trans
             (le_rowMax_of rows (fun r => rowMax (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries) fun e => keyFee e.1) hr),
           (le_rowMax_of _ (fun e : FifthSignedSourceWord.RationalKey × ℤ => e.2.natAbs.size) he).trans
             (le_rowMax_of rows (fun r => rowMax (ExpandedSignedSplitCm.rationalPart (PrivateMixedLedgersCm.result r).entries) fun e => e.2.natAbs.size) hr)⟩
  · exact hMounted
  · exact hNarrow
  · intro _ hr; dsimp only [exactLedgersBounds]
    exact le_rowMax_of rows (fun r => width (ExpandedLedgerSurveyCm.frame r.expanded)) hr

/-- Exact tight `Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds` (using Bug #27 `fieldExecSum`!)
for any concrete Stage-4 ledger + recipe slots! -/
@[expose] def exactDriverWorkBounds {N k : ℕ} (C : ℕ) [NeZero N] (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A qQuota solverLimit : ℕ) (qPos : 0 < qQuota) (fair : Stream) (cursor : ℕ)
    (first later : List PrivateCompletionMaskCm.Certificate) (eraseCost : ℕ)
    (erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap : ℕ) : Wave3GConcreteGoldenDriverWorkCm.DriverWorkBounds :=
  let readySlots := ResidentRecipeRecoveryMountCm.ready slots
  let recCtx := max (width (ResidentRecipeQueueCm.context N f))
    (max (slots.foldr (fun s acc => max (ResidentFieldRecipeCm.visits F s.id s.width) acc) 0)
      (slots.foldr (fun s acc => max (width (ResidentRecipeQueueCm.message s)) acc) 0))
  let recItem := max
    (slots.foldr (fun s acc => max (ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request s)) acc) 0)
    (slots.foldr (fun s acc => max (ResidentRecipeQueueCm.wire s).length acc) 0)
  { ledgers := exactLedgersBounds l.resident l.context l.windows.low l.windows.high
      l.report l.original l.retained mixedStepsCap maxFlagCap
    firstCertsLen := (PrivateCompletionDictionaryCm.frames first).length
    laterCertsLen := (PrivateCompletionDictionaryCm.frames later).length
    eraseCost := eraseCost
    erasureMaxLen := erasureMaxCap
    inputMaxLen := inputMaxCap
    qQuota := qQuota
    solverLimit := solverLimit
    sparseCount := l.count
    sparseRowsLen := (ExpandedLedgerSurveyCm.rows l.records).length
    sparseEdges := ((ExpandedLedgerSurveyCm.rows l.records).map List.length).sum
    sparseCols := (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows l.records)).length
    sparseW := MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records)
    surveyPrice := ExpandedLedgerSurveyCm.price l.records solverLimit
    dimMountPrice := SparseDimensionMountCm.price (ExpandedLedgerSurveyCm.info l.records)
      (LatePublicSparseErasure.keys id (ExpandedLedgerSurveyCm.rows l.records)).length
    kSize := k.size
    columns := C
    fWidth := width f
    ratCaps := p
    ratViewTotal := ReachedSignedRationalArchiveCm.total l.signed
    ratViewLen := (ReachedSignedRationalArchiveCm.payload l.signed).length
    scratchLen := c.index.length + c.limit.length + c.clock.length
    scalarLimit := l.windows.limit
    recipeCtxM := recCtx
    recipeItemM := recItem
    slotCount := slots.length
    resetReadMax := readySlots.foldr (fun q acc => max (PrivateRecipeResetStepsCm.readCost ⟨N, q⟩) acc) 0
    fieldIdSzMax := readySlots.foldr (fun q acc => max q.field.size acc) 0
    fieldExecSum := if hQ : qQuota ≤ l.count then
        let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ)
          l.countFits fair cursor
        let ansLen := (Validate.binary (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records)) reply).length
        (readySlots.map fun q =>
          ReachedSignedViewArchiveCm.price q.field l.signed + 1 +
            (4 * (ReachedSignedViewArchiveCm.payload q.field l.signed).length + 7) + 1 +
            (3 * ansLen + 4 + 1 + 7) + 1 +
            SelectedSignedFieldPacketCm.price q l.signed A
              (MaterializedRecordEncoder.width (ExpandedLedgerSurveyCm.rows l.records)) reply).sum
      else 0
    crtBillCap := if hQ : qQuota ≤ l.count then
        let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ)
          l.countFits fair cursor
        MultiFieldFoldCm.bill A (PrivateMixedRecoveryQueueCm.packets readySlots l.signed reply)
      else 0
    crtStreamLen := if hQ : qQuota ≤ l.count then
        let reply := DescendantExpandedSparseCm.sparseAnswer l.records (Nat.lt_of_lt_of_le qPos hQ)
          l.countFits fair cursor
        (MultiFieldFoldCm.stream (PrivateMixedRecoveryQueueCm.packets readySlots l.signed reply)).length
      else 0 }

theorem exactDriverWorkFit {N k : ℕ} (C : ℕ) [NeZero N] (big : 1 < N) (F : Family N k) (f : T)
    (l : Ledger N) (p : PrivateMixedRationalTailCm.Caps)
    (c : ReachedRecoverStageCm.Scratch) (slots : List (ResidentRecipeQueueCm.Source N k F f))
    (A qQuota solverLimit : ℕ) (qPos : 0 < qQuota) (fair : Stream) (cursor : ℕ)
    (first later : List PrivateCompletionMaskCm.Certificate) (eraseCost : ℕ)
    (erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap : ℕ)
    (hErMax : ∀ i, (l.resident.erasure i).length ≤ erasureMaxCap)
    (hInMax : ∀ i, (l.input i).length ≤ inputMaxCap)
    (hMounted : ∀ r ∈ l.retained, ∀ {a rest out sp},
      MixedExpandedFlagsCm.Trace l.resident.probes (a :: rest) out sp →
      ∀ (m : MainExpandedFlagsCm.Mounted l.resident.probes.mixed a),
        MainExpandedAtomParityCm.steps m.input ≤ mixedStepsCap ∧
        (MainExpandedAtomParityCm.flags m.input).length ≤ maxFlagCap)
    (hNarrow : ∀ r ∈ l.retained, ∀ {a rest out sp},
      MixedExpandedFlagsCm.Trace l.resident.probes (a :: rest) out sp →
      ∀ (n : MixedExpandedFlagsCm.Narrow l.resident.probes a), n.flags.length ≤ maxFlagCap) :
    Wave3GConcreteGoldenDriverWorkCm.DriverWorkFit C big F f l p c slots A qQuota solverLimit
      qPos fair cursor first later eraseCost
      (exactDriverWorkBounds C F f l p c slots A qQuota solverLimit qPos fair cursor
        first later eraseCost erasureMaxCap inputMaxCap mixedStepsCap maxFlagCap) := by
  dsimp only [exactDriverWorkBounds]
  exact {
    ledgersFit := exactLedgersFit l.resident l.context l.windows.low l.windows.high
      l.report l.original l.retained mixedStepsCap maxFlagCap hMounted hNarrow
    firstCertsLen := le_rfl
    laterCertsLen := le_rfl
    eraseCostLe := le_rfl
    erasureMaxLen := hErMax
    inputMaxLen := hInMax
    qQuotaLe := le_rfl
    solverLimitLe := le_rfl
    sparseCount := rfl
    sparseRowsLen := rfl
    sparseEdges := rfl
    sparseCols := rfl
    sparseW := rfl
    surveyPrice := le_rfl
    dimMountPrice := le_rfl
    kSize := le_rfl
    columns := rfl
    fWidth := rfl
    ratCaps := rfl
    ratViewTotal := le_rfl
    ratViewLen := le_rfl
    scratchLen := le_rfl
    scalarLimit := rfl
    recipeVisits := fun s hs =>
      ((foldr_max_ge_s4 (fun t : ResidentRecipeQueueCm.Source N k F f => ResidentFieldRecipeCm.visits F t.id t.width) slots hs).trans
        (le_max_left _ _)).trans (le_max_right _ _)
    recipeMsg := fun s hs =>
      ((foldr_max_ge_s4 (fun t : ResidentRecipeQueueCm.Source N k F f => width (ResidentRecipeQueueCm.message t)) slots hs).trans
        (le_max_right _ _)).trans (le_max_right _ _)
    recipeCtx := le_max_left _ _
    recipeItemW := fun s hs =>
      (foldr_max_ge_s4 (fun t : ResidentRecipeQueueCm.Source N k F f => ReachedResidentRecipeWireCm.weight (ResidentRecipeQueueCm.request t)) slots hs).trans
        (le_max_left _ _)
    recipeItemWire := fun s hs =>
      (foldr_max_ge_s4 (fun t : ResidentRecipeQueueCm.Source N k F f => (ResidentRecipeQueueCm.wire t).length) slots hs).trans
        (le_max_right _ _)
    slotCount := rfl
    resetReadMax := fun q hq =>
      foldr_max_ge_s4 (fun r => PrivateRecipeResetStepsCm.readCost ⟨N, r⟩) (ResidentRecipeRecoveryMountCm.ready slots) hq
    fieldIdSzMax := fun q hq =>
      foldr_max_ge_s4 (fun r => r.field.size) (ResidentRecipeRecoveryMountCm.ready slots) hq
    fieldExecSum := fun hQ => by dsimp only; split_ifs; exact le_rfl
    crtBillCap := fun hQ => by dsimp only; split_ifs; exact le_rfl
    crtStreamLen := fun hQ => by dsimp only; split_ifs; exact le_rfl
  }

/-! ### Section S4.7. `bandPrepWorkCap_le`, Erasure Cost Rate, & `exactDriverWorkBounds` Field-Sum Bounds -/

private theorem emit_stream_length_le (w : ℕ) (rs : List (List ℕ)) (i : ℕ) :
    (BitTape.Packing.Emit.stream w rs i).length ≤
      (BitTape.Packing.Emit.pairs rs i).length * (2 * w + 10) + rs.length * (2 * w + 10) + 10 := by
  have h1 : ∀ (xs : List (List ℕ)) (k : ℕ),
      (BitTape.Packing.Emit.stream w xs k).length ≤
        (BitTape.Packing.Emit.pairs xs k).length * (2 * w + 10) + xs.length * (2 * w + 10) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      unfold BitTape.Packing.Emit.stream BitTape.Orient.raw BitTape.input BitTape.block
      simp [BitTape.Packing.Emit.pairs]
    | cons r tl ih =>
      intro k
      have hRow : ∀ (ys : List ℕ),
          (BitTape.Packing.Emit.row w k ys).length ≤ ys.length * (2 * w + 10) := by
        intro ys
        induction ys with
        | nil => simp [BitTape.Packing.Emit.row]
        | cons y yt ihy =>
          simp only [BitTape.Packing.Emit.row, List.flatMap_cons, List.length_append, List.length_cons,
            Nat.add_mul, Nat.one_mul] at ihy ⊢
          have hP : (BitTape.Packing.Emit.occurrence w k y).length ≤ 2 * w + 10 := by
            unfold BitTape.Packing.Emit.occurrence
            have hL : ∀ n, (BitTape.low n w).length = w := by
              intro n
              have go : ∀ d r, (BitTape.digits n d r).length = r := by
                intro d r; induction r generalizing d with
                | zero => rfl
                | succ r ihd => simp [BitTape.digits, ihd]
              exact go 0 w
            simp only [List.length_cons, List.length_append, List.length_map, List.length_nil,
              BitTape.bits, hL]
            omega
          omega
      have hTail := ih (k + 1)
      have hSt : (BitTape.Packing.Emit.stream w (r :: tl) k).length =
          (BitTape.Packing.Emit.row w k r).length + (BitTape.Packing.Emit.stream w tl (k + 1)).length := by
        rw [BitTape.Packing.Emit.stream_cons, List.length_append]
      have hPr : (BitTape.Packing.Emit.pairs (r :: tl) k).length =
          r.length + (BitTape.Packing.Emit.pairs tl (k + 1)).length := by
        simp [BitTape.Packing.Emit.pairs]
      rw [hSt, hPr, List.length_cons, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hR := hRow r
      omega
  exact (h1 rs i).trans (by omega)

private theorem walk_price_mono_s4 (p : T) {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    Walk.price p m₁ n₁ ≤ Walk.price p m₂ n₂ := by
  unfold Walk.price Walk.unit
  have hCub : TreeIO.cubic p (600 * (m₁ + 1)) ≤ TreeIO.cubic p (600 * (m₂ + 1)) :=
    Wave3GConcreteGoldenSingleBandWorkBaseCm.treeIO_cubic_mono p (by omega)
  have h1 : n₁ * (TreeIO.cubic p (600 * (m₁ + 1)) + 12 * m₁ + 6 + 2) ≤
      n₂ * (TreeIO.cubic p (600 * (m₂ + 1)) + 12 * m₂ + 6 + 2) :=
    Nat.mul_le_mul hn (by omega)
  have h2 : n₁ * m₁ ≤ n₂ * m₂ := Nat.mul_le_mul hn hm
  omega

private theorem fee_mono_s4 {S : Type} {e c : S → T} {w : S → ℕ} {o : S → L} {z : S → T}
    (E : BitTape.Packing.Emits e c w o z) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    E.fee m₁ ≤ E.fee m₂ := by
  unfold BitTape.Packing.Emits.fee
  have h1 := Nat.pow_le_pow_left (show m₁ + 2 ≤ m₂ + 2 by omega) (BitYSeed.exp E)
  omega

private theorem survey_cap_mono_s4 {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    BitTape.Packing.Survey.cap m₁ ≤ BitTape.Packing.Survey.cap m₂ := by
  unfold BitTape.Packing.Survey.cap; omega

private theorem emit_cap_mono_s4 {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    BitTape.Packing.Emit.cap w₁ ≤ BitTape.Packing.Emit.cap w₂ := by
  unfold BitTape.Packing.Emit.cap; nlinarith

private theorem survey_before_cost_mono_s4 (b : Bool) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    BitTape.Packing.Survey.Before.cost b s₁ ≤ BitTape.Packing.Survey.Before.cost b s₂ := by
  unfold BitTape.Packing.Survey.Before.cost BitTape.Packing.Once.price
  exact Nat.add_le_add_left (walk_price_mono_s4 _ (fee_mono_s4 _ (by omega)) le_rfl) 4

private theorem cascade_widthPrice_mono_s4 {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    CascadeTerminalWireCm.widthPrice w₁ ≤ CascadeTerminalWireCm.widthPrice w₂ := by
  unfold CascadeTerminalWireCm.widthPrice BitTape.Packing.Once.price
  exact Nat.add_le_add_left (walk_price_mono_s4 _ (fee_mono_s4 _ (by omega)) le_rfl) 4

private theorem demand_dict_cost_mono_s4 {w₁ w₂ n₁ n₂ : ℕ} (hw : w₁ ≤ w₂) (hn : n₁ ≤ n₂) :
    BitTape.Packing.Demand.Dictionary.cost w₁ n₁ ≤ BitTape.Packing.Demand.Dictionary.cost w₂ n₂ :=
  BitTape.Packing.Demand.Dictionary.mono hw hn

private theorem terminal_keyFrames_mono_s4 {w₁ w₂ n₁ n₂ : ℕ} (hw : w₁ ≤ w₂) (hn : n₁ ≤ n₂) :
    TerminalKeyFramesCm.price w₁ n₁ ≤ TerminalKeyFramesCm.price w₂ n₂ := by
  unfold TerminalKeyFramesCm.price
  have h1 : n₁ * (12 * w₁ + 24) ≤ n₂ * (12 * w₂ + 24) := Nat.mul_le_mul hn (by omega)
  have h2 : n₁ * (5 * w₁ + 7) ≤ n₂ * (5 * w₂ + 7) := Nat.mul_le_mul hn (by omega)
  omega

private theorem lookup_requests_len_le_s4 (w : ℕ) (ts : List ℕ) :
    (Lookup.requests w ts.zipIdx).length ≤ ts.length * (2 * w + 3) := by
  have hLow : ∀ k, (BitTape.low k w).length = w := by
    intro k
    have go : ∀ d r, (BitTape.digits k d r).length = r := by
      intro d r; induction r generalizing d with | zero => rfl | succ r ih => simp [BitTape.digits, ih]
    exact go 0 w
  have hInp : ∀ xs : List BitTape.Row, (∀ r ∈ xs, r.2.length ≤ w) →
      (BitTape.input w xs).length ≤ xs.length * (2 * w + 3) := by
    intro xs hxs
    induction xs with
    | nil => simp [BitTape.input, BitTape.block]
    | cons r tl ih =>
      have h1 := hxs r List.mem_cons_self
      have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      simp only [BitTape.input, BitTape.block, List.flatMap_cons, List.length_append,
        BitTape.length_stage, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
      omega
  have h1 := hInp (Sparse.payloads (fun t => BitTape.low t w) ts.zipIdx) (by
    intro r hr; obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr; exact (hLow p.2).le)
  simpa only [Lookup.requests, Sparse.payloads, List.length_map, List.length_zipIdx] using h1

private theorem survey_records_len_le_of_largest (rs : List (List ℕ)) (i dCap : ℕ)
    (hD : ∀ r ∈ rs, BitTape.Packing.Survey.wr r ≤ dCap) :
    (BitTape.Packing.Survey.records rs i).length ≤
      rs.length * (4 * (i + rs.length).size + dCap + 10) := by
  induction rs generalizing i with
  | nil => simp [BitTape.Packing.Survey.records, batch]
  | cons r tl ih =>
    have hIH := ih (i + 1) (fun x hx => hD x (List.mem_cons_of_mem _ hx))
    have hRow : (BitTape.Packing.segment (BitTape.Packing.Survey.numbered i r)).length ≤
        4 * (i + (r :: tl).length).size + dCap + 10 := by
      unfold BitTape.Packing.Survey.numbered BitTape.Packing.segment
      rw [List.length_append, TreeIO.tape_len, TreeIO.pair_width]
      have hI : width (num i) ≤ 4 * i.size + 1 := BitTape.Genus.width_num i
      have hISz : i.size ≤ (i + (r :: tl).length).size := Nat.size_le_size (by omega)
      have hWr : width (BitYPrivate.listTree num r) ≤ dCap := hD r List.mem_cons_self
      simp only [List.length_singleton]
      omega
    have hLenEq : i + 1 + tl.length = i + (r :: tl).length := by simp only [List.length_cons]; omega
    rw [hLenEq] at hIH
    have hCons : (BitTape.Packing.Survey.records (r :: tl) i).length =
        (BitTape.Packing.segment (BitTape.Packing.Survey.numbered i r)).length +
        (BitTape.Packing.Survey.records tl (i + 1)).length := by
      unfold BitTape.Packing.Survey.records batch
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_append]
    rw [hCons]
    have hMul : (r :: tl).length * (4 * (i + (r :: tl).length).size + dCap + 10) =
        tl.length * (4 * (i + (r :: tl).length).size + dCap + 10) +
        (4 * (i + (r :: tl).length).size + dCap + 10) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Discharge `SingleBandParamsFit.hPrepWork` directly against `bandPrepWorkCap`! -/
theorem bandPrepWorkCap_le {N : ℕ}
    (bandJob : CorrectedRuntimeBandQueueCm.Job) (firstLo firstHi : ℕ)
    (mainAll : List (CappedPrivateDescendantDemandCm.Record N))
    (past front : List CorrectedPrivateSurveyCm.Public)
    (ctxW mainLen mainFrameW pastLen frontLen pubFrameW MCap wTargetCap pairsCap tasksCap winW MReqCap : ℕ)
    (hCtx : width bandJob.context ≤ ctxW)
    (hBndW : width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper) + MCap + wTargetCap ≤ ctxW)
    (hMainL : mainAll.length ≤ mainLen)
    (hMainW : ∀ r ∈ mainAll, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ mainFrameW)
    (hPastL : past.length ≤ pastLen)
    (hFrontL : front.length ≤ frontLen)
    (hPubW : ∀ r ∈ past ++ front, width (CorrectedPublicLowerDemandCm.frame r) ≤ pubFrameW)
    (hM : Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap bandJob firstLo firstHi mainAll past front ≤ MCap)
    (hWT : AnchorBandBody.codeWidth (HistoryOpenedBandCm.requests bandJob mainAll past front) ≤ wTargetCap)
    (hPairs : (BitTape.Packing.Emit.pairs (HistoryOpenedBandCm.requests bandJob mainAll past front) 0).length ≤ pairsCap)
    (hTasks : (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front)).length ≤ tasksCap)
    (hWinW : ∀ w ∈ BandTargetWindowFramesCm.windows bandJob.band
        (BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front)),
        width w.tree ≤ winW)
    (hBandSuf : (BandTargetWindowFramesCm.suffix bandJob.band).length ≤ winW)
    (hKeysW : ∀ p ∈ BandDemandTargetMountCm.keys (HistoryOpenedBandCm.requests bandJob mainAll past front),
        width (num p) ≤ winW)
    (hMReq : Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap bandJob.band
        (HistoryOpenedBandCm.requests bandJob mainAll past front) ≤ MReqCap)
    (hMainWr : ∀ r ∈ mainAll, BitTape.Packing.Survey.wr (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper r) ≤ MCap)
    (hPubWr : ∀ r ∈ past ++ front, BitTape.Packing.Survey.wr (CorrectedPublicLowerDemandCm.labels bandJob.lower bandJob.upper r) ≤ MCap) :
    let req := HistoryOpenedBandCm.requests bandJob mainAll past front
    let ps := BandDemandTargetMountCm.keys req
    let M := Wave3GConcreteGoldenOddNarrowBandExecCm.bandDemandCap bandJob firstLo firstHi mainAll past front
    let MReq := Wave3GConcreteGoldenOddNarrowBandExecCm.bandRequestCap bandJob.band req
    NarrowHistoryDenseSearchCm.dispatchPrice
      (HistoryOpenedBandCm.dispatchFee bandJob firstLo firstHi M mainAll past front)
      (AnchorBandBody.codeWidth req) MReq (BandTargetWindowFramesCm.windows bandJob.band ps) ≤
      bandPrepWorkCap ctxW mainLen mainFrameW pastLen frontLen pubFrameW MCap wTargetCap pairsCap tasksCap winW MReqCap := by
  intro req ps M MReq
  let wT := AnchorBandBody.codeWidth req
  let ts := BandTargetWindowFramesCm.windows bandJob.band ps
  have hM' : M ≤ MCap := hM
  have hWT' : wT ≤ wTargetCap := hWT
  have hPairs' : (BitTape.Packing.Emit.pairs req 0).length ≤ pairsCap := hPairs
  have hTasks' : ps.length ≤ tasksCap := hTasks
  have hMReq' : MReq ≤ MReqCap := hMReq
  have hMainStream : (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) mainAll).length ≤
      mainLen * (mainFrameW + 1) :=
    (batch_length _ mainAll hMainW).trans (Nat.mul_le_mul_right _ hMainL)
  have hPastStream : (CorrectedArchiveLedgerAppendCm.stream past).length ≤ pastLen * (pubFrameW + 1) := by
    unfold CorrectedArchiveLedgerAppendCm.stream
    have h1 := batch_length CorrectedPrivateSurveyCm.input (past.map Sum.inr) (by
      intro x hx; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact hPubW r (List.mem_append_left _ hr))
    rw [List.length_map] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hPastL)
  have hFrontStream : (CorrectedArchiveLedgerAppendCm.stream front).length ≤ frontLen * (pubFrameW + 1) := by
    unfold CorrectedArchiveLedgerAppendCm.stream
    have h1 := batch_length CorrectedPrivateSurveyCm.input (front.map Sum.inr) (by
      intro x hx; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact hPubW r (List.mem_append_right _ hr))
    rw [List.length_map] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hFrontL)
  have hLive : HistoryDemandLiveInputCm.setupFee (tape bandJob.context)
      (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) mainAll)
      (CorrectedArchiveLedgerAppendCm.stream past) (CorrectedArchiveLedgerAppendCm.stream front) ≤
      4 * (frontLen * (pubFrameW + 1) + pastLen * (pubFrameW + 1) + mainLen * (mainFrameW + 1)) + 3 * ctxW + 40 := by
    unfold HistoryDemandLiveInputCm.setupFee
    rw [TreeIO.tape_len]
    omega
  have hReqLen : req.length = mainAll.length + (past.length + front.length) := by
    simp [req, HistoryOpenedBandCm.requests, HistoryDemandNumberedCm.requests,
      CorrectedPublicLowerDemandCm.requests, List.length_append]
  have hMainLarge : BitTape.Packing.Survey.largest (mainAll.map (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper)) ≤ MCap :=
    BitTape.Packing.Survey.largest_le.mpr (by
      intro xs hxs; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hxs; exact hMainWr r hr)
  have hReqLarge : BitTape.Packing.Survey.largest req ≤ MCap :=
    BitTape.Packing.Survey.largest_le.mpr (by
      intro xs hxs
      rcases List.mem_append.mp hxs with hm | hp
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm; exact hMainWr r hr
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp; exact hPubWr r hr)
  have hNumFee : HistoryDemandNumberedCm.fee bandJob.lower bandJob.upper M mainAll (past ++ front) ≤
      HistoryDemandSurveyCm.mainPrice MCap mainLen +
      HistoryDemandSurveyCm.publicPrice MCap (pastLen + frontLen) +
      4 * (8 * MCap + 4 * mainLen.size + ctxW + 20) +
      2 * (mainLen * (4 * mainLen.size + 2 * MCap + 20) + 10) + 20 := by
    unfold HistoryDemandNumberedCm.fee
    have hMP : HistoryDemandSurveyCm.mainPrice M mainAll.length ≤ HistoryDemandSurveyCm.mainPrice MCap mainLen := by
      unfold HistoryDemandSurveyCm.mainPrice
      exact walk_price_mono_s4 _ (fee_mono_s4 _ (survey_cap_mono_s4 hM)) hMainL
    have hPP : HistoryDemandSurveyCm.publicPrice M (past ++ front).length ≤
        HistoryDemandSurveyCm.publicPrice MCap (pastLen + frontLen) := by
      unfold HistoryDemandSurveyCm.publicPrice
      exact walk_price_mono_s4 _ (fee_mono_s4 _ (survey_cap_mono_s4 hM)) (by rw [List.length_append]; omega)
    have hHdrW : width (BitTape.Packing.Survey.state (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper)
        mainAll.length (BitTape.Packing.Survey.largest (mainAll.map (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper)))) ≤
        8 * MCap + 4 * mainLen.size + ctxW + 20 := by
      unfold BitTape.Packing.Survey.state
      simp only [TreeIO.pair_width]
      have h1 : width (num mainAll.length) ≤ 4 * mainLen.size + 1 :=
        (BitTape.Genus.width_num mainAll.length).trans (by have := Nat.size_le_size hMainL; omega)
      have h2 : width (num (BitTape.Packing.Survey.largest (mainAll.map (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper)))) ≤
          4 * MCap + 1 :=
        (BitTape.Genus.width_num _).trans (by
          have hS1 := Nat.size_le_size hMainLarge
          have hS2 : MCap.size ≤ MCap := Nat.size_le.mpr Nat.lt_two_pow_self
          omega)
      omega
    have hRecs : (BitTape.Packing.Survey.records (mainAll.map (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper)) 0).length ≤
        mainLen * (4 * mainLen.size + MCap + 10) :=
      (survey_records_len_le_of_largest (mainAll.map (HistoryDemandSurveyCm.mainKeys bandJob.lower bandJob.upper)) 0 MCap
        (fun xs hxs => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hxs; exact hMainWr r hr)).trans (by
        rw [List.length_map, Nat.zero_add]
        exact Nat.mul_le_mul hMainL (by have := Nat.size_le_size hMainL; omega))
    have hRecs2 : mainLen * (4 * mainLen.size + MCap + 10) ≤ mainLen * (4 * mainLen.size + 2 * MCap + 20) :=
      Nat.mul_le_mul_left mainLen (by omega)
    dsimp only
    omega
  have hInfoU : (HistoryOpenedBandCm.metadata bandJob mainAll past front).u = wT := by
    change BitTape.Packing.Emit.space (mainAll.length + (past ++ front).length)
      (BitTape.Packing.Survey.largest req) = BitTape.Packing.Emit.space req.length (BitTape.Packing.Survey.largest req)
    rw [hReqLen, List.length_append]
  have hHdrSzLe : (HistoryOpenedBandCm.metadata bandJob mainAll past front).size ≤
      4 * (mainLen + pastLen + frontLen).size + 4 * MCap.size + ctxW + 20 := by
    unfold BitTape.Packing.Survey.Before.Info.size
    have hWH : width (HistoryOpenedBandCm.metadata bandJob mainAll past front).h ≤
        4 * (mainLen + pastLen + frontLen).size + 4 * MCap.size +
          width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper) + 20 := by
      unfold BitTape.Packing.Survey.Before.Info.h BitTape.Packing.Survey.state
        HistoryOpenedBandCm.metadata HistoryDemandNumberedCm.info
      simp only [TreeIO.pair_width]
      have h1 : width (num (mainAll.length + (past ++ front).length)) ≤
          4 * (mainLen + pastLen + frontLen).size + 1 :=
        (BitTape.Genus.width_num (mainAll.length + (past ++ front).length)).trans
          (by have := Nat.size_le_size (show mainAll.length + (past ++ front).length ≤ mainLen + pastLen + frontLen by
            rw [List.length_append]; omega); omega)
      have h2 : width (num (BitTape.Packing.Survey.largest req)) ≤ 4 * MCap.size + 1 :=
        (BitTape.Genus.width_num (BitTape.Packing.Survey.largest req)).trans
          (by have := Nat.size_le_size hReqLarge; omega)
      change width (num (mainAll.length + (past ++ front).length)) +
        (width (num (BitTape.Packing.Survey.largest req)) +
          width (BandLowerDependenciesCm.bounds bandJob.lower bandJob.upper) + 1) + 1 ≤ _
      omega
    have hDLe : (HistoryOpenedBandCm.metadata bandJob mainAll past front).d ≤ MCap := hReqLarge
    have hULe : (HistoryOpenedBandCm.metadata bandJob mainAll past front).u ≤ wTargetCap := by
      rw [hInfoU]; exact hWT'
    omega
  have hEmitSL : (BitTape.Packing.Emit.stream wT req 0).length ≤
      pairsCap * (2 * wTargetCap + 10) + (mainLen + pastLen + frontLen) * (2 * wTargetCap + 10) + 10 := by
    refine (emit_stream_length_le wT req 0).trans ?_
    have h1 : (BitTape.Packing.Emit.pairs req 0).length * (2 * wT + 10) ≤ pairsCap * (2 * wTargetCap + 10) :=
      Nat.mul_le_mul hPairs' (show 2 * wT + 10 ≤ 2 * wTargetCap + 10 by omega)
    have h2 : req.length * (2 * wT + 10) ≤ (mainLen + pastLen + frontLen) * (2 * wTargetCap + 10) :=
      Nat.mul_le_mul (show req.length ≤ mainLen + pastLen + frontLen by rw [hReqLen]; omega)
        (show 2 * wT + 10 ≤ 2 * wTargetCap + 10 by omega)
    omega
  have hEmitFee : HistoryDemandEmitCm.fee (HistoryOpenedBandCm.metadata bandJob mainAll past front) req ≤
      BitTape.Packing.Survey.Before.cost false (4 * (mainLen + pastLen + frontLen).size + 4 * MCap.size + ctxW + 20) +
      Walk.price BitTape.Packing.Emit.fast.code
        (BitTape.Packing.Emit.fast.fee (BitTape.Packing.Emit.cap wTargetCap)) (mainLen + pastLen + frontLen) +
      4 * (pairsCap * (2 * wTargetCap + 10) + (mainLen + pastLen + frontLen) * (2 * wTargetCap + 10) + 10) +
      4 * (4 * (mainLen + pastLen + frontLen).size + 4 * MCap.size + ctxW + 20) + 30 := by
    unfold HistoryDemandEmitCm.fee
    rw [hInfoU, TreeIO.tape_len]
    have hBef : BitTape.Packing.Survey.Before.cost false (HistoryOpenedBandCm.metadata bandJob mainAll past front).size ≤
        BitTape.Packing.Survey.Before.cost false (4 * (mainLen + pastLen + frontLen).size + 4 * MCap.size + ctxW + 20) :=
      survey_before_cost_mono_s4 false hHdrSzLe
    have hWk := walk_price_mono_s4 BitTape.Packing.Emit.fast.code
      (fee_mono_s4 BitTape.Packing.Emit.fast (emit_cap_mono_s4 hWT'))
      (show req.length ≤ mainLen + pastLen + frontLen by rw [hReqLen]; omega)
    have hHLen : width (HistoryOpenedBandCm.metadata bandJob mainAll past front).h ≤
        4 * (mainLen + pastLen + frontLen).size + 4 * MCap.size + ctxW + 20 := by
      have : width (HistoryOpenedBandCm.metadata bandJob mainAll past front).h ≤
          (HistoryOpenedBandCm.metadata bandJob mainAll past front).size := by
        unfold BitTape.Packing.Survey.Before.Info.size; omega
      exact this.trans hHdrSzLe
    omega
  have hTargFee : BandDemandTargetMountCm.price bandJob.band req ≤
      3 * (pairsCap * (2 * wTargetCap + 10) + (mainLen + pastLen + frontLen) * (2 * wTargetCap + 10) + 10) +
      CascadeTerminalWireCm.widthPrice wTargetCap +
      BitTape.Packing.Demand.Dictionary.cost wTargetCap pairsCap +
      TerminalKeyFramesCm.price wTargetCap tasksCap +
      BandTargetWindowFramesCm.fee ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩ wTargetCap [] +
      tasksCap * (80 * (winW + wTargetCap + 10) ^ 3 + 200) + 100 := by
    unfold BandDemandTargetMountCm.price
    have hWP : CascadeTerminalWireCm.widthPrice wT ≤ CascadeTerminalWireCm.widthPrice wTargetCap :=
      cascade_widthPrice_mono_s4 hWT'
    have hDict : BitTape.Packing.Demand.Dictionary.cost wT (BitTape.Packing.Emit.pairs req 0).length ≤
        BitTape.Packing.Demand.Dictionary.cost wTargetCap pairsCap :=
      demand_dict_cost_mono_s4 hWT' hPairs'
    have hTerm : TerminalKeyFramesCm.price wT ps.length ≤ TerminalKeyFramesCm.price wTargetCap tasksCap :=
      terminal_keyFrames_mono_s4 hWT' hTasks'
    have hWinF : BandTargetWindowFramesCm.fee bandJob.band wT ps ≤
        tasksCap * (80 * (winW + wTargetCap + 10) ^ 3 + 200) + 10 := by
      unfold BandTargetWindowFramesCm.fee BandTargetWindowFramesCm.stageFee
      have hRowF : ∀ p ∈ ps, BandTargetWindowFramesCm.rowFee bandJob.band wT p ≤ 4 * winW + 4 * wTargetCap + 30 := by
        intro p hp
        unfold BandTargetWindowFramesCm.rowFee
        have h1 := hKeysW p hp
        have h2 : (TerminalLedgerCm.address wT p).length ≤ wT + 4 := by
          unfold TerminalLedgerCm.address
          have hL : (BitTape.low p wT).length = wT := by
            have go : ∀ d r, (BitTape.digits p d r).length = r := by
              intro d r; induction r generalizing d with | zero => rfl | succ r ihd => simp [BitTape.digits, ihd]
            exact go 0 wT
          simp [BitTape.bits, hL]
        have hSuf : (BandTargetWindowFramesCm.suffix bandJob.band).length ≤ winW := hBandSuf
        omega
      have hSum : (ps.map (BandTargetWindowFramesCm.rowFee bandJob.band wT)).sum ≤
          ps.length * (4 * winW + 4 * wTargetCap + 30) :=
        sum_list_le_mul_max (BandTargetWindowFramesCm.rowFee bandJob.band wT) ps _ hRowF
      have hBatch : (batch CompactSourceTemplateCm.Window.tree ts).length ≤ ps.length * (winW + 1) := by
        have h1 := batch_length CompactSourceTemplateCm.Window.tree ts hWinW
        simpa only [ts, BandTargetWindowFramesCm.windows, List.length_map] using h1
      have hCube : 4 * winW + 4 * wTargetCap + 30 + (winW + 1) ≤ 80 * (winW + wTargetCap + 10) ^ 3 + 200 := by
        have h1 : winW + wTargetCap + 10 ≤ (winW + wTargetCap + 10) ^ 3 := by
          have hSq : winW + wTargetCap + 10 ≤ (winW + wTargetCap + 10) ^ 2 := by nlinarith only []
          have hCb : (winW + wTargetCap + 10) ^ 2 ≤ (winW + wTargetCap + 10) ^ 3 := by
            rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
          exact hSq.trans hCb
        omega
      calc
        (ps.map (BandTargetWindowFramesCm.rowFee bandJob.band wT)).sum + 1 +
            ((batch CompactSourceTemplateCm.Window.tree ts).length + 1)
            ≤ ps.length * (4 * winW + 4 * wTargetCap + 30) + 1 + (ps.length * (winW + 1) + 1) := by omega
        _ = ps.length * (4 * winW + 4 * wTargetCap + 30 + (winW + 1)) + 2 := by ring
        _ ≤ tasksCap * (80 * (winW + wTargetCap + 10) ^ 3 + 200) + 10 := by
          have := Nat.mul_le_mul hTasks' hCube; omega
    dsimp only [wT, ps] at hWP hDict hTerm hWinF hEmitSL ⊢
    omega
  have hReqMFee : NarrowBandWindowRequestMountCm.price wT MReq ts + 3 * (tape (num wT)).length + 4 ≤
      3 * (tasksCap * (winW + 1)) + 24 * wTargetCap.size +
      NarrowBandWindowRequestsCm.price MReqCap tasksCap +
      4 * (tasksCap * (2 * wTargetCap + 3)) + 50 := by
    unfold NarrowBandWindowRequestMountCm.price
    have hQ : (CorrectedBandTargetQueueCm.queue ts).length ≤ tasksCap * (winW + 1) := by
      unfold CorrectedBandTargetQueueCm.queue
      have h1 := batch_length CompactSourceTemplateCm.Window.tree ts hWinW
      rw [show ts.length = ps.length by simp [ts, BandTargetWindowFramesCm.windows]] at h1
      exact h1.trans (Nat.mul_le_mul_right _ hTasks')
    have hNumL : (tape (num wT)).length ≤ 4 * wTargetCap.size + 1 := by
      rw [TreeIO.tape_len]
      exact (BitTape.Genus.width_num wT).trans (by have := Nat.size_le_size hWT'; omega)
    have hWk : NarrowBandWindowRequestsCm.price MReq ts.length ≤ NarrowBandWindowRequestsCm.price MReqCap tasksCap := by
      unfold NarrowBandWindowRequestsCm.price
      exact walk_price_mono_s4 _ (fee_mono_s4 _ hMReq')
        (by rw [show ts.length = ps.length by simp [ts, BandTargetWindowFramesCm.windows]]; exact hTasks')
    have hLook : (Lookup.requests wT (ts.map CompactSourceTemplateCm.Window.prime).zipIdx).length ≤
        tasksCap * (2 * wTargetCap + 3) := by
      have h1 := lookup_requests_len_le_s4 wT (ts.map CompactSourceTemplateCm.Window.prime)
      rw [List.length_map, show ts.length = ps.length by simp [ts, BandTargetWindowFramesCm.windows]] at h1
      exact h1.trans (Nat.mul_le_mul hTasks' (by omega))
    omega
  unfold NarrowHistoryDenseSearchCm.dispatchPrice HistoryOpenedBandCm.dispatchFee bandPrepWorkCap
  dsimp only [req, ps, M, MReq, wT, ts] at hLive hNumFee hEmitFee hTargFee hReqMFee ⊢
  omega

/-- Closed-form `Rate b` upper bound on `WideErasureUseCm`'s `eraseCost`
(all 5 erasure sub-phases: `MainStockErasureRequestsCm.fee`, `WideCompletionGateCm.fee`,
`WideQualifiedMaskCm.setupFee`, `DescendantInstalledRadixMaskCm.fee`, `SuccessfulDescendantMaskCm.qualifyFee`)! -/
def wideErasureCostCap (mainLen mainFrameW wideLen narLen certW reportLen M wRad keysLen : ℕ) : ℕ :=
  let mainStreamL := mainLen * (mainFrameW + 1)
  let reqRecsL := mainLen * (4 * mainLen.size + M + 10)
  let wideCertsL := wideLen * (certW + 1)
  let narCertsL := narLen * (certW + 1)
  let allCertsL := (wideLen + narLen) * (certW + 1)
  let stockFee := 4 * mainStreamL + HistoryDemandSurveyCm.mainPrice M mainLen + 20
  let gateFee := 4 * wideCertsL + 6 * narCertsL + 10 * reportLen + 30
  let setupFee := 3 * reqRecsL + 4 * allCertsL + 20
  let radixFee :=
    Walk.price plainFast.code
      (PrivateRadixQueriesCm.plainRoom wRad) mainLen +
    Tickets.price wRad keysLen +
    PrivateRadixTableCm.certTime M (wideLen + narLen) +
    PrivateRadixBoundaryCm.price wRad keysLen +
    (wideLen + narLen + mainLen) * (100 * (wRad + M + 10) ^ 3 + 200) +
    50 * (keysLen + wideLen + narLen + mainLen + 1) * (wRad + 5) ^ 2 +
    keysLen * (40 * wRad + 80) + 200
  let qualFee :=
    Walk.price MainOutcomeBitsCm.program M mainLen +
    20 * mainStreamL + 40 * mainLen + (13 * mainLen + 4 * mainLen.size) + 100
  stockFee + gateFee + setupFee + radixFee + qualFee + 100

theorem wideErasureCostCap_rate {X : ℕ → Type} {b : ℝ}
    {mainLen mainFrameW wideLen narLen certW reportLen M wRad keysLen : Cost X}
    (hb : 0 ≤ b)
    (hMainL : Rate b mainLen) (hMainW : Rate 0 mainFrameW)
    (hWideL : Rate b wideLen) (hNarL : Rate b narLen) (hCertW : Rate 0 certW)
    (hRepL : Rate 0 reportLen) (hM : Rate 0 M) (hWRad : Rate 0 wRad)
    (hKeysL : Rate b keysLen) :
    Rate b (fun N x => wideErasureCostCap (mainLen N x) (mainFrameW N x) (wideLen N x) (narLen N x)
      (certW N x) (reportLen N x) (M N x) (wRad N x) (keysLen N x)) := by
  let c := Rate.c (X := X)
  have hMainS : Rate b (fun N x => mainLen N x * (mainFrameW N x + 1)) := hMainL.right (hMainW.add (c 1))
  have hReqRecs : Rate b (fun N x => mainLen N x * (4 * (mainLen N x).size + M N x + 10)) :=
    hMainL.right ((((c 4).left hMainL.size).add hM).add (c 10))
  have hWideC : Rate b (fun N x => wideLen N x * (certW N x + 1)) := hWideL.right (hCertW.add (c 1))
  have hNarC : Rate b (fun N x => narLen N x * (certW N x + 1)) := hNarL.right (hCertW.add (c 1))
  have hAllC : Rate b (fun N x => (wideLen N x + narLen N x) * (certW N x + 1)) :=
    (hWideL.add hNarL).right (hCertW.add (c 1))
  have hMainP : Rate b (fun N x => HistoryDemandSurveyCm.mainPrice (M N x) (mainLen N x)) := by
    unfold HistoryDemandSurveyCm.mainPrice
    have hCap : Rate 0 (fun N x => BitTape.Packing.Survey.cap (M N x)) := by
      unfold BitTape.Packing.Survey.cap; exact ((c 30).left hM).add (c 30)
    exact Walk.price_rate _ ((Survey.solver _).fee_rate hCap) hMainL
  have hStock : Rate b (fun N x => 4 * (mainLen N x * (mainFrameW N x + 1)) +
      HistoryDemandSurveyCm.mainPrice (M N x) (mainLen N x) + 20) :=
    (((c 4).left hMainS).add hMainP).add ((c 20).widen hb)
  have hGate : Rate b (fun N x => 4 * (wideLen N x * (certW N x + 1)) +
      6 * (narLen N x * (certW N x + 1)) + 10 * reportLen N x + 30) :=
    ((((c 4).left hWideC).add ((c 6).left hNarC)).add (((c 10).left hRepL).widen hb)).add ((c 30).widen hb)
  have hSetup : Rate b (fun N x => 3 * (mainLen N x * (4 * (mainLen N x).size + M N x + 10)) +
      4 * ((wideLen N x + narLen N x) * (certW N x + 1)) + 20) :=
    (((c 3).left hReqRecs).add ((c 4).left hAllC)).add ((c 20).widen hb)
  have hPlainR : Rate 0 (fun N x => PrivateRadixQueriesCm.plainRoom (wRad N x)) := by
    unfold PrivateRadixQueriesCm.plainRoom PrivateRadixQueriesCm.plainCap
    exact plainFast.fee_rate ((c 20).left ((hWRad.add (c 1)).pow 2))
  have hWPlain : Rate b (fun N x =>
      Walk.price plainFast.code
        (PrivateRadixQueriesCm.plainRoom (wRad N x)) (mainLen N x)) :=
    Walk.price_rate _ hPlainR hMainL
  have hTix : Rate b (fun N x => Tickets.price (wRad N x) (keysLen N x)) := by
    unfold Tickets.price
    exact ((hKeysL.right (((c 6).left hWRad).add (c 8))).add (hWRad.widen hb)).add ((c 4).widen hb)
  have hCertT : Rate b (fun N x => PrivateRadixTableCm.certTime (M N x) (wideLen N x + narLen N x)) := by
    unfold PrivateRadixTableCm.certTime PrivateRadixTableCm.room
    exact Walk.price_rate _ (emitFast.fee_rate
      (((c 6).left hM).add (c 10))) (hWideL.add hNarL)
  have hBndP : Rate b (fun N x => PrivateRadixBoundaryCm.price (wRad N x) (keysLen N x)) := by
    unfold PrivateRadixBoundaryCm.price
    exact (hKeysL.right (hWRad.add (c 5))).add ((c 1).widen hb)
  have hCub : Rate b (fun N x => (wideLen N x + narLen N x + mainLen N x) *
      (100 * (wRad N x + M N x + 10) ^ 3 + 200)) :=
    ((hWideL.add hNarL).add hMainL).right (((c 100).left (((hWRad.add hM).add (c 10)).pow 3)).add (c 200))
  have hLook : Rate b (fun N x => 50 * (keysLen N x + wideLen N x + narLen N x + mainLen N x + 1) *
      (wRad N x + 5) ^ 2) :=
    ((c 50).left ((((hKeysL.add hWideL).add hNarL).add hMainL).add ((c 1).widen hb))).right ((hWRad.add (c 5)).pow 2)
  have hReg : Rate b (fun N x => keysLen N x * (40 * wRad N x + 80)) :=
    hKeysL.right (((c 40).left hWRad).add (c 80))
  have hRadix : Rate b (fun N x =>
      Walk.price plainFast.code
        (PrivateRadixQueriesCm.plainRoom (wRad N x)) (mainLen N x) +
      Tickets.price (wRad N x) (keysLen N x) +
      PrivateRadixTableCm.certTime (M N x) (wideLen N x + narLen N x) +
      PrivateRadixBoundaryCm.price (wRad N x) (keysLen N x) +
      (wideLen N x + narLen N x + mainLen N x) * (100 * (wRad N x + M N x + 10) ^ 3 + 200) +
      50 * (keysLen N x + wideLen N x + narLen N x + mainLen N x + 1) * (wRad N x + 5) ^ 2 +
      keysLen N x * (40 * wRad N x + 80) + 200) :=
    (((((((hWPlain.add hTix).add hCertT).add hBndP).add hCub).add hLook).add hReg).add ((c 200).widen hb))
  have hQual : Rate b (fun N x =>
      Walk.price MainOutcomeBitsCm.program (M N x) (mainLen N x) +
      20 * (mainLen N x * (mainFrameW N x + 1)) + 40 * mainLen N x +
      (13 * mainLen N x + 4 * (mainLen N x).size) + 100) := by
    have hWk := Walk.price_rate MainOutcomeBitsCm.program hM hMainL
    have hCd : Rate b (fun N x => 13 * mainLen N x + 4 * (mainLen N x).size) :=
      ((c 13).left hMainL).add (((c 4).left hMainL.size).widen hb)
    exact ((((hWk.add ((c 20).left hMainS)).add ((c 40).left hMainL)).add hCd).add ((c 100).widen hb))
  unfold wideErasureCostCap
  exact (((((hStock.add hGate).add hSetup).add hRadix).add hQual).add ((c 100).widen hb))

/-- Direct upper bound on `WideErasureConcreteResult.eraseCost` by `wideErasureCostCap`! -/
theorem wideErasureCost_le {N : ℕ} {valid : ℕ → T → Prop}
    (main : List (CappedPrivateDescendantDemandCm.Record N))
    (wide narrow : List (PrivateCompletionDictionaryCm.ReachedTag valid))
    (firstReport : List Bool) (lower firstLo firstHi wRad M : ℕ)
    (mainFrameW certW : ℕ)
    (hMainW : ∀ r ∈ main, width (HistoryDemandSurveyCm.mainFrame firstLo firstHi r) ≤ mainFrameW)
    (hMainWr : ∀ r ∈ main, BitTape.Packing.Survey.wr
      (HistoryDemandSurveyCm.mainKeys lower (FifthOwnRationalPopulation.rationalCutoff N) r) ≤ M)
    (hCertW : ∀ c ∈ PrivateCompletionDictionaryCm.records wide ++ PrivateCompletionDictionaryCm.records narrow,
      width (PrivateCompletionDictionaryCm.record c) ≤ certW) :
    let hi := FifthOwnRationalPopulation.rationalCutoff N
    let certs := PrivateCompletionDictionaryCm.records (WideCompletionGateCm.qualified firstReport wide narrow)
    let req := CappedPrivateDescendantDemandCm.requests lower hi main
    let keys := PrivateRadixQueriesCm.keys req 0
    MainStockErasureRequestsCm.fee firstLo firstHi M main + 1 +
      WideCompletionGateCm.fee
        (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records wide)).reverse
        (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records narrow)).reverse
        firstReport + 1 +
      (WideQualifiedMaskCm.setupFee req certs + 1 +
        DescendantInstalledRadixMaskCm.fee wRad M certs req + 1 +
        SuccessfulDescendantMaskCm.qualifyFee (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main)
          (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req) M) ≤
      wideErasureCostCap main.length mainFrameW wide.length narrow.length certW firstReport.length M wRad keys.length := by
  intro hi certs req keys
  have hMainS : (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main).length ≤
      main.length * (mainFrameW + 1) := batch_length _ main hMainW
  have hWideF : (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records wide)).length ≤
      wide.length * (certW + 1) := by
    have h1 := batch_length PrivateCompletionDictionaryCm.record (PrivateCompletionDictionaryCm.records wide)
      (fun c hc => hCertW c (List.mem_append_left _ hc))
    simpa only [PrivateCompletionDictionaryCm.frames, PrivateCompletionDictionaryCm.records, List.length_map] using h1
  have hNarF : (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records narrow)).length ≤
      narrow.length * (certW + 1) := by
    have h1 := batch_length PrivateCompletionDictionaryCm.record (PrivateCompletionDictionaryCm.records narrow)
      (fun c hc => hCertW c (List.mem_append_right _ hc))
    simpa only [PrivateCompletionDictionaryCm.frames, PrivateCompletionDictionaryCm.records, List.length_map] using h1
  have hCertsLen : certs.length ≤ wide.length + narrow.length := by
    unfold certs WideCompletionGateCm.qualified WideCompletionGateCm.eligible PrivateCompletionDictionaryCm.records
    split_ifs <;> simp [List.length_append]
  have hCertsF : (PrivateCompletionDictionaryCm.frames certs).length ≤ (wide.length + narrow.length) * (certW + 1) := by
    have hSub : ∀ c ∈ certs, width (PrivateCompletionDictionaryCm.record c) ≤ certW := by
      intro c hc
      unfold certs WideCompletionGateCm.qualified WideCompletionGateCm.eligible PrivateCompletionDictionaryCm.records at hc
      split_ifs at hc
      · simp only [List.nil_append] at hc; exact hCertW c (List.mem_append_right _ hc)
      · rw [List.map_append] at hc; exact hCertW c hc
    exact (batch_length PrivateCompletionDictionaryCm.record certs hSub).trans (Nat.mul_le_mul_right _ hCertsLen)
  have hReqRecs : (BitTape.Packing.Survey.records req 0).length ≤ main.length * (4 * main.length.size + M + 10) := by
    have h1 := survey_records_len_le_of_largest req 0 M (by
      intro xs hxs; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hxs; exact hMainWr r hr)
    simpa only [req, CappedPrivateDescendantDemandCm.requests, List.length_map, Nat.zero_add] using h1
  have hStock : MainStockErasureRequestsCm.fee firstLo firstHi M main ≤
      4 * (main.length * (mainFrameW + 1)) + HistoryDemandSurveyCm.mainPrice M main.length + 20 := by
    unfold MainStockErasureRequestsCm.fee; dsimp only; omega
  have hGate : WideCompletionGateCm.fee
      (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records wide)).reverse
      (PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records narrow)).reverse
      firstReport ≤
      4 * (wide.length * (certW + 1)) + 6 * (narrow.length * (certW + 1)) + 10 * firstReport.length + 30 := by
    unfold WideCompletionGateCm.fee
    rw [List.length_reverse, List.length_reverse]
    split_ifs <;> omega
  have hSetup : WideQualifiedMaskCm.setupFee req certs ≤
      3 * (main.length * (4 * main.length.size + M + 10)) + 4 * ((wide.length + narrow.length) * (certW + 1)) + 20 := by
    unfold WideQualifiedMaskCm.setupFee; omega
  have hRadix : DescendantInstalledRadixMaskCm.fee wRad M certs req ≤
      Walk.price plainFast.code
        (PrivateRadixQueriesCm.plainRoom wRad) main.length +
      Tickets.price wRad keys.length +
      PrivateRadixTableCm.certTime M (wide.length + narrow.length) +
      PrivateRadixBoundaryCm.price wRad keys.length +
      (wide.length + narrow.length + main.length) * (100 * (wRad + M + 10) ^ 3 + 200) +
      50 * (keys.length + wide.length + narrow.length + main.length + 1) * (wRad + 5) ^ 2 +
      keys.length * (40 * wRad + 80) + 200 := by
    have hReqLen : req.length = main.length := by simp [req, CappedPrivateDescendantDemandCm.requests]
    have hCertT : PrivateRadixTableCm.certTime M certs.length ≤ PrivateRadixTableCm.certTime M (wide.length + narrow.length) := by
      unfold PrivateRadixTableCm.certTime; exact walk_price_mono_s4 _ le_rfl hCertsLen
    have hBitIn : ∀ (xs : List BitTape.Row), (∀ r ∈ xs, r.2.length ≤ 1) →
        (BitTape.input wRad xs).length ≤ xs.length * (wRad + 4) := by
      intro xs hxs; induction xs with
      | nil => simp [BitTape.input, BitTape.block]
      | cons r tl ih =>
        have h1 := hxs r List.mem_cons_self
        have h2 := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        simp only [BitTape.input, BitTape.block, List.flatMap_cons, List.length_append, BitTape.length_stage,
          List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
        omega
    have hInCert : (BitTape.input wRad (certs.map PrivateRadixTableCm.primeRow)).length ≤
        (wide.length + narrow.length) * (wRad + 4) := by
      have h1 := hBitIn (certs.map PrivateRadixTableCm.primeRow) (by
        intro r hr; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr; simp [PrivateRadixTableCm.primeRow])
      rw [List.length_map] at h1; exact h1.trans (Nat.mul_le_mul_right _ hCertsLen)
    have hInBnd : (BitTape.input wRad (PrivateRadixTableCm.boundaryRows req.length)).length ≤
        main.length * (wRad + 4) := by
      have h1 := hBitIn (PrivateRadixTableCm.boundaryRows req.length) (by
        intro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; simp)
      have hLenB : (PrivateRadixTableCm.boundaryRows req.length).length = main.length := by
        simp [PrivateRadixTableCm.boundaryRows, hReqLen]
      rw [hLenB] at h1
      exact h1
    have hInRaw : (BitTape.input wRad (PrivateRadixTableCm.rawRows certs req.length)).length ≤
        (wide.length + narrow.length + main.length) * (wRad + 4) := by
      have h1 := hBitIn (PrivateRadixTableCm.rawRows certs req.length) (by
        intro r hr
        rcases List.mem_append.mp hr with hc | hb
        · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hc; simp [PrivateRadixTableCm.primeRow]
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb; simp)
      have hLenR : (PrivateRadixTableCm.rawRows certs req.length).length ≤ wide.length + narrow.length + main.length := by
        simp only [PrivateRadixTableCm.rawRows, PrivateRadixTableCm.boundaryRows, List.length_append,
          List.length_map, List.length_range, hReqLen]
        omega
      exact h1.trans (Nat.mul_le_mul_right _ hLenR)
    have hPlainL : (Tickets.plain wRad keys).length ≤ keys.length * (wRad + 4) := by
      have go : ∀ ids : List ℕ, (Tickets.plain wRad ids).length ≤ ids.length * (wRad + 4) := by
        intro ids; induction ids with
        | nil => simp [Tickets.plain]
        | cons a tl ih =>
          have hLow : (BitTape.low a wRad).length = wRad := by
            have g : ∀ d r, (BitTape.digits a d r).length = r := by
              intro d r; induction r generalizing d with | zero => rfl | succ r ihd => simp [BitTape.digits, ihd]
            exact g 0 wRad
          simp only [Tickets.plain, List.flatMap_cons, List.length_append, List.length_cons,
            Nat.add_mul, Nat.one_mul] at ih ⊢
          have hM : (BitTape.ScaleRun.maskRow (BitTape.low a wRad)).length ≤ wRad + 4 := by
            unfold BitTape.ScaleRun.maskRow; simp [BitTape.bits, hLow]
          omega
      exact go keys
    have hTabLen : (PrivateRadixTableCm.table wRad certs req.length).length ≤ wide.length + narrow.length + main.length := by
      have hPerm := BitTape.radix_perm wRad (PrivateRadixTableCm.rawRows certs req.length)
      rw [PrivateRadixTableCm.table, hPerm.length_eq]
      simp only [PrivateRadixTableCm.rawRows, PrivateRadixTableCm.boundaryRows, List.length_append,
        List.length_map, List.length_range, hReqLen]; omega
    have hLook := (Lookup.price_le wRad 1 keys.length (PrivateRadixTableCm.table wRad certs req.length).length).trans (by
      have h1 : keys.length + (PrivateRadixTableCm.table wRad certs req.length).length + 1 ≤
          keys.length + wide.length + narrow.length + main.length + 1 := by omega
      have h2 : (wRad + 1 + 2) ^ 2 ≤ (wRad + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 50 h1) h2)
    have hGrpLen : (PrivateCompletionRegroupCm.groupedReplies (DescendantInstalledRadixMaskCm.observations certs req) 0).length ≤
        keys.length := by
      have hRow : ∀ (bs : List Bool) (i : ℕ), (PrivateCompletionRegroupCm.rowReplies bs i).length ≤ bs.length + 1 := by
        intro bs; induction bs with
        | nil => intro _; simp [PrivateCompletionRegroupCm.rowReplies]
        | cons b tl ih =>
          intro i; cases b <;> simp only [PrivateCompletionRegroupCm.rowReplies, List.length_cons]
          · exact (ih (i + 1)).trans (by omega)
          · exact Nat.succ_le_succ (ih (i + 1))
      have hRowKeysLen : ∀ (a : ℕ) (y : List ℕ), (PrivateRadixQueriesCm.rowKeys a y).length = y.length + 1 := by
        intro a y; simp [PrivateRadixQueriesCm.rowKeys]
      have hKIndep : ∀ (ys : List (List ℕ)) (a b : ℕ),
          (PrivateRadixQueriesCm.keys ys a).length = (PrivateRadixQueriesCm.keys ys b).length := by
        intro ys; induction ys with
        | nil => intro _ _; rfl
        | cons y yt ihy =>
          intro a b
          rw [PrivateRadixQueriesCm.keys_cons, PrivateRadixQueriesCm.keys_cons,
            List.length_append, List.length_append, hRowKeysLen, hRowKeysLen, ihy (a + 1) (b + 1)]
      have hAll : ∀ (xss : List (List ℕ)) (i : ℕ),
          (PrivateCompletionRegroupCm.groupedReplies (DescendantInstalledRadixMaskCm.observations certs xss) i).length ≤
            (PrivateRadixQueriesCm.keys xss i).length := by
        intro xss; induction xss with
        | nil => intro _; simp [DescendantInstalledRadixMaskCm.observations, PrivateCompletionRegroupCm.groupedReplies, PrivateRadixQueriesCm.keys]
        | cons r tl ih =>
          intro i
          have h1 := hRow (r.map (PrivateCompletionMaskCm.covered certs)) i
          rw [List.length_map] at h1
          have h2 := ih (i + (r.length + 1))
          rw [hKIndep tl (i + (r.length + 1)) (i + 1)] at h2
          rw [PrivateRadixQueriesCm.keys_cons, List.length_append, hRowKeysLen]
          simp only [DescendantInstalledRadixMaskCm.observations, List.map_cons,
            PrivateCompletionRegroupCm.groupedReplies, List.length_append, List.length_map] at h2 ⊢
          omega
      exact hAll req 0
    have hDecLen : (PrivateCompletionRegroupCm.decoded wRad 0 true
        (PrivateCompletionRegroupCm.groupedReplies (DescendantInstalledRadixMaskCm.observations certs req) 0)).length ≤ keys.length := by
      have hD : ∀ (next : ℕ) (good : Bool) (rs : List PrivateCompletionRegroupCm.Reply),
          (PrivateCompletionRegroupCm.decoded wRad next good rs).length ≤ rs.length := by
        intro next good rs; induction rs generalizing next good with
        | nil => simp [PrivateCompletionRegroupCm.decoded]
        | cons r tl ih =>
          rcases r with ⟨t, stop⟩
          simp only [PrivateCompletionRegroupCm.decoded, List.length_cons]
          split_ifs
          · exact Nat.succ_le_succ (ih _ _)
          · exact (ih _ _).trans (Nat.le_succ _)
      exact (hD 0 true _).trans hGrpLen
    have hRegP : PrivateCompletionRegroupCm.price wRad
        (PrivateCompletionRegroupCm.groupedReplies (DescendantInstalledRadixMaskCm.observations certs req) 0) ≤
        keys.length * (4 * wRad + 10) + 10 := by
      unfold PrivateCompletionRegroupCm.price
      have h1 := Nat.mul_le_mul_right (3 * wRad + 6) hGrpLen
      have h2 : keys.length * (3 * wRad + 6) + keys.length ≤ keys.length * (4 * wRad + 10) := by
        nlinarith only []
      omega
    have hSortB : wRad * (3 * (BitTape.input wRad (PrivateRadixTableCm.rawRows certs req.length)).length + 3) + 1 +
        ((BitTape.input wRad (certs.map PrivateRadixTableCm.primeRow)).length + 1) +
        ((BitTape.input wRad (PrivateRadixTableCm.boundaryRows req.length)).length +
          (BitTape.input wRad (certs.map PrivateRadixTableCm.primeRow)).length + 1) ≤
        (wide.length + narrow.length + main.length) * (100 * (wRad + M + 10) ^ 3 + 200) + 3 * wRad + 20 := by
      have h1 : wRad * (3 * (BitTape.input wRad (PrivateRadixTableCm.rawRows certs req.length)).length + 3) ≤
          (wide.length + narrow.length + main.length) * (20 * (wRad + 4) ^ 2) + 3 * wRad := by
        have hMul := Nat.mul_le_mul_left wRad (show 3 * (BitTape.input wRad (PrivateRadixTableCm.rawRows certs req.length)).length + 3 ≤
          3 * ((wide.length + narrow.length + main.length) * (wRad + 4)) + 3 by omega)
        nlinarith only [hMul]
      have hW3 : (wRad + 4) ^ 2 ≤ (wRad + M + 10) ^ 3 := by
        have hSq : (wRad + 4) ^ 2 ≤ (wRad + M + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hCb : (wRad + M + 10) ^ 2 ≤ (wRad + M + 10) ^ 3 := by
          rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
        exact hSq.trans hCb
      have hW1 : wRad + 4 ≤ (wRad + M + 10) ^ 3 := by
        have : wRad + 4 ≤ (wRad + 4) ^ 2 := by nlinarith only []
        exact this.trans hW3
      have hCoef : 20 * (wRad + 4) ^ 2 + 5 * (wRad + 4) ≤ 100 * (wRad + M + 10) ^ 3 + 200 := by
        omega
      have h3 := Nat.mul_le_mul_left (wide.length + narrow.length + main.length) hCoef
      have hSumIn : (BitTape.input wRad (certs.map PrivateRadixTableCm.primeRow)).length +
          (BitTape.input wRad (PrivateRadixTableCm.boundaryRows req.length)).length +
          (BitTape.input wRad (certs.map PrivateRadixTableCm.primeRow)).length ≤
          (wide.length + narrow.length + main.length) * (5 * (wRad + 4)) := by
        have hAdd : 2 * ((wide.length + narrow.length) * (wRad + 4)) + main.length * (wRad + 4) ≤
            (wide.length + narrow.length + main.length) * (5 * (wRad + 4)) := by nlinarith only []
        omega
      have hDist : (wide.length + narrow.length + main.length) * (20 * (wRad + 4) ^ 2) +
          (wide.length + narrow.length + main.length) * (5 * (wRad + 4)) =
          (wide.length + narrow.length + main.length) * (20 * (wRad + 4) ^ 2 + 5 * (wRad + 4)) := by ring
      omega
    have hTixPlain : 3 * (Tickets.plain wRad keys).length + 4 +
        PrivateCompletionRegroupCm.price wRad
          (PrivateCompletionRegroupCm.groupedReplies (DescendantInstalledRadixMaskCm.observations certs req) 0) ≤
        keys.length * (40 * wRad + 80) + 20 := by
      have hAlg : 3 * (keys.length * (wRad + 4)) + keys.length * (4 * wRad + 10) ≤
          keys.length * (40 * wRad + 80) := by nlinarith only []
      omega
    have hLookAbsorb : Lookup.price wRad 1 keys.length (PrivateRadixTableCm.table wRad certs req.length).length + 3 * wRad ≤
        50 * (keys.length + wide.length + narrow.length + main.length + 1) * (wRad + 5) ^ 2 := by
      have hL0 := Lookup.price_le wRad 1 keys.length (PrivateRadixTableCm.table wRad certs req.length).length
      have h1 : keys.length + (PrivateRadixTableCm.table wRad certs req.length).length + 1 ≤
          keys.length + wide.length + narrow.length + main.length + 1 := by omega
      have h2 : (wRad + 1 + 2) ^ 2 + 3 * wRad ≤ (wRad + 5) ^ 2 := by nlinarith only []
      have hPos : 1 ≤ 50 * (keys.length + wide.length + narrow.length + main.length + 1) := by omega
      have hMul : 50 * (keys.length + wide.length + narrow.length + main.length + 1) * ((wRad + 1 + 2) ^ 2) + 3 * wRad ≤
          50 * (keys.length + wide.length + narrow.length + main.length + 1) * (wRad + 5) ^ 2 := by
        nlinarith only [h2, hPos]
      have hL1 : 50 * (keys.length + (PrivateRadixTableCm.table wRad certs req.length).length + 1) * (wRad + 1 + 2) ^ 2 ≤
          50 * (keys.length + wide.length + narrow.length + main.length + 1) * (wRad + 1 + 2) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 h1)
      omega
    unfold DescendantInstalledRadixMaskCm.fee DescendantRadixQueriesCm.fee PrivateRadixTableCm.price
    dsimp only
    change
      (Walk.price plainFast.code (PrivateRadixQueriesCm.plainRoom wRad) req.length + 1 +
          Tickets.price wRad keys.length + 1 +
          (PrivateRadixTableCm.certTime M certs.length + 1 +
            ((BitTape.input wRad (certs.map PrivateRadixTableCm.primeRow)).length + 1) + 1 +
            (3 * (Tickets.plain wRad keys).length + 4) + 1 +
            (PrivateRadixBoundaryCm.price wRad keys.length + 1 +
              ((BitTape.input wRad (PrivateRadixTableCm.boundaryRows req.length)).length +
                (BitTape.input wRad (certs.map PrivateRadixTableCm.primeRow)).length + 1)) + 1 +
            (wRad * (3 * (BitTape.input wRad (PrivateRadixTableCm.rawRows certs req.length)).length + 3) + 1))) + 1 +
        Lookup.price wRad 1 keys.length (PrivateRadixTableCm.table wRad certs req.length).length + 1 +
        PrivateCompletionRegroupCm.price wRad
          (PrivateCompletionRegroupCm.groupedReplies (DescendantInstalledRadixMaskCm.observations certs req) 0) ≤ _
    have hWkEq : Walk.price plainFast.code (PrivateRadixQueriesCm.plainRoom wRad) req.length =
        Walk.price plainFast.code (PrivateRadixQueriesCm.plainRoom wRad) main.length := by rw [hReqLen]
    omega
  have hQual : SuccessfulDescendantMaskCm.qualifyFee (batch (HistoryDemandSurveyCm.mainFrame firstLo firstHi) main)
      (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req) M ≤
      Walk.price MainOutcomeBitsCm.program M main.length +
      20 * (main.length * (mainFrameW + 1)) + 40 * main.length + (13 * main.length + 4 * main.length.size) + 100 := by
    unfold SuccessfulDescendantMaskCm.qualifyFee
    dsimp only
    have hFL : (MainOutcomeBitsCm.flags main).length = main.length := by simp [MainOutcomeBitsCm.flags]
    have hDL : (DescendantMaskCountCm.decisions certs req).length = main.length := by
      simp [DescendantMaskCountCm.decisions, req, CappedPrivateDescendantDemandCm.requests]
    have hCL : (List.zipWith (· && ·) (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req)).length = main.length := by
      rw [List.length_zipWith, hFL, hDL, min_self]
    have hCntLe : (List.zipWith (· && ·) (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req)).count true ≤ main.length :=
      List.count_le_length.trans hCL.le
    have hCdLe : Countdown.work ((List.zipWith (· && ·) (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req)).count true) 0 ≤
        13 * main.length + 4 * main.length.size := by
      have h1 := Countdown.work_le ((List.zipWith (· && ·) (MainOutcomeBitsCm.flags main) (DescendantMaskCountCm.decisions certs req)).count true) 0
      have h2 := Nat.size_le_size hCntLe
      simp only [Nat.add_zero] at h1
      omega
    rw [hFL, hDL, hCL]
    omega
  unfold wideErasureCostCap
  dsimp only
  omega

/-! ### Section S4.8. Generic Quadratic-Sum Rate Lemma for `fieldExecSum` & `crtBillCap` -/

/-- If a per-field cost `f q` is bounded by `C_lin + C_q * (L q + 1) ^ 2` where `∑_q L q ≤ L_tot`,
then `∑_{q ∈ qs} f q ≤ qs.length * (C_lin + 2 * C_q) + 2 * C_q * L_tot ^ 2`!
With `qs.length : Rate η`, `C_lin : Rate b`, `C_q : Rate 0`, and `L_tot : Rate b`, this immediately
yields `Rate (max (b + η) (2 * b))` — strictly `Rate (2 * b)` whenever `η ≤ b`! -/
theorem sum_field_quad_plus_lin_le {α : Type*} (qs : List α) (f L : α → ℕ)
    (C_lin C_q L_tot : ℕ)
    (hEach : ∀ q ∈ qs, f q ≤ C_lin + C_q * (L q + 1) ^ 2)
    (hSumL : (qs.map L).sum ≤ L_tot) :
    (qs.map f).sum ≤ qs.length * (C_lin + 2 * C_q) + 2 * C_q * L_tot ^ 2 := by
  have h1 : (qs.map f).sum ≤ (qs.map (fun q => C_lin + C_q * (L q + 1) ^ 2)).sum := by
    induction qs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hEach a List.mem_cons_self
      have htl := ih (fun q hq => hEach q (List.mem_cons_of_mem _ hq))
        (le_trans (by simp) hSumL)
      omega
  have hSq : ∀ n : ℕ, (n + 1) ^ 2 ≤ 2 * n ^ 2 + 2 := by
    intro n; nlinarith
  have h2 : (qs.map (fun q => C_lin + C_q * (L q + 1) ^ 2)).sum ≤
      qs.length * (C_lin + 2 * C_q) + 2 * C_q * (qs.map (fun q => (L q) ^ 2)).sum := by
    clear h1 hEach hSumL
    induction qs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hA : C_q * (L a + 1) ^ 2 ≤ 2 * C_q * (L a) ^ 2 + 2 * C_q := by
        have := Nat.mul_le_mul_left C_q (hSq (L a)); linarith
      nlinarith
  have h3 : (qs.map (fun q => (L q) ^ 2)).sum ≤ L_tot ^ 2 := by
    have hSqSum := sum_sq_le_sq_sum (qs.map L)
    simp only [List.map_map, Function.comp_def] at hSqSum
    exact hSqSum.trans (Nat.pow_le_pow_left hSumL 2)
  have h4 := Nat.mul_le_mul_left (2 * C_q) h3
  omega

/-- Corresponding `Rate a` theorem for `sum_field_quad_plus_lin_le`: whenever `b + η ≤ a` and `2 * b ≤ a`,
any per-field cost `f q ≤ C_lin + C_q * (L q + 1)^2` with `∑ L q ≤ L_tot` has `Rate a`! -/
theorem sum_field_quad_plus_lin_rate {X : ℕ → Type} {α : ∀ N, X N → Type*}
    {a b η : ℝ} (hb : 0 ≤ b) (_hη : 0 ≤ η) (h2b : 2 * b ≤ a) (hbη : b + η ≤ a)
    (qs : ∀ N (x : X N), List (α N x))
    (f L : ∀ N (x : X N), α N x → ℕ)
    (C_lin C_q L_tot : Cost X)
    (hQs : Rate η (fun N x => (qs N x).length))
    (hLin : Rate b C_lin)
    (hQ : Rate 0 C_q)
    (hTot : Rate b L_tot)
    (hBound : ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      (∀ q ∈ qs N x, f N x q ≤ C_lin N x + C_q N x * (L N x q + 1) ^ 2) ∧
      ((qs N x).map (L N x)).sum ≤ L_tot N x) :
    Rate a (fun N x => ((qs N x).map (f N x)).sum) := by
  let c := Rate.c (X := X)
  have hT1 : Rate a (fun N x => (qs N x).length * (C_lin N x + 2 * C_q N x)) :=
    (hQs.mul (hLin.add (((c 2).left hQ).widen hb))).widen (by linarith)
  have hTotSq : Rate (2 * b) (fun N x => (L_tot N x) ^ 2) :=
    ((hTot.mul hTot).widen (by linarith)).mono (Eventually.of_forall fun N x => by rw [pow_two])
  have hT2 : Rate a (fun N x => 2 * C_q N x * (L_tot N x) ^ 2) :=
    (((c 2).left hQ).left hTotSq).widen h2b
  exact (hT1.add hT2).mono (by
    filter_upwards [hBound] with N hN x
    exact sum_field_quad_plus_lin_le (qs N x) (f N x) (L N x) (C_lin N x) (C_q N x) (L_tot N x)
      (hN x).1 (hN x).2)

/-- `Rate 0` bound on `BitTape.TreeIO.bill` whenever the program is fixed and input/output/steps are `Rate 0`. -/
theorem treeIO_bill_rate0 {X : ℕ → Type} (p : T) (x y : ∀ N, X N → T) (flag : Bool) (steps : Cost X)
    (hx : Rate 0 (fun N a => width (x N a)))
    (hy : Rate 0 (fun N a => width (y N a)))
    (hs : Rate 0 steps) :
    Rate 0 (fun N a => TreeIO.bill p (x N a) (y N a) flag (steps N a)) := by
  let c := Rate.c (X := X)
  have hG : Rate 0 (fun N a => 40 * width (x N a) + 40 * width (y N a) + steps N a + 40) :=
    ((((c 40).left hx).add ((c 40).left hy)).add hs).add (c 40)
  exact ((TreeIO.cubic_rate p hG).widen (by norm_num)).mono (Eventually.of_forall fun N a => by
    exact TreeIO.cubic_bound p (x N a) (y N a) flag (steps N a)
      (40 * width (x N a) + 40 * width (y N a) + steps N a + 40) le_rfl)

end Wave3GConcreteGoldenMasterCloseWorkCm

#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.exactLedgersFit
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.exactDriverWorkFit

#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.screensFlags_eq_of_common
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.preTrimSource_of_screens_read_flags

#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.answerCeiling_scale_sq
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.successfulDescendantMask_origin_indep

#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.sum_sq_le_sq_sum
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.sum_selected_atoms_le
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.peelStepMax_le_of_prefix_bounds
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.two_pow_max_field_deg_rate0
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.productRun_quad_le
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.stage4TotalStagesWorkCap_fits_publicBudget_eventual
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.bandPrepWorkCap_le
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.wideErasureCostCap_rate
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.wideErasureCost_le
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.sum_field_quad_plus_lin_rate
#print axioms Wave3GConcreteGoldenMasterCloseWorkCm.treeIO_bill_rate0
