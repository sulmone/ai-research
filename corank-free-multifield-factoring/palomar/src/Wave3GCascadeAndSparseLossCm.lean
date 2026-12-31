/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GScreenAndPoolLossCm
public import CofinalMainOversampleChargeCm
public import CofinalWideFirstMainSurplusCm
public import MainOutcomeBitsCm
public import Wave3GConstantBatch
public import CofinalPrivateOversampleEligibleCm
public import WideReachedStockLiveCm
public import CofinalMainCappedPrefixDebitCm

@[expose] public section

noncomputable section
namespace Wave3GCascadeAndSparseLossCm

open BitTape BitXCode Filter Real IntegerInputScales
open PrivateVirtualUniform (prob prob_false prob_mono prob_prod prob_equiv prob_or)
open CofinalIdealWinningFloorCm (Seeded Word readEvent)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open FairStoppedSuffix (Reader)

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000

/-- (1) Cascade relative loss union bound: the screen-missing event and the
eligible-row Main-cascade event together cost at most `1/10` of the admitted
mass, matching `Wave3GConstantBatch.phasePrice .cascade`. -/
theorem cascade_relative
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {Bpriv ζ : ℚ} (bp : (0 : ℝ) < Bpriv) (zp : (0 : ℝ) < ζ)
    (zSmall : (ζ : ℝ) ≤ 1 / 4000)
    (rawSmall : (Wave3GPrivateTenCenteredVisit.rawRate Bpriv ζ : ℝ) < 3) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N →
      ∀ {k before fresh : ℕ} {A : Type*}
        (prefixReader : KalaiCompositeRow.Classes u v × (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiCompositeRow.Classes u v) → FairStoppedSuffix.Reader A)
        (next : KalaiCompositeRow.Classes u v × (Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiCompositeRow.Classes u v) → A → Option (Wave3GScreenAndPoolLossCm.EligibleJob (u * v) k))
        (admit cascadeFault : CofinalIdealWinningFloorCm.Seeded (KalaiCompositeRow.Classes u v) (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) (before + fresh) → Prop),
        (∀ (I : KalaiClassLaw.Reduced (u * v))
          (draws : Fin (Wave3GPrivateTenCenteredVisit.raw (u * v) Bpriv ζ) → KalaiClassLaw.Reduced (u * v)),
          (CofinalPrivateScreenDebitCm.missing rh cg I draws).depth ≤ before) →
        (∀ y, (prefixReader y).depth ≤ before) →
        (∀ y a j, next y a = some j → Wave3GScreenAndPoolLossCm.EligiblePaid j fresh) →
        (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * IntegerInputScales.H (u * v)) ≤ PrivateVirtualUniform.prob admit →
        (∀ x, admit x → cascadeFault x →
          CofinalIdealWinningFloorCm.readEvent
            (CofinalPrivateScreenDebitCm.missing rh cg
              (KalaiCompositeRow.classEquiv.symm x.1)
              (fun i => KalaiCompositeRow.classEquiv.symm (x.2.1 i)))
            (fun flag => flag = true) (List.ofFn x.2.2) ∨
          Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh ((x.1, x.2.1), x.2.2)) →
        PrivateVirtualUniform.prob (fun x => admit x ∧ cascadeFault x) ≤
          Wave3GConstantBatch.phasePrice .cascade * PrivateVirtualUniform.prob admit := by
  filter_upwards [Wave3GScreenAndPoolLossCm.screen_missing_relative rh cg bp zp zSmall rawSmall,
    Wave3GScreenAndPoolLossCm.eligible_main_relative zSmall]
    with N screenBound eligibleBound
  intro u v _ _ _ hN k before fresh A prefixReader next admit cascadeFault
    screenFits prefixFits paid floor covered
  subst hN
  -- Reassociate the seeded experiment to `(Classes × draws) × Word`.
  let e := (Equiv.prodAssoc (Classes u v) (Fin (raw (u * v) Bpriv ζ) → Classes u v)
    (Word (before + fresh))).symm
  -- Screen-missing part.
  have screenPart :
      prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
        admit x ∧
        readEvent
          (CofinalPrivateScreenDebitCm.missing rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i)))
          (fun flag => flag = true) (List.ofFn x.2.2)) ≤
        (1 / 100 : ℝ) * prob admit :=
    screenBound u v rfl before fresh admit screenFits floor
  -- Eligible-observed part.
  have eligiblePart :
      prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
        admit x ∧
        Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh ((x.1, x.2.1), x.2.2)) ≤
        (1 / 20 : ℝ) * prob admit := by
    let admit' : (Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) × Word (before + fresh) → Prop :=
      fun y => admit (e.symm y)
    have admitEq : prob admit = prob admit' := by
      simpa [admit', e] using prob_equiv e admit'
    have floor' : (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) ≤ prob admit' := by
      rwa [← admitEq]
    have h := eligibleBound prefixReader next admit'
      (Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh)
      prefixFits paid floor' (fun _ _ hmiss => hmiss)
    have reassoc := prob_equiv e (fun y : (Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) ×
        Word (before + fresh) =>
      admit' y ∧
      Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh y)
    change prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
      admit x ∧
      Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh ((x.1, x.2.1), x.2.2)) = _ at reassoc
    rw [reassoc, ← admitEq] at *
    exact h
  -- Union bound.
  have mono : prob (fun x => admit x ∧ cascadeFault x) ≤
      prob (fun x => admit x ∧
        (readEvent
          (CofinalPrivateScreenDebitCm.missing rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i)))
          (fun flag => flag = true) (List.ofFn x.2.2) ∨
        Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh ((x.1, x.2.1), x.2.2))) := by
    refine prob_mono (p := fun x => admit x ∧ cascadeFault x) (q := fun x => admit x ∧ _) ?_
    intro x hx
    exact ⟨hx.1, covered x hx.1 hx.2⟩
  have split : prob (fun x => admit x ∧
        (readEvent
          (CofinalPrivateScreenDebitCm.missing rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i)))
          (fun flag => flag = true) (List.ofFn x.2.2) ∨
        Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh ((x.1, x.2.1), x.2.2))) ≤
      prob (fun x => admit x ∧
        readEvent
          (CofinalPrivateScreenDebitCm.missing rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i)))
          (fun flag => flag = true) (List.ofFn x.2.2)) +
      prob (fun x => admit x ∧
        Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh ((x.1, x.2.1), x.2.2)) := by
    refine (prob_mono (p := fun x => admit x ∧ _) (q := fun x =>
      (admit x ∧ readEvent _ _ _) ∨ (admit x ∧ _)) ?_).trans
      (prob_or (p := fun x => admit x ∧
        readEvent
          (CofinalPrivateScreenDebitCm.missing rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i)))
          (fun flag => flag = true) (List.ofFn x.2.2))
      (q := fun x => admit x ∧
        Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh ((x.1, x.2.1), x.2.2)))
    intro x hx
    rcases hx.2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, h⟩
  have price : Wave3GConstantBatch.phasePrice .cascade = (1 / 10 : ℝ) := by
    norm_num [Wave3GConstantBatch.phasePrice]
  have nonneg : (0 : ℝ) ≤ prob admit :=
    (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v))).trans floor
  calc
    prob (fun x => admit x ∧ cascadeFault x)
        ≤ prob (fun x => admit x ∧ _) := mono
    _ ≤ prob (fun x => admit x ∧ readEvent _ _ _) +
        prob (fun x => admit x ∧ Wave3GScreenAndPoolLossCm.eligibleObserved prefixReader next before fresh ((x.1, x.2.1), x.2.2)) := split
    _ ≤ (1 / 100 : ℝ) * prob admit + (1 / 20 : ℝ) * prob admit := add_le_add screenPart eligiblePart
    _ = (3 / 50 : ℝ) * prob admit := by ring
    _ ≤ (1 / 10 : ℝ) * prob admit := by
      have : (3 / 50 : ℝ) ≤ 1 / 10 := by norm_num
      exact mul_le_mul_of_nonneg_right this nonneg
    _ = Wave3GConstantBatch.phasePrice .cascade * prob admit := by rw [price]

/-- Keep only the records whose outcome flag is `true`, capped at `cap`. -/
def trimmedRecords {N : ℕ} (cap : ℕ) (rs : List (CappedPrivateDescendantDemandCm.Record N)) :
    List (CappedPrivateDescendantDemandCm.Record N) :=
  ((rs.zip (MainOutcomeBitsCm.flags rs)).filter Prod.snd).take cap |>.map Prod.fst

private theorem flags_trimmed_aux {N : ℕ} (cap : ℕ)
    (rs : List (CappedPrivateDescendantDemandCm.Record N)) :
    (MainOutcomeBitsCm.flags (trimmedRecords cap rs)).count true =
      min cap ((MainOutcomeBitsCm.flags rs).count true) := by
  induction rs generalizing cap with
  | nil =>
    simp [trimmedRecords, MainOutcomeBitsCm.flags]
  | cons r rest ih =>
    -- `flags (r :: rest) = successful r.2 :: flags rest`.
    have hflags : MainOutcomeBitsCm.flags (r :: rest) =
        MainOutcomeBitsCm.successful r.2 :: MainOutcomeBitsCm.flags rest := rfl
    cases hb : MainOutcomeBitsCm.successful r.2 with
    | false =>
      -- The head record is filtered out.
      have htrim : trimmedRecords cap (r :: rest) = trimmedRecords cap rest := by
        simp [trimmedRecords, hflags, hb]
      rw [htrim, ih cap]
      simp [hflags, hb]
    | true =>
      cases cap with
      | zero =>
        simp [trimmedRecords, MainOutcomeBitsCm.flags]
      | succ cap' =>
        have htrim : trimmedRecords (cap' + 1) (r :: rest) =
            r :: trimmedRecords cap' rest := by
          simp [trimmedRecords, hflags, hb]
        rw [htrim]
        have hflags' : MainOutcomeBitsCm.flags (r :: trimmedRecords cap' rest) =
            true :: MainOutcomeBitsCm.flags (trimmedRecords cap' rest) := by
          change MainOutcomeBitsCm.successful r.2 :: MainOutcomeBitsCm.flags (trimmedRecords cap' rest) = _
          rw [hb]
        rw [hflags', List.count_cons_self, ih cap', hflags, hb, List.count_cons_self]
        omega

private theorem all_successful_trimmed {N : ℕ} :
    ∀ (l : List (CappedPrivateDescendantDemandCm.Record N)) (c : ℕ),
      ∀ x ∈ trimmedRecords c l, MainOutcomeBitsCm.successful x.2 = true := by
  intro l
  induction l with
  | nil => intro c x hx; simp [trimmedRecords] at hx
  | cons y ys ihy =>
    intro c x hx
    cases hy : MainOutcomeBitsCm.successful y.2 with
    | false =>
      have : trimmedRecords c (y :: ys) = trimmedRecords c ys := by
        simp [trimmedRecords, MainOutcomeBitsCm.flags, hy]
      rw [this] at hx
      exact ihy c x hx
    | true =>
      cases c with
      | zero => simp [trimmedRecords] at hx
      | succ c' =>
        have : trimmedRecords (c' + 1) (y :: ys) = y :: trimmedRecords c' ys := by
          simp [trimmedRecords, MainOutcomeBitsCm.flags, hy]
        rw [this] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hy
        · exact ihy c' x hx'

private theorem length_eq_count_of_all_successful {N : ℕ} :
    ∀ (l : List (CappedPrivateDescendantDemandCm.Record N)),
      (∀ x ∈ l, MainOutcomeBitsCm.successful x.2 = true) →
      l.length = (MainOutcomeBitsCm.flags l).count true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons r rest ih =>
    intro hall
    have hr : MainOutcomeBitsCm.successful r.2 = true := hall r (by simp)
    have hrest : ∀ x ∈ rest, MainOutcomeBitsCm.successful x.2 = true :=
      fun x hx => hall x (by simp [hx])
    have hflags : MainOutcomeBitsCm.flags (r :: rest) =
        true :: MainOutcomeBitsCm.flags rest := by
      change MainOutcomeBitsCm.successful r.2 :: MainOutcomeBitsCm.flags rest = _
      rw [hr]
    rw [hflags, List.count_cons_self, List.length_cons, ih hrest]

theorem trimmed_length_and_flags {N : ℕ} (cap : ℕ)
    (rs : List (CappedPrivateDescendantDemandCm.Record N))
    (enough : cap ≤ (MainOutcomeBitsCm.flags rs).count true) :
    (trimmedRecords cap rs).length = cap ∧
      (MainOutcomeBitsCm.flags (trimmedRecords cap rs)).count true = cap := by
  have hcount := flags_trimmed_aux cap rs
  rw [Nat.min_eq_left enough] at hcount
  refine ⟨?_, hcount⟩
  rw [length_eq_count_of_all_successful (trimmedRecords cap rs) (all_successful_trimmed rs cap), hcount]

private theorem mem_trimmedRecords {N : ℕ} :
    ∀ (rs : List (CappedPrivateDescendantDemandCm.Record N)) (cap : ℕ)
      {x : CappedPrivateDescendantDemandCm.Record N},
      x ∈ trimmedRecords cap rs → x ∈ rs := by
  intro rs
  induction rs with
  | nil =>
    intro cap x hx
    simp [trimmedRecords] at hx
  | cons y ys ih =>
    intro cap x hx
    cases hy : MainOutcomeBitsCm.successful y.2 with
    | false =>
      have : trimmedRecords cap (y :: ys) = trimmedRecords cap ys := by
        simp [trimmedRecords, MainOutcomeBitsCm.flags, hy]
      rw [this] at hx
      exact List.mem_cons_of_mem y (ih cap hx)
    | true =>
      cases cap with
      | zero => simp [trimmedRecords] at hx
      | succ cap' =>
        have : trimmedRecords (cap' + 1) (y :: ys) = y :: trimmedRecords cap' ys := by
          simp [trimmedRecords, MainOutcomeBitsCm.flags, hy]
        rw [this] at hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem y (ih cap' hx')

theorem trimmed_rational_primes {N : ℕ} (cap : ℕ)
    (rs : List (CappedPrivateDescendantDemandCm.Record N))
    (hp : WideReachedStockLiveCm.RationalPrimes rs) :
    WideReachedStockLiveCm.RationalPrimes (trimmedRecords cap rs) := by
  intro i rows hmem r hr a ha f hf
  exact hp i rows (mem_trimmedRecords rs cap hmem) r hr a ha f hf

theorem trimmed_paired_receipts {N : ℕ} (lo hi cap : ℕ)
    (rs : List (CappedPrivateDescendantDemandCm.Record N))
    (ss : List (InitialMainSignedLedgerCm.ReachedRow N))
    (paired : ss.map (InitialMainSignedLedgerCm.ReachedRow.receipt lo hi) =
      rs.map (CappedPrivateDescendantDemandCm.frame lo hi)) :
    let picked := (((ss.zip (MainOutcomeBitsCm.flags rs)).filter Prod.snd).take cap).map Prod.fst
    picked.map (InitialMainSignedLedgerCm.ReachedRow.receipt lo hi) =
      (trimmedRecords cap rs).map (CappedPrivateDescendantDemandCm.frame lo hi) := by
  dsimp only
  -- Generalize over `cap` and prove by induction on `ss` and `rs`.
  have key : ∀ (ss : List (InitialMainSignedLedgerCm.ReachedRow N))
      (rs : List (CappedPrivateDescendantDemandCm.Record N)) (c : ℕ),
      ss.map (InitialMainSignedLedgerCm.ReachedRow.receipt lo hi) =
        rs.map (CappedPrivateDescendantDemandCm.frame lo hi) →
      ((((ss.zip (MainOutcomeBitsCm.flags rs)).filter Prod.snd).take c).map Prod.fst).map
          (InitialMainSignedLedgerCm.ReachedRow.receipt lo hi) =
        (trimmedRecords c rs).map (CappedPrivateDescendantDemandCm.frame lo hi) := by
    intro ss
    induction ss with
    | nil =>
      intro rs c h
      cases rs with
      | nil => simp [trimmedRecords]
      | cons r rest =>
        simp at h
    | cons s ss' ih =>
      intro rs c h
      cases rs with
      | nil =>
        simp at h
      | cons r rest =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨hhead, htail⟩ := h
        have hflags : MainOutcomeBitsCm.flags (r :: rest) =
            MainOutcomeBitsCm.successful r.2 :: MainOutcomeBitsCm.flags rest := rfl
        cases hb : MainOutcomeBitsCm.successful r.2 with
        | false =>
          have htrim : trimmedRecords c (r :: rest) = trimmedRecords c rest := by
            simp [trimmedRecords, hflags, hb]
          rw [htrim]
          have hzip : (s :: ss').zip (MainOutcomeBitsCm.flags (r :: rest)) =
              (s, false) :: ss'.zip (MainOutcomeBitsCm.flags rest) := by
            simp [hflags, hb]
          rw [hzip]
          simp only [List.filter_cons]
          exact ih rest c htail
        | true =>
          cases c with
          | zero =>
            simp [trimmedRecords]
          | succ c' =>
            have htrim : trimmedRecords (c' + 1) (r :: rest) =
                r :: trimmedRecords c' rest := by
              simp [trimmedRecords, hflags, hb]
            rw [htrim]
            have hzip : (s :: ss').zip (MainOutcomeBitsCm.flags (r :: rest)) =
                (s, true) :: ss'.zip (MainOutcomeBitsCm.flags rest) := by
              simp [hflags, hb]
            rw [hzip]
            simp only [List.filter_cons, ite_true, List.take_succ_cons, List.map_cons,
              List.cons.injEq]
            refine ⟨hhead, ?_⟩
            exact ih rest c' htail
  exact key ss rs cap paired

theorem oversample_trimmed_surplus {N : ℕ} (mask : Wave3GPrivateTenMask.Mask N)
    (lo hi columns : ℕ) (rows : List (CappedPrivateDescendantSlotCm.Row N))
    (rs : List (CappedPrivateDescendantDemandCm.Record N))
    (len : rs.length = rows.length)
    (paid : CofinalMainCappedPrefixDebitCm.charged
      (fun row => CofinalPrivateOversampleEligibleCm.representedRow mask row.retained)
      rows (rs.map (CappedPrivateDescendantDemandCm.frame lo hi)) = 0)
    (noFactor : MainFactorPickCm.first rs = none)
    (quota64 : 64 * columns ≤
      CofinalPrivateOversampleEligibleCm.tally mask
        (rows.map CappedPrivateDescendantSlotCm.Row.retained)) :
    (trimmedRecords (64 * columns) rs).length = 64 * columns ∧
      48 * columns ≤
        (MainOutcomeBitsCm.flags (trimmedRecords (64 * columns) rs)).count true := by
  have success := CofinalMainOversampleChargeCm.successful mask lo hi rows rs len paid noFactor
  have enough : 64 * columns ≤ (MainOutcomeBitsCm.flags rs).count true :=
    quota64.trans success
  obtain ⟨hlen, hcount⟩ := trimmed_length_and_flags (64 * columns) rs enough
  refine ⟨hlen, ?_⟩
  rw [hcount]
  omega

end Wave3GCascadeAndSparseLossCm

#print axioms Wave3GCascadeAndSparseLossCm.cascade_relative
#print axioms Wave3GCascadeAndSparseLossCm.trimmed_length_and_flags
#print axioms Wave3GCascadeAndSparseLossCm.trimmed_rational_primes
#print axioms Wave3GCascadeAndSparseLossCm.trimmed_paired_receipts
#print axioms Wave3GCascadeAndSparseLossCm.oversample_trimmed_surplus
