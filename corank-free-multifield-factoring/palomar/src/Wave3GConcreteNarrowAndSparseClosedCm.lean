/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalGeneratedRoomCm
public import WideEnumeratedCofinalPlanCm
public import RetimedWideGeometryCm
public import Wave3GSparseQuotaInstCm
public import Wave3GConcreteSparseStageCm
public import Wave3GNarrowBandDebitCm
public import Wave3GPhaseFaultsCm
public import CofinalPrivateSizeRatesCm

@[expose] public section

noncomputable section
namespace Wave3GConcreteNarrowAndSparseClosedCm

open BitTape Filter
open Coppersmith
open FixedCofinalParametersCm (Parameters)
open RationalBandSpecsCm (value)

set_option autoImplicit false
set_option maxRecDepth 39000
set_option maxHeartbeats 4500000

/-! ## 1. Wide schedule bounds from the room -/

theorem room_wide_rates_bounds {target : ℝ} {g : ℕ}
    (room : CofinalGeneratedRoomCm.Room target g)
    (column : FixedCofinalParametersCm.Parameters) (margin : ℚ)
    (mp : 0 < (margin : ℝ)) (hm10000 : (margin : ℝ) ≤ 1 / 10000)
    (colEq : RationalBandSpecsCm.value column.base = room.common) :
    let rates := WideEnumeratedCofinalPlanCm.rates column margin
    (rates.rational : ℝ) = RetimedWideGeometryCm.rationalCap ∧
    (95 / 100 : ℝ) ≤ (rates.base : ℝ) ∧
    (rates.base : ℝ) ≤ 24 / 25 ∧
    0 < (rates.reserve : ℝ) ∧
    (rates.reserve : ℝ) ≤ 1 / 10000 := by
  intro rates
  have hrat : (rates.rational : ℝ) = RetimedWideGeometryCm.rationalCap := by
    simp [rates, WideEnumeratedCofinalPlanCm.rates,
      WideEnumeratedContextPlanCm.selectedRates, RetimedWideGeometryCm.rationalCap]
  have hres : (rates.reserve : ℝ) = (margin : ℝ) := by
    simp [rates, WideEnumeratedCofinalPlanCm.rates,
      WideEnumeratedContextPlanCm.selectedRates]
  have hbase : (rates.base : ℝ) = (room.common : ℝ) := by
    simp only [rates, WideEnumeratedCofinalPlanCm.rates,
      WideEnumeratedContextPlanCm.selectedRates]
    have hq : (CofinalCommonBaseCm.query column 1 (by decide)).main.a =
        column.base.numerator := rfl
    have hq' : (CofinalCommonBaseCm.query column 1 (by decide)).main.b =
        column.base.denominator := rfl
    rw [hq, hq']
    have hval : (ScheduledThresholdCm.coefficient column.base.numerator
        column.base.denominator : ℝ) = RationalBandSpecsCm.value column.base := by
      unfold ScheduledThresholdCm.coefficient RationalBandSpecsCm.value
      rfl
    rw [hval, colEq]
  have hlo : (95 / 100 : ℝ) ≤ (rates.base : ℝ) := by
    rw [hbase]
    have h1 : (Coppersmith.b_copp : ℝ) < (room.narrow : ℝ) := room.narrowLower
    have h2 : (room.narrow : ℝ) < (room.common : ℝ) := room.wider
    have h3 : (95 / 100 : ℝ) ≤ (Coppersmith.b_copp : ℝ) := by
      linarith [Coppersmith.b_copp_bounds.1]
    linarith
  have hhi : (rates.base : ℝ) ≤ 24 / 25 := by
    rw [hbase]
    exact room.commonCap
  refine ⟨hrat, hlo, hhi, ?_, ?_⟩
  · rw [hres]; exact mp
  · rw [hres]; exact hm10000

/-! ## 2. Sparse quota from the room -/

theorem room_sparse_quota_eventual {X : ℕ → Type} {target : ℝ} {g : ℕ}
    (room : CofinalGeneratedRoomCm.Room target g)
    (column privateRates : FixedCofinalParametersCm.Parameters)
    (colEq : RationalBandSpecsCm.value column.base = room.common)
    (marginBase : (RationalBandSpecsCm.value column.base : ℝ) <
      RationalBandSpecsCm.value privateRates.base)
    (l : ∀ N, X N → PrivateMixedDriverTailCm.Ledger N)
    (F : ∀ N, X N → CofinalActualOddColumnSupportCm.Fields)
    (badCap : BitYBackend.Cost X) (badRate : BitYBackend.Rate 0 badCap)
    (fieldsRate : BitYBackend.Rate (room.auxiliaryCount : ℝ)
      (fun N x => (F N x).narrowFields.card))
    (books : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      64 ≤ N.size ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (F N x).main) ∧
      Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N (F N x).wide) ∧
      (∀ j ∈ (F N x).narrowFields,
        Nonempty (CofinalOddFieldExtrasRateCm.AcceptedBook N ((F N x).narrowField j))) ∧
      (F N x).main.bad.natAbs.size ≤ badCap N x ∧
      (F N x).wide.bad.natAbs.size ≤ badCap N x ∧
      (∀ j ∈ (F N x).narrowFields,
        ((F N x).narrowField j).bad.natAbs.size ≤ badCap N x))
    (physical : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      Nonempty (CofinalActualOddRankSurplusCm.Binding (l N x) (F N x)
        (LatePrivateCutoffs.units (CofinalPrivateSizeRatesCm.B column) N)
        (AuxiliaryPrintedScales.alphabet Coppersmith.kappa_u room.algebraic N)))
    (mainDeg : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      (F N x).main.poly.natDegree ≤ ActualFieldDegree.degree (83 / 100) N)
    (wideDeg : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      (F N x).wide.poly.natDegree ≤
        ActualFieldDegree.degree
          (RetimedWideGeometryCm.degreeRate (CofinalPrivateSizeRatesCm.B column)) N)
    (retained : ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      32 * LatePrivateCutoffs.units (CofinalPrivateSizeRatesCm.B privateRates) N ≤ (l N x).count) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ x : X N,
      CofinalFormedSparseQuotaCm.Quota (l N x).records (l N x).count := by
  have hBcol : (CofinalPrivateSizeRatesCm.B column : ℝ) =
      (RationalBandSpecsCm.value column.base : ℝ) := rfl
  have hBpriv : (CofinalPrivateSizeRatesCm.B privateRates : ℝ) =
      (RationalBandSpecsCm.value privateRates.base : ℝ) := rfl
  have columnPos : 0 < (CofinalPrivateSizeRatesCm.B column : ℝ) := by
    rw [hBcol, colEq]
    have h1 : (Coppersmith.b_copp : ℝ) < (room.narrow : ℝ) := room.narrowLower
    have h2 : (room.narrow : ℝ) < (room.common : ℝ) := room.wider
    have h3 : (95 / 100 : ℝ) ≤ (Coppersmith.b_copp : ℝ) := by
      linarith [Coppersmith.b_copp_bounds.1]
    linarith
  have gap : (CofinalPrivateSizeRatesCm.B column : ℝ) <
      (CofinalPrivateSizeRatesCm.B privateRates : ℝ) := by
    rw [hBcol, hBpriv]
    exact marginBase
  have aPos : 0 < (room.algebraic : ℝ) := by
    have hlow : (room.narrow : ℝ) - Coppersmith.eta_copp < (room.algebraic : ℝ) :=
      room.algebraicLow
    have hnl : (Coppersmith.b_copp : ℝ) < (room.narrow : ℝ) := room.narrowLower
    have heta : Coppersmith.eta_copp + Coppersmith.a_copp = Coppersmith.b_copp :=
      Coppersmith.eta_add_a
    have ha := Coppersmith.a_copp_bounds.1
    linarith
  have reserve : (room.auxiliaryCount : ℝ) + (room.algebraic : ℝ) <
      (CofinalPrivateSizeRatesCm.B privateRates : ℝ) := by
    have hhigh : (room.algebraic : ℝ) + (room.auxiliaryCount : ℝ) <
        (room.narrow : ℝ) - room.margin / 8 := room.algebraicHigh
    have hmpos : 0 < room.margin := room.marginPos
    have hwider : (room.narrow : ℝ) < (room.common : ℝ) := room.wider
    have hcol : (room.common : ℝ) = (RationalBandSpecsCm.value column.base : ℝ) :=
      congrArg (fun q : ℚ => (q : ℝ)) colEq.symm
    have hmb : (RationalBandSpecsCm.value column.base : ℝ) <
        (RationalBandSpecsCm.value privateRates.base : ℝ) := marginBase
    rw [hBpriv]
    linarith
  exact Wave3GSparseQuotaInstCm.quota_of_accepted_books
    columnPos gap aPos reserve l F badCap badRate fieldsRate books physical
    mainDeg wideDeg retained

/-! ## 3. Deterministic unpacking of `anyBandMiss` -/

theorem anyBandMiss_succ_false {m : ℕ}
    (rs : Fin (m + 1) → FairStoppedSuffix.Reader Bool) (bits rem : List Bool)
    (h : (Wave3GAuxiliaryLossCm.anyBandMiss (m + 1) rs).read bits = some (false, rem)) :
    ∃ mid, (rs 0).read bits = some (false, mid) ∧
      (Wave3GAuxiliaryLossCm.anyBandMiss m (fun i => rs i.succ)).read mid =
        some (false, rem) := by
  unfold Wave3GAuxiliaryLossCm.anyBandMiss at h
  rw [FairStoppedSuffix.Reader.execute_bind] at h
  cases h0 : (rs 0).read bits with
  | none => rw [h0] at h; simp at h
  | some p =>
    obtain ⟨b0, mid⟩ := p
    rw [h0] at h
    simp only at h
    rw [FairStoppedSuffix.Reader.execute_bind] at h
    cases h1 : (Wave3GAuxiliaryLossCm.anyBandMiss m (fun i => rs i.succ)).read mid with
    | none => rw [h1] at h; simp at h
    | some q =>
      obtain ⟨brest, rem'⟩ := q
      rw [h1] at h
      simp only at h
      have hpair := Option.some.inj h
      have hb : (b0 || brest) = false := congrArg Prod.fst hpair
      have hrem : rem' = rem := congrArg Prod.snd hpair
      have hb0 : b0 = false := by
        cases b0 <;> simp_all
      have hbrest : brest = false := by
        cases brest <;> simp_all
      subst hb0 hbrest hrem
      exact ⟨mid, rfl, h1⟩

theorem anyBandMiss_false_unpack :
    ∀ (m : ℕ) (rs : Fin m → FairStoppedSuffix.Reader Bool) (bits rem : List Bool),
      (Wave3GAuxiliaryLossCm.anyBandMiss m rs).read bits = some (false, rem) →
      ∃ mid : Fin m → List Bool,
        (∀ i : Fin m, ∃ rem_i, (rs i).read (mid i) = some (false, rem_i)) ∧
        (m = 0 → rem = bits) := by
  intro m
  induction m with
  | zero =>
    intro rs bits rem h
    refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro _
      simp [Wave3GAuxiliaryLossCm.anyBandMiss] at h
      exact (congrArg Prod.snd (Option.some.inj h)).symm
  | succ m ih =>
    intro rs bits rem h
    obtain ⟨mid, h0, hrest⟩ := anyBandMiss_succ_false rs bits rem h
    obtain ⟨mid', hmid', _⟩ := ih (fun i => rs i.succ) mid rem hrest
    refine ⟨Fin.cons bits mid', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨mid, by simpa using h0⟩
      · intro j
        obtain ⟨r, hr⟩ := hmid' j
        exact ⟨r, by simpa using hr⟩
    · intro hne
      exact absurd hne (Nat.succ_ne_zero m)

end Wave3GConcreteNarrowAndSparseClosedCm

#print axioms Wave3GConcreteNarrowAndSparseClosedCm.room_wide_rates_bounds
#print axioms Wave3GConcreteNarrowAndSparseClosedCm.room_sparse_quota_eventual
#print axioms Wave3GConcreteNarrowAndSparseClosedCm.anyBandMiss_succ_false
#print axioms Wave3GConcreteNarrowAndSparseClosedCm.anyBandMiss_false_unpack
