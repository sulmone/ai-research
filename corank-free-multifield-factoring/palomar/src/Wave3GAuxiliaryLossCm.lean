/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalWideFirstFieldLawCm
public import CofinalWideFirstErasureLawCm
public import CofinalWideFirstErasureRelativeCm
public import IntegerInputScales
public import OriginalWeightedExcess
public import BitYSparseRate
public import CofinalMainCascadeDebitCm
public import Wave3GConstantBatch
public import CofinalIdealWinningFloorCm
import all IntegerInputScales
import all OriginalWeightedExcess
import all BitYSparseRate

@[expose] public section

noncomputable section
namespace Wave3GAuxiliaryLossCm

open Filter Real
open FairStoppedSuffix (Reader)
open PrivateVirtualUniform (prob prob_mono prob_or indicator)
open scoped Topology Classical

set_option autoImplicit false
set_option maxRecDepth 38000
set_option maxHeartbeats 8500000

/-! ## 1. Eventual numeric allowance for Wide-first short-erasure -/

theorem wide_erasure_allowance :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ {width : ℕ},
      width ≤ ⌊(IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25)⌋₊ →
      4 * (width : ℝ) * ((IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24) +
        1 / (MainInternalDepthFirst.budgetScale N : ℝ)) ≤ (1 / 20 : ℝ) := by
  filter_upwards [IntegerInputScales.schedule 0,
    OriginalWeightedExcess.reserveTop.eventually_ge_atTop (2 ^ 26 : ℝ),
    BitYSparse.outer_width (by norm_num : (0 : ℝ) < 1),
    InputDegreeScale.sizeTop.eventually_ge_atTop 20] with N hSch hBbig hOut size20
  intro width hwidth
  obtain ⟨hD8M, hL16, _, _, hB1, _, hL16H, hBLog, _, _⟩ := hSch
  have hD1 : (1 : ℝ) ≤ IntegerInputScales.D N := by linarith
  have hD0 : (0 : ℝ) < IntegerInputScales.D N := by linarith
  have hCapNN : (0 : ℝ) ≤ (IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25) :=
    Real.rpow_nonneg hD0.le _
  have hwidth_le : (width : ℝ) ≤ (IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25) :=
    (Nat.le_floor_iff hCapNN).mp hwidth
  have hterm1 : 4 * (width : ℝ) *
      (IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24) ≤ 1 / 40 := by
    have hnn : 0 ≤ (IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24) :=
      Real.rpow_nonneg hD0.le _
    have hmul : 4 * (width : ℝ) * (IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24) ≤
        4 * ((IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25) *
          (IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24)) := by
      nlinarith [hwidth_le, hnn]
    rw [← Real.rpow_add hD0] at hmul
    have hexp : IntegerInputScales.B N / 2 ^ 25 + -IntegerInputScales.B N / 2 ^ 24 ≤ -2 := by
      linarith [hBbig]
    have hpow : (IntegerInputScales.D N) ^
        (IntegerInputScales.B N / 2 ^ 25 + -IntegerInputScales.B N / 2 ^ 24) ≤
        (IntegerInputScales.D N) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hD1 hexp
    have hD2 : (IntegerInputScales.D N) ^ (-2 : ℝ) ≤ 1 / 1000000 := by
      have hsq : (1000000 : ℝ) ≤ (IntegerInputScales.D N) ^ 2 := by nlinarith [hD8M]
      rw [Real.rpow_neg hD0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hsq
    linarith [hmul, hpow, hD2]
  have hterm2 : 4 * (width : ℝ) * (1 / (MainInternalDepthFirst.budgetScale N : ℝ)) ≤ 1 / 40 := by
    have hLogNN : 0 ≤ Real.log (IntegerInputScales.D N) := Real.log_nonneg hD1
    have hL1 : (1 : ℝ) ≤ IntegerInputScales.L N := by linarith
    have hL5_16 : (IntegerInputScales.L N) ^ 5 ≤ (IntegerInputScales.L N) ^ 16 :=
      pow_le_pow_right₀ hL1 (by decide)
    have hExpArg : IntegerInputScales.B N / 2 ^ 25 * Real.log (IntegerInputScales.D N) ≤
        1 * IntegerInputScales.H N := by
      have h1 : IntegerInputScales.B N / 2 ^ 25 * Real.log (IntegerInputScales.D N) ≤
          8 * IntegerInputScales.B N * Real.log (IntegerInputScales.D N) := by
        have hB0 : 0 ≤ IntegerInputScales.B N := by linarith
        nlinarith [mul_nonneg hB0 hLogNN]
      linarith [h1, hBLog, hL5_16, hL16H, pow_nonneg (by linarith : (0 : ℝ) ≤ IntegerInputScales.L N) 5]
    have hCap2 : (IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25) ≤ (2 : ℝ) ^ N.size := by
      rw [Real.rpow_def_of_pos hD0, mul_comm]
      exact (Real.exp_le_exp.mpr hExpArg).trans hOut
    have hwidth2' : (width : ℝ) ≤ (2 : ℝ) ^ N.size := hwidth_le.trans hCap2
    have hbudget : (MainInternalDepthFirst.budgetScale N : ℝ) =
        16 * ((N.size : ℝ) + 1) * (2 : ℝ) ^ N.size := by
      unfold MainInternalDepthFirst.budgetScale
      push_cast
      ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N.size := by positivity
    have hbudget_ge : (320 : ℝ) * (2 : ℝ) ^ N.size ≤
        (MainInternalDepthFirst.budgetScale N : ℝ) := by
      rw [hbudget]
      have hsize20'' : (20 : ℝ) ≤ (N.size : ℝ) := by exact_mod_cast size20
      exact mul_le_mul_of_nonneg_right (by linarith) h2pos.le
    have hbudget_pos : (0 : ℝ) < (MainInternalDepthFirst.budgetScale N : ℝ) :=
      (by positivity : (0 : ℝ) < 320 * (2 : ℝ) ^ N.size).trans_le hbudget_ge
    rw [mul_one_div]
    have hle : 4 * (width : ℝ) / (MainInternalDepthFirst.budgetScale N : ℝ) ≤
        4 * (2 : ℝ) ^ N.size / (320 * (2 : ℝ) ^ N.size) := by
      have hnum : 4 * (width : ℝ) ≤ 4 * (2 : ℝ) ^ N.size := by linarith
      have h1 : 4 * (width : ℝ) / (MainInternalDepthFirst.budgetScale N : ℝ) ≤
          4 * (2 : ℝ) ^ N.size / (MainInternalDepthFirst.budgetScale N : ℝ) :=
        div_le_div_of_nonneg_right hnum hbudget_pos.le
      have h2 : 4 * (2 : ℝ) ^ N.size / (MainInternalDepthFirst.budgetScale N : ℝ) ≤
          4 * (2 : ℝ) ^ N.size / (320 * (2 : ℝ) ^ N.size) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hbudget_ge
      exact h1.trans h2
    have hsimp : 4 * (2 : ℝ) ^ N.size / (320 * (2 : ℝ) ^ N.size) = 1 / 80 := by
      field_simp [h2pos.ne']
      norm_num
    linarith [hle, hsimp]
  linarith [hterm1, hterm2]

/-- Any `N.size ^ C * (N.size + 4) ^ (C * (N.size.size + 1))` eventually fits inside
`⌊(IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25)⌋₊` (since the exponent of `D N`
on the LHS is linear in `N.size.size` while `B N = (10 + N.size.size) ^ 3` is cubic). -/
theorem poly_size_pow_size_size_le (C : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      N.size ^ C * (N.size + 4) ^ (C * (N.size.size + 1)) ≤
        ⌊(IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25)⌋₊ := by
  let K0 : ℕ := max 100 (2 ^ 26 * (C + 1))
  have hSizeSize : ∀ᶠ N : ℕ in Filter.atTop, K0 ≤ N.size.size := by
    filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop (2 ^ K0)] with N hSz
    have hlt : 2 ^ K0 ≤ N.size := hSz
    have hlt2 : K0 < N.size.size := Nat.lt_size.mpr hlt
    omega
  filter_upwards [IntegerInputScales.geometry,
    IntegerInputScales.Dtop.eventually_ge_atTop 16,
    Filter.eventually_ge_atTop (1 : ℕ),
    hSizeSize] with N geo hD16 hN1 hK0
  have hD1 : (1 : ℝ) ≤ IntegerInputScales.D N := geo.1
  have hD0 : (0 : ℝ) < IntegerInputScales.D N := by linarith
  have hlamD : IntegerInputScales.lam N ≤ IntegerInputScales.D N := geo.2.2.2.2
  have hlog : Real.log (N : ℝ) = IntegerInputScales.D N * IntegerInputScales.lam N := by
    unfold IntegerInputScales.D
    have hlam0 : IntegerInputScales.lam N ≠ 0 := by linarith [geo.2.1]
    field_simp [hlam0]
  have hlog_le : Real.log (N : ℝ) ≤ (IntegerInputScales.D N) ^ 2 := by
    rw [hlog, sq]
    exact mul_le_mul_of_nonneg_left hlamD hD0.le
  have hsize := IntegerInputScales.logSize hN1
  have hBaseLe : (N.size : ℝ) + 4 ≤ (IntegerInputScales.D N) ^ 3 := by
    have h1 : (N.size : ℝ) + 4 ≤ 2 * (IntegerInputScales.D N) ^ 2 + 5 := by linarith [hsize, hlog_le]
    have h2 : (2 : ℝ) * (IntegerInputScales.D N) ^ 2 + 5 ≤ (IntegerInputScales.D N) ^ 3 := by
      have hsq : (256 : ℝ) ≤ (IntegerInputScales.D N) ^ 2 := by nlinarith [hD16]
      nlinarith [hD16, hsq]
    linarith
  let E : ℕ := C + C * (N.size.size + 1)
  have hLHS : ((N.size ^ C * (N.size + 4) ^ (C * (N.size.size + 1)) : ℕ) : ℝ) ≤
      (IntegerInputScales.D N) ^ (((3 * E : ℕ) : ℝ)) := by
    have h1 : N.size ^ C * (N.size + 4) ^ (C * (N.size.size + 1)) ≤ (N.size + 4) ^ E := by
      have hp : N.size ^ C ≤ (N.size + 4) ^ C := Nat.pow_le_pow_left (by omega) C
      calc N.size ^ C * (N.size + 4) ^ (C * (N.size.size + 1))
          ≤ (N.size + 4) ^ C * (N.size + 4) ^ (C * (N.size.size + 1)) :=
            Nat.mul_le_mul_right _ hp
        _ = (N.size + 4) ^ E := (pow_add _ _ _).symm
    have h1r : ((N.size ^ C * (N.size + 4) ^ (C * (N.size.size + 1)) : ℕ) : ℝ) ≤
        ((N.size : ℝ) + 4) ^ E := by exact_mod_cast h1
    have h2r : ((N.size : ℝ) + 4) ^ E ≤ ((IntegerInputScales.D N) ^ (3 : ℕ)) ^ E :=
      pow_le_pow_left₀ (by positivity) hBaseLe E
    rw [← pow_mul] at h2r
    rw [Real.rpow_natCast]
    exact h1r.trans h2r
  have hExpLe : ((3 * E : ℕ) : ℝ) ≤ IntegerInputScales.B N / 2 ^ 25 := by
    unfold IntegerInputScales.B
    have hk : (K0 : ℝ) ≤ (N.size.size : ℝ) := by exact_mod_cast hK0
    have hk100 : (100 : ℝ) ≤ (N.size.size : ℝ) :=
      le_trans (by exact_mod_cast le_max_left 100 (2 ^ 26 * (C + 1))) hk
    have hkC : (2 ^ 26 * ((C : ℝ) + 1) : ℝ) ≤ (N.size.size : ℝ) :=
      le_trans (by exact_mod_cast le_max_right 100 (2 ^ 26 * (C + 1))) hk
    have hk0 : (0 : ℝ) ≤ (N.size.size : ℝ) := by linarith
    have hCube : (N.size.size : ℝ) ^ 3 ≤ (10 + (N.size.size : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hk0 (by linarith) 3
    have hCubeGe : (2 ^ 25 : ℝ) * (3 * ((C : ℝ) + (C : ℝ) * ((N.size.size : ℝ) + 1))) ≤
        (N.size.size : ℝ) ^ 3 := by
      have hsq : 100 * (2 ^ 26 * ((C : ℝ) + 1)) ≤ (N.size.size : ℝ) ^ 2 := by
        nlinarith [hk100, hkC]
      have hmul : (N.size.size : ℝ) * (100 * (2 ^ 26 * ((C : ℝ) + 1))) ≤ (N.size.size : ℝ) ^ 3 := by
        nlinarith [hsq, hk0]
      nlinarith [hmul, hk100, (Nat.cast_nonneg C : (0 : ℝ) ≤ C)]
    have hEcast : ((3 * E : ℕ) : ℝ) = 3 * ((C : ℝ) + (C : ℝ) * ((N.size.size : ℝ) + 1)) := by
      dsimp only [E]
      push_cast
      ring
    rw [hEcast]
    linarith [hCube, hCubeGe]
  have hFinal : ((N.size ^ C * (N.size + 4) ^ (C * (N.size.size + 1)) : ℕ) : ℝ) ≤
      (IntegerInputScales.D N) ^ (IntegerInputScales.B N / 2 ^ 25) :=
    hLHS.trans (Real.rpow_le_rpow_of_exponent_le hD1 hExpLe)
  exact Nat.le_floor hFinal

/-! ## 2. Per-leaf Wide-first erasure stage mean bound -/

theorem wide_stage_loss {N M n : ℕ} [NeZero N] (large : 64 ≤ N.size)
    (env : 0 < FifthIncoming.envSize M)
    (correct : ∀ p, NativeLiteralPrimeTest.test p = true ↔ p.Prime)
    (keep : ℕ → ℕ → List (Option ℤ) → Prop)
    (mount : ℕ → ℕ → List (Option ℤ) → RelaxedDispatchCm.Mount N)
    (main : List (CappedPrivateDescendantDemandCm.Record N))
    (occurrence ordinal lower top columns width : ℕ)
    (next : RelaxedDispatchCm.Mount N → List (MainInternalChildLoop.Outcome N MainInternalRequestLoop.Word) →
      FairStoppedSuffix.Reader CofinalWideFirstErasureCm.Leaf)
    (resident : ∀ a ∈ (WideReachedOriginalTapeCm.law N n M large env).support,
      ∀ c, WideReachedOriginalTapeCm.reached keep mount a = some c → WideReachedTreeDebitCm.Resident c)
    (cols : 0 < columns)
    (inventory : main.length ≤ 64 * columns)
    (successful : 48 * columns ≤ (MainOutcomeBitsCm.flags main).count true)
    (fits : BitTape.Packing.Survey.largest
      (CappedPrivateDescendantDemandCm.requests lower (FifthOwnRationalPopulation.rationalCutoff N) main) ≤ width)
    (live : ∀ a ∈ (WideReachedOriginalTapeCm.law N n M large env).support,
      ∀ c, WideReachedOriginalTapeCm.reached keep mount a = some c →
      ∀ p ∈ WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main,
        ReachedAuxiliarySource.inPrimeInterval c.field.S.base c.field.S.first.parent p = true)
    (badTail : ∀ p ∈ WideMainDemandCm.primes top (FifthOwnRationalPopulation.rationalCutoff N) main,
      (WideReachedOriginalTapeCm.law N n M large env).mean
        (WideReachedErasureRawMixCm.bad (WideReachedOriginalTapeCm.reached keep mount) p) ≤
        (IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24))
    (allowance : 4 * (width : ℝ) * ((IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24) +
      1 / (MainInternalDepthFirst.budgetScale N : ℝ)) ≤ (1 / 20 : ℝ))
    (hD0 : 0 ≤ (IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24)) :
    let hi := FifthOwnRationalPopulation.rationalCutoff N
    let ps := WideMainDemandCm.primes top hi main
    (CofinalWideFirstErasureRelativeCm.stage
      (CofinalWideFirstFieldLawCm.fields N M n keep mount)
      main occurrence ordinal lower top hi (32 * columns) ps next).mean
      PrivateVirtualUniform.indicator ≤ (1 / 20 : ℝ) := by
  intro hi ps
  have hstage := CofinalWideFirstFieldLawCm.reached_stage (n := n) large env correct keep mount
    main occurrence ordinal lower top hi (32 * columns) ps next
  have hquota := CofinalWideFirstErasureLawCm.quota
    (WideReachedOriginalTapeCm.law N n M large env)
    (WideReachedOriginalTapeCm.reached keep mount)
    occurrence ordinal top lower columns width main
    (fun _ c outs => next c outs)
    resident cols inventory successful fits live
    ((IntegerInputScales.D N) ^ (-IntegerInputScales.B N / 2 ^ 24)) hD0 badTail
  exact hstage.trans (hquota.trans allowance)

/-! ## 3. Multi-band Narrow sequential latch reader bound -/

def anyBandMiss : ∀ (m : ℕ),
    (Fin m → FairStoppedSuffix.Reader Bool) → FairStoppedSuffix.Reader Bool
  | 0, _ => .done false
  | m + 1, rs =>
      (rs 0).bind fun b0 =>
        (anyBandMiss m (fun i => rs i.succ)).bind fun brest =>
          .done (b0 || brest)

private theorem bind_depth_le {α β : Type*} (r : Reader α) (f : α → Reader β) (c : ℕ)
    (hf : ∀ a, (f a).depth ≤ c) : (r.bind f).depth ≤ r.depth + c := by
  induction r with
  | done a => simpa [Reader.bind, Reader.depth] using hf a
  | draw l r' ihl ihr =>
    change max (l.bind f).depth (r'.bind f).depth + 1 ≤ (max l.depth r'.depth + 1) + c
    omega

theorem anyBandMiss_depth : ∀ (m : ℕ) (rs : Fin m → FairStoppedSuffix.Reader Bool) (cap : ℕ),
    (∀ i, (rs i).depth ≤ cap) → (anyBandMiss m rs).depth ≤ m * cap := by
  intro m
  induction m with
  | zero => intro _ _ _; simp [anyBandMiss, Reader.depth]
  | succ m ih =>
    intro rs cap hcap
    unfold anyBandMiss
    have h0 : (rs 0).depth ≤ cap := hcap 0
    have hrest : (anyBandMiss m (fun i => rs i.succ)).depth ≤ m * cap :=
      ih (fun i => rs i.succ) cap (fun i => hcap i.succ)
    have hinner : ∀ b0 : Bool,
        ((anyBandMiss m (fun i => rs i.succ)).bind fun brest => .done (b0 || brest)).depth ≤ m * cap := by
      intro b0
      have := bind_depth_le (anyBandMiss m (fun i => rs i.succ)) (fun brest => .done (b0 || brest)) 0
        (fun _ => le_rfl)
      omega
    have houter := bind_depth_le (rs 0) _ (m * cap) hinner
    have hm : (m + 1) * cap = cap + m * cap := by ring
    omega

theorem anyBandMiss_mean : ∀ (m : ℕ) (rs : Fin m → FairStoppedSuffix.Reader Bool) (δ : ℝ),
    0 ≤ δ → (∀ i, (rs i).mean (fun b => PrivateVirtualUniform.indicator (b = true)) ≤ δ) →
    (anyBandMiss m rs).mean (fun b => PrivateVirtualUniform.indicator (b = true)) ≤ (m : ℝ) * δ := by
  intro m
  induction m with
  | zero =>
    intro rs δ _ _
    simp [anyBandMiss, Reader.mean, indicator]
  | succ m ih =>
    intro rs δ hδ hbound
    unfold anyBandMiss
    rw [Reader.mean_bind]
    have h0 : (rs 0).mean (fun b => indicator (b = true)) ≤ δ := hbound 0
    have hrest : (anyBandMiss m (fun i => rs i.succ)).mean
        (fun b => indicator (b = true)) ≤ (m : ℝ) * δ :=
      ih (fun i => rs i.succ) δ hδ (fun i => hbound i.succ)
    have hcont : ∀ b0 : Bool,
        ((anyBandMiss m (fun i => rs i.succ)).bind fun brest => .done (b0 || brest)).mean
          (fun b => indicator (b = true)) ≤
        indicator (b0 = true) + (m : ℝ) * δ := by
      intro b0
      rw [Reader.mean_bind]
      have hpoint : ∀ brest : Bool,
          (Reader.done (b0 || brest)).mean (fun b => indicator (b = true)) ≤
            indicator (b0 = true) + indicator (brest = true) := by
        intro brest
        cases b0 <;> cases brest <;> norm_num [Reader.mean, indicator]
      have hm := PrintedDovetailRound.mean_mono (anyBandMiss m (fun i => rs i.succ)) hpoint
      rw [Reader.mean_add, Reader.mean_const] at hm
      linarith only [hm, hrest]
    have houter := PrintedDovetailRound.mean_mono (rs 0) hcont
    rw [Reader.mean_add, Reader.mean_const] at houter
    push_cast
    linarith only [houter, h0]

/-! ## 4. Auxiliary phase union bound -/

theorem auxiliary_relative {E : Type} [Fintype E] [Nonempty E] {n fuel : ℕ}
    (admit auxFault wideShort narrowMiss : CofinalIdealWinningFloorCm.Seeded E n fuel → Prop)
    (hCover : ∀ x, admit x → auxFault x → wideShort x ∨ narrowMiss x)
    (hWide : PrivateVirtualUniform.prob (fun x => admit x ∧ wideShort x) ≤
      (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit)
    (hNarrow : PrivateVirtualUniform.prob (fun x => admit x ∧ narrowMiss x) ≤
      (1 / 20 : ℝ) * PrivateVirtualUniform.prob admit) :
    PrivateVirtualUniform.prob (fun x => admit x ∧ auxFault x) ≤
      Wave3GConstantBatch.phasePrice .auxiliary * PrivateVirtualUniform.prob admit := by
  have hprice : Wave3GConstantBatch.phasePrice .auxiliary = (1 / 10 : ℝ) := by
    norm_num [Wave3GConstantBatch.phasePrice]
  rw [hprice]
  have hmono : prob (fun x => admit x ∧ auxFault x) ≤
      prob (fun x => (admit x ∧ wideShort x) ∨ (admit x ∧ narrowMiss x)) :=
    prob_mono (p := fun x => admit x ∧ auxFault x)
      (q := fun x => (admit x ∧ wideShort x) ∨ (admit x ∧ narrowMiss x))
      (fun x hx => by
        rcases hCover x hx.1 hx.2 with h | h
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨hx.1, h⟩)
  have hor := prob_or (p := fun x => admit x ∧ wideShort x) (q := fun x => admit x ∧ narrowMiss x)
  linarith only [hmono, hor, hWide, hNarrow]

end Wave3GAuxiliaryLossCm

#print axioms Wave3GAuxiliaryLossCm.wide_erasure_allowance
#print axioms Wave3GAuxiliaryLossCm.poly_size_pow_size_size_le
#print axioms Wave3GAuxiliaryLossCm.wide_stage_loss
#print axioms Wave3GAuxiliaryLossCm.anyBandMiss_depth
#print axioms Wave3GAuxiliaryLossCm.anyBandMiss_mean
#print axioms Wave3GAuxiliaryLossCm.auxiliary_relative
