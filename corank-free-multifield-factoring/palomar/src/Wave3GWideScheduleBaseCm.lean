/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAuxiliaryLossCm
public import Wave3GClosedAnalyticWitnessesCm
public import WideReachedOriginalRetentionCm
public import WideReachedStockLiveCm
public import WideRetimedThresholdCm
public import WideDirectReportGeometryCm
public import RetimedWideOrdinaryTwoTailCm
public import AuxiliaryPhysicalTapeSupport
public import BitOrderedBaseSeed
public import BitYSetupSave
import all AuxiliaryPhysicalTapeSupport
import all BitOrderedBaseSeed
import all BitYSetupSave

@[expose] public section

noncomputable section
namespace Wave3GWideScheduleBaseCm

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.style.haveILetI false

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales ActualFieldDegree
open BitAuxiliaryNumberSchedule (Frame)
open RelaxedDispatchCm (Mount)
open WideAuxNumericScheduleCm (Rates first frame algebraicBase threshold)
open WideRetimedThresholdCm (cutDegree)
open RetimedWideGeometryCm (degreeRate rationalCap child)
open FifthOwnRationalPopulation (rationalCutoff timeTop workScale rootScale scaleTop mainRanges)
open WideReachedTreeDebitCm (Resident)
open WideReachedSuffixDebitCm (Compatible cap)
open LateAuxiliaryRowDebit (factor)
open AuxiliaryScheduleBounds (intervalPrimes)
open scoped Classical BigOperators Topology

/-! ## 1. Canonical Wide field, mount, and acceptance predicate on `(Q, r, xs)` -/

def wideForm (N n Q r : ℕ) (xs : List (Option ℤ)) : FieldIncidences.Form (n + 2) :=
  MainParentChildIncidences.tapeForm Q r (BitYSetup.Field.baseForm N n Q r) xs

def wideField (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (N n M Q r : ℕ) (xs : List (Option ℤ)) : BitTape.Public.Field N :=
  let F := wideForm N n Q r xs
  ⟨rh, grh, ⟨M, 0, 0, ⟨0, 0, 0⟩, []⟩, Q, r, n + 2, F,
    (BitIntegerProbeCursor.numbers N n F (LateUniformProbeFamily.width N)).bad,
    BitYSetup.Field.fn F, BitYSetup.Field.fn F,
    (univ : Finset (Fin (n + 2 + 1))).sup (fun j => (F j).natAbs.size),
    BitYProbeCount.access (n + 3) + 20,
    BitYSetup.Field.read F,
    fun j => Finset.le_sup (f := fun i : Fin (n + 2 + 1) => (F i).natAbs.size) (Finset.mem_univ j)⟩

def wideMount (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rates : Rates) (N n M Q r : ℕ) (xs : List (Option ℤ)) : Mount N :=
  WideAuxNumericScheduleCm.mount rates (wideField rh grh N n M Q r xs)

def wideKeep (N n M : ℕ) [NeZero N] (Q r : ℕ) (xs : List (Option ℤ)) : Prop :=
  Q ∈ fieldPrimes M ∧ r ∈ offsets M ∧
    AuxiliaryExecutedHeight.Supported N xs ∧
    PhysicalAcceptedMoments.accept (N := N) Q r (BitYSetup.Field.baseForm N n Q r) xs

/-! ## 2. Schedule helper lemmas -/

theorem decoded_of_no_none {k : ℕ} {xs : List (Option ℤ)} (hlen : xs.length = k)
    (hnone : none ∉ xs) :
    xs = VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode k xs) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · let j : Fin xs.length := ⟨i, hlen.symm ▸ hi⟩
    have hne : xs.get j ≠ none := fun z => hnone (List.mem_iff_get.mpr ⟨j, z⟩)
    cases hz : xs.get j with
    | none => exact (hne hz).elim
    | some a =>
      have hget : xs[i]? = some (some a) := (List.getElem?_eq_getElem j.isLt).trans (congrArg some hz)
      simp only [VectorCoefficientLaw.listed, List.getElem?_ofFn, dite_eq_left hi,
        PhysicalFiniteSampler.decode, hget, Option.join, Option.getD, Option.bind, id_eq]
  · have hget : xs[i]? = none := List.getElem?_eq_none (by omega)
    simp only [VectorCoefficientLaw.listed, List.getElem?_ofFn, dite_eq_right hi, hget]

theorem alphabet_tendsto_atTop {δ E : ℝ} (d0 : 0 < δ) (e0 : 0 < E) :
    Tendsto (alphabet δ E) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have good := (alphabetScale δ E d0 e0).eventually (lt_mem_nhds (half_lt_self e0))
  filter_upwards [good, timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (log ((k : ℝ) + 1) / (E / 2))] with N lim Hp Hk
  have hm : log ((k : ℝ) + 1) ≤ (E / 2) * H N := by
    have h := (div_le_iff₀ (half_pos e0)).mp Hk
    simpa only [mul_comm] using h
  have hb := (lt_div_iff₀ Hp).mp lim
  have hap : (0 : ℝ) < alphabet δ E N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hh : (k : ℝ) + 1 ≤ alphabet δ E N :=
    (log_le_log_iff (by positivity) hap).mp (hm.trans hb.le)
  exact Nat.cast_le.mp ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans hh)

theorem alphabet_four_mul_le {d₁ z₁ d₂ z₂ : ℝ}
    (dp₁ : 0 < d₁) (zp₁ : 0 < z₁) (dp₂ : 0 < d₂) (zp₂ : 0 < z₂) (hlt : z₁ < z₂) :
    ∀ᶠ N : ℕ in atTop, 4 * alphabet d₁ z₁ N ≤ alphabet d₂ z₂ N := by
  obtain ⟨m₁, hz₁, hm₁₂⟩ := exists_between hlt
  obtain ⟨m₂, hm₁, hz₂⟩ := exists_between hm₁₂
  have hgap : 0 < m₂ - m₁ := sub_pos.mpr hm₁
  filter_upwards [(alphabetScale d₁ z₁ dp₁ zp₁).eventually (Iio_mem_nhds hz₁),
    (alphabetScale d₂ z₂ dp₂ zp₂).eventually (Ioi_mem_nhds hz₂),
    timeTop.eventually_gt_atTop 0,
    timeTop.eventually_ge_atTop (log 4 / (m₂ - m₁))] with N h1 h2 Hpos Hlarge
  have hap₁ : (0 : ℝ) < alphabet d₁ z₁ N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hap₂ : (0 : ℝ) < alphabet d₂ z₂ N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hl1 : log (alphabet d₁ z₁ N : ℝ) < m₁ * H N := (div_lt_iff₀ Hpos).mp h1
  have hl2 : m₂ * H N < log (alphabet d₂ z₂ N : ℝ) := (lt_div_iff₀ Hpos).mp h2
  have hlog4 : log 4 ≤ (m₂ - m₁) * H N := by
    have := (div_le_iff₀ hgap).mp Hlarge
    linarith
  have hsum : log (4 * (alphabet d₁ z₁ N : ℝ)) < log (alphabet d₂ z₂ N : ℝ) := by
    rw [log_mul (by norm_num) hap₁.ne']
    linarith
  have hle : (4 * (alphabet d₁ z₁ N : ℝ)) ≤ alphabet d₂ z₂ N :=
    ((log_lt_log_iff (by positivity) hap₂).mp hsum).le
  exact_mod_cast hle

theorem alphabet_le_three_quarter_height {d δv E : ℝ}
    (dp : 0 < d) (vp : 0 < δv) (ep : 0 < E) :
    ∀ᶠ N : ℕ in atTop, alphabet δv E N ≤ 3 * height d N / 4 := by
  filter_upwards [AuxiliaryFieldGeometry.alphabetPower d δv E (1 / 2) dp vp ep (by norm_num),
    (alphabet_tendsto_atTop vp ep).eventually_ge_atTop 2] with N bound two
  rw [← sqrt_eq_rpow] at bound
  have h := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp bound
  have h' : (alphabet δv E N) ^ 2 ≤ height d N := by exact_mod_cast h
  have z : 2 * alphabet δv E N ≤ (alphabet δv E N) ^ 2 := by
    simpa only [sq] using Nat.mul_le_mul_right (alphabet δv E N) two
  have h2 : 2 * alphabet δv E N ≤ height d N := z.trans h'
  omega

theorem stock_le_topBits_eventual :
    ∀ᶠ N : ℕ in atTop, rationalCutoff N ≤ 2 ^ FifthWindowCase.topBits N := by
  filter_upwards [mainRanges, scaleTop.eventually_ge_atTop 2000,
    timeTop.eventually_gt_atTop 0] with N mr sc Hpos
  have h1 : log ((rationalCutoff N : ℕ) : ℝ) ≤ 1100 * H N := mr.2.2.2.2.2.2.2
  have h2 : 3 / 5 * workScale N ≤ (FifthWindowCase.topBits N : ℝ) * log 2 := mr.1
  have hW : workScale N = rootScale N * H N := rfl
  have h1100 : 1100 * H N ≤ 3 / 5 * workScale N := by
    rw [hW]
    nlinarith [sc, Hpos.le]
  have hlog2 : log (((2 ^ FifthWindowCase.topBits N : ℕ) : ℝ)) =
      (FifthWindowCase.topBits N : ℝ) * log 2 := by
    push_cast
    rw [log_pow]
  have hpos1 : (0 : ℝ) < rationalCutoff N := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hpos2 : (0 : ℝ) < ((2 ^ FifthWindowCase.topBits N : ℕ) : ℝ) := by positivity
  have hle : ((rationalCutoff N : ℕ) : ℝ) ≤ ((2 ^ FifthWindowCase.topBits N : ℕ) : ℝ) :=
    (log_le_log_iff hpos1 hpos2).mp (h1.trans (h1100.trans (h2.trans_eq hlog2.symm)))
  exact_mod_cast hle

theorem harmonic_interval_le {base top N : ℕ}
    (htop : top ≤ rationalCutoff N)
    (hmain : log ((2 ^ FifthOwnRationalPopulation.rationalBits N : ℕ) : ℝ) ≤ 1100 * H N)
    (hgeo : 1 ≤ D N ∧ 1 ≤ lam N ∧ lam N ≤ 2 * L N ∧ L N ≤ 2 * lam N ∧ lam N ≤ D N)
    (hD : 2000 ≤ D N) :
    (∑ q : (intervalPrimes base top : Type), 1 / (q.val : ℝ)) ≤ (D N) ^ 4 := by
  let C := intervalPrimes base top
  have hsub : C ⊆ Icc 1 top := by
    intro q hq
    exact mem_Icc.mpr ⟨(mem_filter.mp hq).2.pos, (mem_Ioc.mp (mem_filter.mp hq).1).2⟩
  rw [show (univ : Finset (C : Type)) = C.attach from Finset.univ_eq_attach _]
  have hb := (sum_attach C (fun q : ℕ => (1 : ℝ) / (q : ℝ))).trans_le
    (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => one_div_nonneg.mpr (Nat.cast_nonneg q)))
  have he := harmonic_le_one_add_log top
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at he
  simp only [Rat.cast_inv, Rat.cast_natCast] at he
  have h1 : (∑ q ∈ C.attach, 1 / (q.val : ℝ)) ≤ 1 + log (top : ℝ) :=
    hb.trans (by simpa only [one_div] using he)
  have hlog_top : log (top : ℝ) ≤ 1100 * H N := by
    by_cases ht0 : top = 0
    · subst ht0
      rw [Nat.cast_zero, log_zero]
      have hD0 : 0 ≤ (D N) ^ (1 / 3 : ℝ) := rpow_nonneg (zero_le_one.trans hgeo.1) _
      have hH0 : 0 ≤ H N := mul_nonneg hD0 (zero_le_one.trans hgeo.2.1)
      positivity
    · have htpos : (0 : ℝ) < top := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht0)
      have hle : (top : ℝ) ≤ ((2 ^ FifthOwnRationalPopulation.rationalBits N : ℕ) : ℝ) := by
        exact_mod_cast htop
      exact (log_le_log htpos hle).trans hmain
  have hH_le : H N ≤ (D N) ^ 2 := by
    unfold H
    rw [pow_two]
    have hroot : (D N) ^ (1 / 3 : ℝ) ≤ D N :=
      (rpow_le_rpow_of_exponent_le hgeo.1 (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (rpow_one _)
    exact mul_le_mul hroot hgeo.2.2.2.2 (zero_le_one.trans hgeo.2.1) (zero_le_one.trans hgeo.1)
  have h2000 : (2000 : ℝ) ≤ (D N) ^ 2 := by nlinarith [hD, hgeo.1]
  have hD4 : (D N) ^ 4 = ((D N) ^ 2) ^ 2 := by ring
  rw [hD4]
  nlinarith [h1, hlog_top, hH_le, h2000]

theorem price_coeff_le {N : ℕ} (hD1 : 1 ≤ D N) (m : ℕ) (hm : m + 2 ≤ 144) :
    (D N) ^ (m : ℝ) * sqrt ((D N) ^ 4) ≤ factor N := by
  have hsqrt : sqrt ((D N) ^ 4) = (D N) ^ 2 := by
    have hsq : (D N) ^ 4 = ((D N) ^ 2) ^ 2 := by ring
    rw [hsq, sqrt_sq (sq_nonneg _)]
  rw [hsqrt, rpow_natCast]
  unfold factor
  have hmul : (D N) ^ m * (D N) ^ 2 = (D N) ^ (m + 2) := (pow_add (D N) m 2).symm
  rw [hmul]
  exact pow_le_pow_right₀ hD1 hm

theorem iter_antitone (rates : Rates) (rad : (rates.rational : ℝ) = rationalCap)
    (lo : (95 / 100 : ℝ) ≤ rates.base) (hi : (rates.base : ℝ) ≤ 24 / 25)
    (eps0 : 0 ≤ (rates.reserve : ℝ)) (epsHi : (rates.reserve : ℝ) ≤ 1 / 10000) (i : ℕ) :
    rates.iter (i + 1) ≤ rates.iter i := by
  have habove : (rates.base : ℝ) ≤ (rates.iter i : ℝ) :=
    by exact_mod_cast (WideDirectReportGeometryCm.iter_range rates rad lo hi eps0 epsHi i).1
  have hstep := (RetimedWideGeometryCm.contraction lo hi eps0 epsHi habove).2
  have hnext : (rates.iter (i + 1) : ℝ) = child rates.base rates.reserve (rates.iter i) :=
    rates.child_real rad _
  have hreal : (rates.iter (i + 1) : ℝ) ≤ (rates.iter i : ℝ) := by
    rw [hnext]
    linarith only [hstep, habove]
  exact_mod_cast hreal

theorem compatible_of_suffix {base : ℕ} :
    ∀ {xs ys : List Frame}, ys <:+ xs → Compatible base xs → Compatible base ys
  | [], ys, hsuf, _ => by
      rw [List.suffix_nil] at hsuf
      subst hsuf
      trivial
  | _ :: xs, ys, hsuf, hcomp => by
      rcases List.suffix_cons_iff.mp hsuf with rfl | htail
      · exact hcomp
      · exact compatible_of_suffix htail hcomp.2.2.2

theorem two_tail_bounds {μ Z : ℝ} (h : RetimedWideOrdinaryTwoTailCm.bad μ Z = 0) :
    μ / 2 ≤ Z ∧ Z ≤ 3 * μ / 2 := by
  unfold RetimedWideOrdinaryTwoTailCm.bad at h
  by_cases hlt : μ / 2 < |Z - μ|
  · rw [ite_eq_left hlt] at h
    norm_num at h
  · have habs : |Z - μ| ≤ μ / 2 := le_of_not_gt hlt
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩

theorem marked_supported_congr {N n M q : ℕ} [NeZero q] (large : 64 ≤ N.size)
    (f : ℕ → ℕ → FieldIncidences.Form (n + 2))
    (g₁ g₂ : ℕ → ℕ → ZMod q → List (Option ℤ) → ℝ)
    (hagree : ∀ Q r s xs, xs.length = n + 2 → AuxiliaryExecutedHeight.Supported N xs →
      g₁ Q r s xs = g₂ Q r s xs) :
    markedMean (AuxiliaryActualRootLaw.sampler N large) M f g₁ =
      markedMean (AuxiliaryActualRootLaw.sampler N large) M f g₂ := by
  rw [← AuxiliaryCleanTape.marked, ← AuxiliaryCleanTape.marked,
    AuxiliaryCleanTape.tapeEq large, AuxiliaryCleanTape.tapeEq large]
  apply congrArg (originalMean M)
  funext Q r
  apply AuxiliaryPhysicalTapeSupport.original N (n + 2)
  intro xs hlen hsup
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases hm : marked Q r (f Q r) s xs
  · simp [hm, hagree Q r s xs hlen hsup]
  · simp [hm]

/-! ## 3. Eventual `Resident` and `Compatible` for the 25-row Wide tail -/

theorem wide_resident_eventual (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (rates : Rates) (rad : (rates.rational : ℝ) = rationalCap)
    (lo : (95 / 100 : ℝ) ≤ rates.base) (_hi : (rates.base : ℝ) ≤ 24 / 25) :
    let cg := Link1AcceptedClosure.production_character_grh grh
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {n M : ℕ}
      (large : 64 ≤ N.size) (env : 0 < envSize M),
      n + 2 = degree (degreeRate rates.base) N →
      M = height (degreeRate rates.base) N →
      ∀ a ∈ (WideReachedOriginalTapeCm.law N n M large env).support,
      ∀ c, WideReachedOriginalTapeCm.reached (wideKeep N n M) (wideMount rh cg rates N n M) a = some c →
        Resident c := by
  intro cg
  have bp : (0 : ℝ) < rates.base := (by norm_num : (0 : ℝ) < 95 / 100).trans_le lo
  have dp : 0 < degreeRate rates.base := by unfold degreeRate; positivity
  have hratTop := alphabet_tendsto_atTop dp (by norm_num [rationalCap] : 0 < rationalCap)
  have hbaseTop := alphabet_tendsto_atTop (by norm_num : (0 : ℝ) < 83 / 100) bp
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hbaseTop.eventually_ge_atTop 8,
    hratTop.eventually (AuxiliaryExecutedGatePrice.misses32 rh (Wave3GClosedAnalyticWitnessesCm.fibres rh grh))]
    with N hNpos hbase8 hratNum
  intro nz n M large env hdeg _hM a _ha c hreach
  unfold WideReachedOriginalTapeCm.reached at hreach
  split at hreach
  · rename_i hk
    have hc : wideMount rh cg rates N n M a.1.1 a.1.2 a.2 = c := Option.some.inj hreach
    subst hc
    obtain ⟨hQ, hr, _, _⟩ := hk
    have hbaseEq : algebraicBase rates N = alphabet (83 / 100) rates.base N :=
      WideRetimedThresholdCm.common rates.base N
    have hratEq : WideAuxNumericScheduleCm.rationalCutoff rates N (n + 2) =
        alphabet (degreeRate rates.base) rationalCap N :=
      WideAuxHandoffCm.cutoff rates hdeg rad
    refine ⟨hNpos, hQ, hr, ?_, ?_, ?_⟩
    · change 8 ≤ algebraicBase rates N
      rwa [hbaseEq]
    · change 0 < algebraicBase rates N
      rw [hbaseEq]
      exact Nat.pow_pos (by decide)
    · change AuxiliaryExecutedFrameGate.Numeric N (WideAuxNumericScheduleCm.rationalCutoff rates N (n + 2))
      rw [hratEq]
      intro x hx hcap hsm
      exact hratNum N x hNpos hx hcap hsm
  · simp at hreach

theorem wide_compatible_eventual (rates : Rates) (rad : (rates.rational : ℝ) = rationalCap)
    (lo : (95 / 100 : ℝ) ≤ rates.base) (hi : (rates.base : ℝ) ≤ 24 / 25)
    (eps0 : 0 ≤ (rates.reserve : ℝ)) (epsHi : (rates.reserve : ℝ) ≤ 1 / 10000) :
    ∀ᶠ N : ℕ in atTop, ∀ {d : ℕ}, d = degree (degreeRate rates.base) N →
      Compatible (algebraicBase rates N) (List.ofFn (fun i : Fin 25 => frame rates N d i.val)) := by
  have bp : (0 : ℝ) < rates.base := (by norm_num : (0 : ℝ) < 95 / 100).trans_le lo
  have hstep : ∀ i : Fin 25, ∀ᶠ N : ℕ in atTop, ∀ {d : ℕ}, d = degree (degreeRate rates.base) N →
      algebraicBase rates N ≤ (frame rates N d i.val).child ∧
      (frame rates N d i.val).child ≤ (frame rates N d i.val).parent := by
    intro i
    have hlo_next : rates.base ≤ rates.iter (i.val + 1) :=
      (WideDirectReportGeometryCm.iter_range rates rad lo hi eps0 epsHi (i.val + 1)).1
    have hanti : rates.iter (i.val + 1) ≤ rates.iter i.val :=
      iter_antitone rates rad lo hi eps0 epsHi i.val
    have hbase_le : ∀ᶠ N : ℕ in atTop, ∀ {d : ℕ}, d = degree (degreeRate rates.base) N →
        algebraicBase rates N ≤ (frame rates N d i.val).child := by
      rcases eq_or_lt_of_le hlo_next with heq | hlt
      · refine Eventually.of_forall (fun N d _ => ?_)
        change algebraicBase rates N ≤ threshold rates N d (rates.iter (i.val + 1))
        rw [← heq]
        simp [threshold]
      · have hltR : (rates.base : ℝ) < (rates.iter (i.val + 1) : ℝ) := by exact_mod_cast hlt
        filter_upwards [alphabet_four_mul_le (by norm_num : (0 : ℝ) < 83 / 100) bp
          (WideRetimedThresholdCm.positive rates bp (rates.iter (i.val + 1))) (bp.trans hltR) hltR] with N h4 d hd
        have hi1 : (frame rates N d i.val).child =
            alphabet (cutDegree rates (rates.iter (i.val + 1))) (rates.iter (i.val + 1)) N :=
          WideRetimedThresholdCm.inner rates hd i.val
        rw [hi1, WideAuxNumericScheduleCm.algebraicBase, WideRetimedThresholdCm.common]
        omega
    have hchild_le : ∀ᶠ N : ℕ in atTop, ∀ {d : ℕ}, d = degree (degreeRate rates.base) N →
        (frame rates N d i.val).child ≤ (frame rates N d i.val).parent := by
      rcases eq_or_lt_of_le hanti with heq | hlt
      · refine Eventually.of_forall (fun N d _ => ?_)
        change threshold rates N d (rates.iter (i.val + 1)) ≤ threshold rates N d (rates.iter i.val)
        rw [heq]
      · have hltR : (rates.iter (i.val + 1) : ℝ) < (rates.iter i.val : ℝ) := by exact_mod_cast hlt
        have hp1 : (0 : ℝ) < (rates.iter (i.val + 1) : ℝ) := bp.trans_le (by exact_mod_cast hlo_next)
        have hp0 : (0 : ℝ) < (rates.iter i.val : ℝ) := hp1.trans hltR
        filter_upwards [alphabet_four_mul_le
          (WideRetimedThresholdCm.positive rates bp (rates.iter (i.val + 1))) hp1
          (WideRetimedThresholdCm.positive rates bp (rates.iter i.val)) hp0 hltR] with N h4 d hd
        change threshold rates N d (rates.iter (i.val + 1)) ≤ threshold rates N d (rates.iter i.val)
        rw [WideRetimedThresholdCm.exact rates hd, WideRetimedThresholdCm.exact rates hd]
        omega
    filter_upwards [hbase_le, hchild_le] with N hb hc d hd
    exact ⟨hb hd, hc hd⟩
  filter_upwards [eventually_all.mpr hstep] with N hall d hd
  have hlast : (frame rates N d 24).child = algebraicBase rates N :=
    WideAuxNumericScheduleCm.last_child rates N d rad lo hi eps0 epsHi
  have hrec : ∀ k : ℕ, (hk : k ≤ 25) →
      Compatible (algebraicBase rates N)
        ((List.ofFn (fun i : Fin 25 => frame rates N d i.val)).drop (25 - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hnil : (List.ofFn (fun i : Fin 25 => frame rates N d i.val)).drop (25 - 0) = [] :=
        List.drop_eq_nil_of_le (by simp only [List.length_ofFn]; exact le_rfl)
      rw [hnil]
      trivial
    | succ m ih =>
      intro hm
      have hdrop : (List.ofFn (fun i : Fin 25 => frame rates N d i.val)).drop (25 - (m + 1)) =
          frame rates N d (25 - (m + 1)) ::
            (List.ofFn (fun i : Fin 25 => frame rates N d i.val)).drop (25 - m) := by
        have hlen : 25 - (m + 1) < (List.ofFn (fun i : Fin 25 => frame rates N d i.val)).length := by
          simp only [List.length_ofFn]
          omega
        have hsub : 25 - (m + 1) + 1 = 25 - m := by omega
        rw [← List.getElem_cons_drop hlen, hsub]
        simp only [List.getElem_ofFn]
      rw [hdrop]
      obtain ⟨hb, hc⟩ := hall ⟨25 - (m + 1), by omega⟩ hd
      refine ⟨hb, hc, ?_, ih (by omega)⟩
      by_cases hm0 : m = 0
      · subst hm0
        have hnil : (List.ofFn (fun i : Fin 25 => frame rates N d i.val)).drop 25 = [] :=
          List.drop_eq_nil_of_le (by simp only [List.length_ofFn]; exact le_rfl)
        rw [hnil]
        exact hlast
      · have hdrop2 : (List.ofFn (fun i : Fin 25 => frame rates N d i.val)).drop (25 - m) =
            frame rates N d (25 - m) ::
              (List.ofFn (fun i : Fin 25 => frame rates N d i.val)).drop (25 - m + 1) := by
          have hlen2 : 25 - m < (List.ofFn (fun i : Fin 25 => frame rates N d i.val)).length := by
            simp only [List.length_ofFn]
            omega
          rw [← List.getElem_cons_drop hlen2]
          simp only [List.getElem_ofFn]
        rw [hdrop2]
        have hidx : 25 - (m + 1) + 1 = 25 - m := by omega
        change (frame rates N d (25 - (m + 1))).child = (frame rates N d (25 - m)).parent
        rw [← hidx]
        exact (WideAuxNumericScheduleCm.linked rates N d (25 - (m + 1))).2
  simpa only [Nat.sub_self, List.drop_zero] using hrec 25 le_rfl

end Wave3GWideScheduleBaseCm

#print axioms Wave3GWideScheduleBaseCm.wide_resident_eventual
#print axioms Wave3GWideScheduleBaseCm.wide_compatible_eventual
