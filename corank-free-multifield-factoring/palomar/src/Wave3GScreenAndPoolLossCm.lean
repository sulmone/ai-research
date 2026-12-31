/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalPrivateScreenDebitCm
public import CofinalMainPoolMissCm
public import CofinalRelativeLossCm
public import CofinalMainSlotAvailabilityCm
public import CofinalReachedMainUnitInputsCm
public import CofinalMainChildSampleAgreementCm
public import CofinalMainCappedPrefixChanceCm
public import CofinalIdealWinningFloorCm
public import Wave3GPrivateTenCenteredVisit
public import KalaiCompositeRow
public import IntegerInputScales
public import PrivateVirtualUniform
public import AuxiliaryActualRootLaw
import all KalaiCompositeRow
import all IntegerInputScales
import all PrivateVirtualUniform
import all AuxiliaryActualRootLaw

@[expose] public section

/-! Relative loss bounds for the screen-missing, Main-pool-miss, and
eligible-row Main-cascade events on the oversampled admitted experiment. -/
noncomputable section
namespace Wave3GScreenAndPoolLossCm

open BitTape BitXCode Filter Real IntegerInputScales
open PrivateVirtualUniform (prob prob_false prob_mono prob_prod prob_equiv)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass suffix_mass)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw rawRate)
open FairStoppedSuffix (Reader)

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7900000

/-- (a) The screen-missing event is relatively small on the admitted
experiment. -/
theorem screen_missing_relative
    (rh : RiemannHypothesis) (cg : CharacterAbel.GRH)
    {Bpriv ζ : ℚ} (bp : (0 : ℝ) < Bpriv) (zp : (0 : ℝ) < ζ)
    (zSmall : (ζ : ℝ) ≤ 1 / 4000)
    (rawSmall : (Wave3GPrivateTenCenteredVisit.rawRate Bpriv ζ : ℝ) < 3) :
    ∀ᶠ N : ℕ in atTop, ∀ (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N → ∀ (before fresh : ℕ) (admit : Seeded (Classes u v)
        (raw (u * v) Bpriv ζ) (before + fresh) → Prop),
      (∀ (I : KalaiClassLaw.Reduced (u * v))
        (draws : Fin (raw (u * v) Bpriv ζ) → KalaiClassLaw.Reduced (u * v)),
        (CofinalPrivateScreenDebitCm.missing rh cg I draws).depth ≤ before) →
      (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) ≤ prob admit →
      prob (fun x => admit x ∧
        readEvent
          (CofinalPrivateScreenDebitCm.missing rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i)))
          (fun flag => flag = true) (List.ofFn x.2.2)) ≤
        (1 / 100 : ℝ) * prob admit := by
  filter_upwards [CofinalPrivateScreenDebitCm.finite rh cg bp zp rawSmall,
    CofinalRelativeLossCm.restricted 1 (1 / 100) (1 / 4) ((ζ : ℝ) / 32) 1
      (by norm_num) (by norm_num) (by
        have h : (ζ : ℝ) / 32 ≤ (1 / 4000 : ℝ) / 32 :=
          div_le_div_of_nonneg_right zSmall (by norm_num)
        have h2 : (1 / 4000 : ℝ) / 32 = 1 / 128000 := by norm_num
        linarith only [h, h2])]
    with N screenBound relBound
  intro u v _ _ _ hN before fresh admit fits floor
  subst hN
  have absolute : prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
      readEvent
        (CofinalPrivateScreenDebitCm.missing rh cg
          (classEquiv.symm x.1)
          (fun i => classEquiv.symm (x.2.1 i)))
        (fun flag => flag = true) (List.ofFn x.2.2)) ≤
      1 * Real.exp (-1 * H (u * v)) := by
    let e := (Equiv.prodAssoc (Classes u v) (Fin (raw (u * v) Bpriv ζ) → Classes u v)
      (Word (before + fresh))).symm
    have reassoc := prob_equiv e (fun x : (Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) ×
        Word (before + fresh) =>
      readEvent
        (CofinalPrivateScreenDebitCm.missing rh cg
          (classEquiv.symm x.1.1)
          (fun i => classEquiv.symm (x.1.2 i)))
        (fun flag => flag = true) (List.ofFn x.2))
    change prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
        readEvent
          (CofinalPrivateScreenDebitCm.missing rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i)))
          (fun flag => flag = true) (List.ofFn x.2.2)) = _ at reassoc
    rw [reassoc]
    rw [prob_prod (fun (y : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v))
        (w : Word (before + fresh)) =>
      readEvent
        (CofinalPrivateScreenDebitCm.missing rh cg
          (classEquiv.symm y.1)
          (fun i => classEquiv.symm (y.2 i)))
        (fun flag => flag = true) (List.ofFn w))]
    have fibre (y : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) :
        prob (fun w : Word (before + fresh) =>
          readEvent
            (CofinalPrivateScreenDebitCm.missing rh cg
              (classEquiv.symm y.1)
              (fun i => classEquiv.symm (y.2 i)))
            (fun flag => flag = true) (List.ofFn w)) ≤ Real.exp (-H (u * v)) := by
      have hfit : (CofinalPrivateScreenDebitCm.missing rh cg
          (classEquiv.symm y.1)
          (fun i => classEquiv.symm (y.2 i))).depth ≤ before + fresh :=
        (fits _ _).trans (Nat.le_add_right before fresh)
      have h := screenBound (classEquiv.symm y.1)
        (fun i => classEquiv.symm (y.2 i)) (before + fresh) hfit
      simpa only [one_mul, neg_mul] using h
    calc
      _ ≤ (∑ _ : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v),
            Real.exp (-H (u * v))) /
          (Fintype.card (Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => fibre y))
          (Nat.cast_nonneg _)
      _ = Real.exp (-H (u * v)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_comm (Fintype.card _ : ℝ)]
        exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      _ = 1 * Real.exp (-1 * H (u * v)) := by simp only [one_mul, neg_one_mul]
  exact relBound _ admit _ floor absolute

private theorem mean_bound {A : Type*} (r : Reader A) (pay : A → ℝ) (bound : ℝ)
    (point : ∀ a, pay a ≤ bound) : r.mean pay ≤ bound := by
  induction r with
  | done a => exact point a
  | draw l r hl hr =>
    change (l.mean pay + r.mean pay) / 2 ≤ bound
    linarith only [hl, hr]

/-- (b) The Main-pool-miss event is relatively small on the admitted
experiment. -/
theorem main_pool_miss_relative
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {Bpriv ζ : ℚ} (zSmall : (ζ : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (odd : Odd N) (rough : MainPrivateGenusLimit.Rough N)
      (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N → ∀ (Bmain : ℚ) (n fields before fresh : ℕ),
      64 ≤ (u * v).size → n + 2 ≤ (u * v).size →
      4 ≤ Wave3GPrivateTenMainInputs.fieldHeight (u * v) →
      (u * v).size ≤ fields →
      ∀ (admit : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) → Prop),
      let cg := Link1AcceptedClosure.production_character_grh grh
      (∀ (seed : KalaiClassLaw.Reduced (u * v))
        (draws : Fin (raw (u * v) Bpriv ζ) → KalaiClassLaw.Reduced (u * v)),
        (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
          CofinalPrivateHistoryPlanCm.empty).depth ≤ before) →
      (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain).depth ≤ fresh →
      (CofinalRetimedFieldLawCm.reader (u * v)
        (Wave3GPrivateTenMainInputs.fieldHeight (u * v)) n
        (RetimedMainExactSetupCm.sigma (u * v) Bmain)).depth ≤ fresh →
      (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) ≤ prob admit →
      prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
        admit x ∧ ∃ res tail,
          (CofinalIdealPrivatePrefixCm.screens rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i))
            CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (res, tail) ∧
          readEvent
            (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain)
            (fun row => row = none) (tail.take fresh)) ≤
        (1 / 50 : ℝ) * prob admit := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [CofinalMainPoolMissCm.finite rh grh 1,
    CofinalMainSlotAvailabilityCm.fibre,
    AuxiliaryActualRootLaw.wide 16 (by norm_num),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0,
    CofinalRelativeLossCm.restricted 3 (1 / 50) (1 / 4) ((ζ : ℝ) / 32) 1
      (by norm_num) (by norm_num) (by
        have h : (ζ : ℝ) / 32 ≤ (1 / 4000 : ℝ) / 32 :=
          div_le_div_of_nonneg_right zSmall (by norm_num)
        have h2 : (1 / 4000 : ℝ) / 32 = 1 / 128000 := by norm_num
        linarith only [h, h2])]
    with N poolBound slotBound wideRoom timePos relBound
  intro odd rough u v _ _ _ hN Bmain n fields before fresh large dim height fieldFit admit
    cg' prefixFits poolFits singleFits floor
  subst hN
  have absolute : prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
      ∃ res tail,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm x.1)
          (fun i => classEquiv.symm (x.2.1 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (res, tail) ∧
        readEvent
          (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain)
          (fun row => row = none) (tail.take fresh)) ≤
      3 * Real.exp (-1 * H (u * v)) := by
    let e := (Equiv.prodAssoc (Classes u v) (Fin (raw (u * v) Bpriv ζ) → Classes u v)
      (Word (before + fresh))).symm
    have reassoc := prob_equiv e (fun x : (Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) ×
        Word (before + fresh) =>
      ∃ res tail,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm x.1.1)
          (fun i => classEquiv.symm (x.1.2 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2) = some (res, tail) ∧
        readEvent
          (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain)
          (fun row => row = none) (tail.take fresh))
    change prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
        ∃ res tail,
          (CofinalIdealPrivatePrefixCm.screens rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i))
            CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (res, tail) ∧
          readEvent
            (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain)
            (fun row => row = none) (tail.take fresh)) = _ at reassoc
    rw [reassoc]
    rw [prob_prod (fun (y : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v))
        (w : Word (before + fresh)) =>
      ∃ res tail,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm y.1)
          (fun i => classEquiv.symm (y.2 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn w) = some (res, tail) ∧
        readEvent
          (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain)
          (fun row => row = none) (tail.take fresh))]
    have fibre (y : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) :
        prob (fun w : Word (before + fresh) =>
          ∃ res tail,
            (CofinalIdealPrivatePrefixCm.screens rh cg
              (classEquiv.symm y.1)
              (fun i => classEquiv.symm (y.2 i))
              CofinalPrivateHistoryPlanCm.empty).read (List.ofFn w) = some (res, tail) ∧
            readEvent
              (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain)
              (fun row => row = none) (tail.take fresh)) ≤
          3 * Real.exp (-H (u * v)) := by
      have hfit : (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm y.1)
          (fun i => classEquiv.symm (y.2 i))
          CofinalPrivateHistoryPlanCm.empty).depth ≤ before :=
        prefixFits _ _
      rw [suffix_mass _ _ before fresh hfit]
      have point :
          prob (fun w : Word fresh =>
            readEvent
              (CofinalMainPoolAdmissionCm.field (u * v) n fields Bmain)
              (fun row => row = none) (List.ofFn w)) ≤
            3 * Real.exp (-H (u * v)) := by
        let seed := CofinalMainChildSampleAgreementCm.nativeSeed (u * v) n odd height
        have h := poolBound (n := n) (fields := fields) (fuel := fresh) (B := Bmain)
          large poolFits singleFits (fun Q r reached => by
            obtain ⟨bits, tailBits, seen⟩ := reached
            obtain ⟨hQ, hr, qUnit⟩ := CofinalReachedMainUnitInputsCm.address rh cg seen
            exact slotBound odd rough Bmain n Q r dim seed.base hQ hr qUnit
              (CofinalMainChildSampleAgreementCm.native_form (u * v) n odd height Q r))
        have halfBound : (1 / 2 : ℝ) ^ fields ≤ Real.exp (-H (u * v)) := by
          have one : (1 : ℝ) ≤ (u * v).size :=
            Nat.one_le_cast.mpr ((by decide : 1 ≤ 64).trans large)
          have size2 : ((u * v).size : ℝ) ≤ ((u * v).size : ℝ) ^ 2 :=
            le_self_pow₀ one (by decide)
          have root : Real.sqrt ((u * v).size : ℝ) ≤ ((u * v).size : ℝ) :=
            Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, size2⟩
          have h16 : 16 * H (u * v) ≤ (fields : ℝ) :=
            (wideRoom.trans root).trans (Nat.cast_le.mpr fieldFit)
          have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have he : Real.exp 1 ≤ (4 : ℝ) := by
              have := Real.exp_one_lt_d9
              linarith
            have hl := Real.log_le_log (Real.exp_pos 1) he
            rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hl
            push_cast at hl
            linarith
          have hfields0 : (0 : ℝ) ≤ (fields : ℝ) := Nat.cast_nonneg _
          have hmul : H (u * v) ≤ (fields : ℝ) * Real.log 2 := by
            have h1 : H (u * v) ≤ (fields : ℝ) * (1 / 2) := by linarith [h16, timePos]
            have h2 : (fields : ℝ) * (1 / 2) ≤ (fields : ℝ) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2 hfields0
            exact h1.trans h2
          have hpow : (1 / 2 : ℝ) ^ fields = Real.exp (-((fields : ℝ) * Real.log 2)) := by
            rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          rw [hpow]
          exact Real.exp_le_exp.mpr (by linarith)
        calc
          _ ≤ 2 * Real.exp (-(1 * H (u * v))) + (1 / 2 : ℝ) ^ fields := h
          _ ≤ 2 * Real.exp (-H (u * v)) + Real.exp (-H (u * v)) := by
            rw [one_mul]
            exact add_le_add (le_refl _) halfBound
          _ = 3 * Real.exp (-H (u * v)) := by ring
      exact mean_bound _ _ _ (fun _ => point)
    calc
      _ ≤ (∑ _ : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v),
            3 * Real.exp (-H (u * v))) /
          (Fintype.card (Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => fibre y))
          (Nat.cast_nonneg _)
      _ = 3 * Real.exp (-H (u * v)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_comm (Fintype.card _ : ℝ)]
        exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      _ = 3 * Real.exp (-1 * H (u * v)) := by simp only [neg_one_mul]
  exact relBound _ admit _ floor absolute

/-- Eligible-row Main job descriptor for the oversampled capped prefix. -/
structure EligibleJob (N k : ℕ) where
  plan : RetimedMainCallbackCm.Plan N
  setting : BitTape.Private.Entry.Setting k N
  lo : ℕ
  hi : ℕ
  start : ℕ
  rows : List (CappedPrivateDescendantSlotCm.Row N)
  eligible : CappedPrivateDescendantSlotCm.Row N → Prop

def EligibleJob.reader {N k : ℕ} (j : EligibleJob N k) : Reader (List T) :=
  MainJoinedSignedDriverCm.readRows j.plan j.setting j.lo j.hi j.start j.rows

structure EligiblePaid {N k : ℕ} (j : EligibleJob N k) (fresh : ℕ) : Prop where
  card : j.rows.length ≤ FifthOwnRationalPopulation.rationalCutoff N
  fit : ∀ row ∈ j.rows, row.original.endpoint.a ≤ N
  sound : ∀ row ∈ j.rows, MainStreamedDebitCm.SoundSource j.setting.s.Q j.setting.s.r
    (MainHybridReaderCm.source j.plan j.setting) row.factors
  good : ∀ row ∈ j.rows, j.eligible row → ∀ pe ∈ row.factors,
    (MainHybridFairReaderCm.root j.plan j.setting pe.1).mean MainStreamedDebitCm.failed ≤
      1 / (MainInternalDepthFirst.budgetScale N : ℝ)
  depth : j.reader.depth ≤ fresh

def eligibleMiss {N k : ℕ} (j : Option (EligibleJob N k)) (bits : List Bool) : Prop :=
  match j with
  | none => False
  | some job => readEvent job.reader
      (fun rs => 0 < CofinalMainCappedPrefixDebitCm.charged job.eligible job.rows rs) bits

def eligibleObserved {N k : ℕ} {X A : Type*} (before : X → Reader A)
    (next : X → A → Option (EligibleJob N k)) (cap fresh : ℕ) (x : X × Word (cap + fresh)) : Prop :=
  ∃ a tail, (before x.1).read (List.ofFn x.2) = some (a, tail) ∧
    eligibleMiss (next x.1 a) (tail.take fresh)

/-- (c) An eligible-row Main failure on the capped prefix has relative probability
at most `(1 / 20) * prob admit`. -/
theorem eligible_main_relative {ζ : ℚ} (zSmall : (ζ : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, ∀ {k cap fresh : ℕ} {X A : Type*} [Fintype X] [Nonempty X]
      (before : X → Reader A) (next : X → A → Option (EligibleJob N k))
      (admit cascadeMiss : X × Word (cap + fresh) → Prop),
      (∀ x, (before x).depth ≤ cap) →
      (∀ x a j, next x a = some j → EligiblePaid j fresh) →
      (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H N) ≤ prob admit →
      (∀ x, admit x → cascadeMiss x → eligibleObserved before next cap fresh x) →
      prob (fun x => admit x ∧ cascadeMiss x) ≤ (1 / 20 : ℝ) * prob admit := by
  filter_upwards [CofinalMainCappedPrefixChanceCm.finite,
    CofinalRelativeLossCm.restricted 1 (1 / 20) (1 / 4) ((ζ : ℝ) / 32) 1
      (by norm_num) (by norm_num) (by
        have h : (ζ : ℝ) / 32 ≤ (1 / 4000 : ℝ) / 32 :=
          div_le_div_of_nonneg_right zSmall (by norm_num)
        have h2 : (1 / 4000 : ℝ) / 32 = 1 / 128000 := by norm_num
        linarith only [h, h2])]
    with N capChance relPrice
  intro k cap fresh X A _ _ before next admit cascadeMiss fits paid floor covered
  have absPrice : prob (eligibleObserved before next cap fresh) ≤ 1 * Real.exp (-1 * H N) := by
    have point (x : X) (a : A) :
        prob (fun word : Word fresh => eligibleMiss (next x a) (List.ofFn word)) ≤
          Real.exp (-H N) := by
      cases h : next x a with
      | none =>
        change prob (fun _ : Word fresh => False) ≤ _
        rw [prob_false]
        exact (Real.exp_pos _).le
      | some job =>
        have load := paid x a job h
        exact capChance job.plan job.setting job.lo job.hi job.start job.rows
          job.eligible fresh load.card load.fit load.sound load.good load.depth
    unfold eligibleObserved
    rw [prob_prod (fun (x : X) (w : Word (cap + fresh)) =>
      ∃ a tail, (before x).read (List.ofFn w) = some (a, tail) ∧
        eligibleMiss (next x a) (tail.take fresh))]
    have leaf (x : X) :
        prob (fun w : Word (cap + fresh) =>
          ∃ a tail, (before x).read (List.ofFn w) = some (a, tail) ∧
            eligibleMiss (next x a) (tail.take fresh)) ≤ Real.exp (-H N) := by
      rw [suffix_mass (before x) (fun a bits => eligibleMiss (next x a) bits) cap fresh (fits x)]
      exact mean_bound _ _ _ (point x)
    calc
      _ ≤ (∑ _ : X, Real.exp (-H N)) / (Fintype.card X : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => leaf x))
          (Nat.cast_nonneg _)
      _ = Real.exp (-H N) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_comm (Fintype.card X : ℝ)]
        exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      _ = 1 * Real.exp (-1 * H N) := by simp only [one_mul, neg_one_mul]
  refine (prob_mono (p := fun x => admit x ∧ cascadeMiss x)
    (q := fun x => admit x ∧ eligibleObserved before next cap fresh x) ?_).trans
    (relPrice _ admit _ floor absPrice)
  intro x h
  exact ⟨h.1, covered x h.1 h.2⟩

end Wave3GScreenAndPoolLossCm

#print axioms Wave3GScreenAndPoolLossCm.screen_missing_relative
#print axioms Wave3GScreenAndPoolLossCm.main_pool_miss_relative
#print axioms Wave3GScreenAndPoolLossCm.eligible_main_relative
