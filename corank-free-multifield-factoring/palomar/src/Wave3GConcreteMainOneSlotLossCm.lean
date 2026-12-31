/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalRetimedFieldMissCm
public import CofinalRetimedCoefficientLossCm
public import CofinalMainPoolAdmissionCm
public import CofinalIdealPrivatePrefixCm
public import CofinalRelativeLossCm
public import CofinalIdealWinningFloorCm
public import Wave3GPrivateTenCenteredVisit
public import Wave3GConcretePhaseChronologyCm
public import KalaiCompositeRow
public import PrivateVirtualUniform
public import Link1AcceptedClosure
public import PaperTheorem
import all KalaiCompositeRow
import all PrivateVirtualUniform
import all PaperTheorem
import all CofinalRetimedFieldLawCm
import all FreshAuxReachedLawCm
import all ReachedPublicBlockReaderCm

@[expose] public section

/-! The one-slot Main pool non-row relative probability bound. -/
noncomputable section
namespace Wave3GConcreteMainOneSlotLossCm

open Filter Real IntegerInputScales
open FairStoppedSuffix FairStoppedSuffix.Reader
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open CofinalRetimedFieldLawCm (Raw)
open CofinalIdealWinningFloorCm (Seeded Word readEvent read_mass suffix_mass)
open KalaiCompositeRow (Classes classEquiv)
open Wave3GPrivateTenCenteredVisit (raw)
open PrivateVirtualUniform (prob prob_prod prob_equiv)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7900000

/-- The one-slot Main pool failure reader: reads the fresh address and, at a
row address, runs the single coefficient slot and reports whether it failed. -/
def mainOneSlotFailed (N n : ℕ) [NeZero N] (Bmain : ℚ) : Reader Bool :=
  (FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)).bind (fun out =>
    match out with
    | .row (Q, r) =>
      (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r).bind
        (fun o => .done o.failedFlag)
    | _ => .done true)

/-- The address non-row indicator. -/
def addrFail {N : ℕ} : Outcome N (ℕ × ℕ) → ℝ
  | .row _ => 0
  | _ => 1

/-- Deterministic dichotomy: when `mainOneSlotFailed` returns `false`, either
the 1-slot Main pool reader selects `some (raw leaf)` or the single slot
returned an early proper factor `.factor d safe`. -/
theorem not_mainOneSlotFailed_dichotomy {N n : ℕ} [NeZero N] (Bmain : ℚ)
    {bits rest : List Bool}
    (hit : (mainOneSlotFailed N n Bmain).read bits = some (false, rest)) :
    (∃ Q r mid leaf,
      (FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)).read bits =
        some (.row (Q, r), mid) ∧
      (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r).read mid =
        some (.row leaf, rest) ∧
      (CofinalMainPoolAdmissionCm.field N n 1 Bmain).read bits =
        some (some (CofinalMainPoolLawCm.raw leaf), rest)) ∨
    (∃ Q r mid d safe,
      (FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)).read bits =
        some (.row (Q, r), mid) ∧
      (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r).read mid =
        some (.factor d safe, rest)) := by
  unfold mainOneSlotFailed at hit
  rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hit
  obtain ⟨out, mid, addr, hrest⟩ := hit
  cases out with
  | failed =>
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false] at hrest
    exact False.elim hrest.1
  | factor d safe =>
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false] at hrest
    exact False.elim hrest.1
  | row address =>
    obtain ⟨Q, r⟩ := address
    dsimp only at hrest
    rw [Wave3GConcretePhaseChronologyCm.reader_read_bind_iff] at hrest
    obtain ⟨o, tail, slot, hdone⟩ := hrest
    simp only [Reader.read, Option.some.injEq, Prod.mk.injEq] at hdone
    obtain ⟨hflag, rfl⟩ := hdone
    cases o with
    | failed =>
      cases hflag
    | factor d safe =>
      exact Or.inr ⟨Q, r, mid, d, safe, addr, slot⟩
    | row leaf =>
      refine Or.inl ⟨Q, r, mid, leaf, addr, slot, ?_⟩
      have poolEq : (FreshAuxPaidPoolCm.pool
          (RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r) 1).read mid =
          RetimedMainNoisePoolCm.poolRun (N := N) (RetimedMainExactSetupCm.sigma N Bmain)
            (BitYSetup.Field.baseForm N n) Q r 1 mid :=
        CofinalMainPoolLawCm.pool_eq N n Q r (RetimedMainExactSetupCm.sigma N Bmain) 1 mid
      have poolHit : RetimedMainNoisePoolCm.poolRun (N := N) (RetimedMainExactSetupCm.sigma N Bmain)
          (BitYSetup.Field.baseForm N n) Q r 1 mid =
          some ([.row leaf], tail) := by
        rw [← poolEq]
        simp only [FreshAuxPaidPoolCm.pool, Reader.execute_bind, slot]
        rfl
      have head : AcceptedFieldArchiveCm.accepted ([.row leaf] : List (Outcome N (Accepted n))).reverse =
          leaf :: [] := by
        simp [AcceptedFieldArchiveCm.accepted]
      have sel := CofinalMainPoolLawCm.reads_head (N := N) (n := n)
        (σ := RetimedMainExactSetupCm.sigma N Bmain) (fields := 1) (Q := Q) (r := r)
        (bits := bits) (rest := mid) (tail := tail) (rows := [.row leaf])
        (a := leaf) (later := []) addr poolHit head
      simpa only [CofinalMainPoolAdmissionCm.field] using sel

private theorem depth_bind_mono {A B C : Type*} (r : Reader A)
    (f : A → Reader B) (g : A → Reader C)
    (h : ∀ a, (f a).depth ≤ (g a).depth) :
    (r.bind f).depth ≤ (r.bind g).depth := by
  induction r with
  | done a => exact h a
  | draw l r ihl ihr =>
    simp only [Reader.bind, Reader.depth]
    omega

/-- The depth of `mainOneSlotFailed` is at most the depth of the one-slot
Main pool field reader. -/
theorem depth_le_field (N n : ℕ) [NeZero N] (Bmain : ℚ) :
    (mainOneSlotFailed N n Bmain).depth ≤
      (CofinalMainPoolAdmissionCm.field N n 1 Bmain).depth := by
  unfold mainOneSlotFailed CofinalMainPoolAdmissionCm.field CofinalMainPoolLawCm.selectReader
  apply depth_bind_mono
  intro out
  cases out with
  | failed => simp [Reader.depth]
  | factor _ _ => simp [Reader.depth]
  | row address =>
    obtain ⟨Q, r⟩ := address
    simp only [FreshAuxPaidPoolCm.pool, Reader.bind,
      Wave3GConcretePhaseChronologyCm.reader_depth_bind_done]
    exact le_rfl

/-- The mean of `mainOneSlotFailed` is at most `5 * exp (- H N)`. -/
theorem mainOneSlotFailed_mean (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {Bmain : ℚ} (positive : (0 : ℝ) < Bmain) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
      ∀ (n : ℕ), n + 2 ≤ N.size →
        (mainOneSlotFailed N n Bmain).mean
          (fun b => PrivateVirtualUniform.indicator (b = true)) ≤
          5 * Real.exp (- H N) := by
  let cg : CharacterAbel.GRH := Link1AcceptedClosure.production_character_grh grh
  have prime := NativeLiteralPrimeTest.correct rh cg
  filter_upwards [CofinalRetimedFieldMissCm.finite_main rh cg 1,
    CofinalRetimedCoefficientLossCm.at_address positive 1 zero_lt_one,
    (AuxiliaryFieldGeometry.heightTop Wave3GPrivateTenMainInputs.δ
      (by norm_num [Wave3GPrivateTenMainInputs.δ, TenScreenSchedule.delta_10])).eventually_ge_atTop 4,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N miss coeff height large
  intro nz odd rough n dim
  obtain ⟨env, envBound⟩ := miss
  let A := FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)
  let S := fun (Q r : ℕ) =>
    RetimedMainNoiseSlotCm.reader (RetimedMainExactSetupCm.sigma N Bmain) N n Q r
  let f : Outcome N (ℕ × ℕ) → ℝ := fun out =>
    match out with
    | .row (Q, r) => (S Q r).mean CofinalRetimedCoefficientLossCm.missed
    | _ => 1
  let g : Outcome N (ℕ × ℕ) → ℝ := fun out => addrFail out + 3 * Real.exp (- H N)
  have step : (mainOneSlotFailed N n Bmain).mean
      (fun b => PrivateVirtualUniform.indicator (b = true)) = A.mean f := by
    unfold mainOneSlotFailed
    rw [Reader.mean_bind]
    apply congrArg A.mean
    funext out
    cases out with
    | failed => simp [Reader.mean, f, PrivateVirtualUniform.indicator]
    | factor d safe => simp [Reader.mean, f, PrivateVirtualUniform.indicator]
    | row address =>
      obtain ⟨Q, r⟩ := address
      rw [Reader.mean_bind]
      simp only [Reader.mean, f]
      congr 1
      funext o
      cases h : o.failedFlag <;>
        simp [PrivateVirtualUniform.indicator, CofinalRetimedCoefficientLossCm.missed, h]
  have mono : A.mean f ≤ A.mean g := by
    apply RoughFieldProbeComposition.mean_mono_reached
    intro out found
    cases out with
    | failed =>
      simp only [f, g, addrFail]
      have h0 : (0 : ℝ) ≤ 3 * Real.exp (- H N) := by positivity
      linarith
    | factor d safe =>
      simp only [f, g, addrFail]
      have h0 : (0 : ℝ) ≤ 3 * Real.exp (- H N) := by positivity
      linarith
    | row address =>
      obtain ⟨Q, r⟩ := address
      simp only [f, g, addrFail, zero_add]
      obtain ⟨bits, tail, seen⟩ := found
      obtain ⟨hQ, hr, unit⟩ := CofinalMainPoolAdmissionCm.address prime seen
      have paid := coeff odd rough dim height hQ hr unit
      simpa only [one_mul] using paid
  have split : A.mean g = A.mean addrFail + 3 * Real.exp (- H N) := by
    have hg : g = fun out => addrFail out + (fun _ : Outcome N (ℕ × ℕ) => 3 * Real.exp (- H N)) out := rfl
    rw [hg, Reader.mean_add, Reader.mean_const]
  have addrBound : A.mean addrFail ≤ 2 * Real.exp (- H N) := by
    let R0 := CofinalRetimedFieldLawCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N) n
      (RetimedMainExactSetupCm.sigma N Bmain)
    have eq : A.mean addrFail =
        R0.mean (fun a => PrivateVirtualUniform.indicator (a = none)) := by
      unfold R0 CofinalRetimedFieldLawCm.reader
      rw [Reader.mean_bind]
      apply congrArg A.mean
      funext out
      cases out with
      | failed => simp [Reader.mean, addrFail, PrivateVirtualUniform.indicator]
      | factor d safe => simp [Reader.mean, addrFail, PrivateVirtualUniform.indicator]
      | row address =>
        obtain ⟨Q, r⟩ := address
        rw [Reader.mean_bind]
        have hfun : (fun xs : SharedRootDrawCm.Coefficients =>
            (Reader.done (some ((Q, r), xs) : Option Raw)).mean
              (fun a => PrivateVirtualUniform.indicator (a = none))) =
            (fun _ => (0 : ℝ)) := by
          funext xs
          simp [Reader.mean, PrivateVirtualUniform.indicator]
        rw [hfun, Reader.mean_const]
        rfl
    have read := CofinalIdealWinningFloorCm.read_mass R0 (fun a => a = none) R0.depth le_rfl
    have bound := envBound n R0.depth Bmain large le_rfl
    rw [one_mul] at bound
    rw [eq, ← read]
    exact bound
  linarith only [step, mono, split, addrBound]

private theorem mean_bound {A : Type*} (r : Reader A) (pay : A → ℝ) (bound : ℝ)
    (point : ∀ a, pay a ≤ bound) : r.mean pay ≤ bound := by
  induction r with
  | done a => exact point a
  | draw l r hl hr =>
    change (l.mean pay + r.mean pay) / 2 ≤ bound
    linarith only [hl, hr]

/-- The one-slot Main pool non-row relative probability bound on `Seeded`. -/
theorem main_one_slot_failed_relative (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) {Bmain Bpriv ζ : ℚ}
    (positive : (0 : ℝ) < Bmain) (zSmall : (ζ : ℝ) ≤ 1 / 4000) :
    ∀ᶠ N : ℕ in atTop, ∀ (odd : Odd N) (rough : MainPrivateGenusLimit.Rough N)
      (u v : ℕ) [Fact (2 < u)] [Fact (2 < v)] [NeZero (u * v)],
      u * v = N → ∀ (n before fresh : ℕ),
      n + 2 ≤ (u * v).size →
      ∀ (admit : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) → Prop),
      let cg := Link1AcceptedClosure.production_character_grh grh
      (∀ (seed : KalaiClassLaw.Reduced (u * v))
        (draws : Fin (raw (u * v) Bpriv ζ) → KalaiClassLaw.Reduced (u * v)),
        (CofinalIdealPrivatePrefixCm.screens rh cg seed draws
          CofinalPrivateHistoryPlanCm.empty).depth ≤ before) →
      (CofinalMainPoolAdmissionCm.field (u * v) n 1 Bmain).depth ≤ fresh →
      (1 / 4 : ℝ) * Real.exp (-((ζ : ℝ) / 32) * H (u * v)) ≤ prob admit →
      prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
        admit x ∧ ∃ res tail,
          (CofinalIdealPrivatePrefixCm.screens rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i))
            CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (res, tail) ∧
          readEvent (mainOneSlotFailed (u * v) n Bmain)
            (fun b => b = true) (tail.take fresh)) ≤
        (1 / 50 : ℝ) * prob admit := by
  let cg : CharacterAbel.GRH := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [mainOneSlotFailed_mean rh grh positive,
    CofinalRelativeLossCm.restricted 5 (1 / 50) (1 / 4) ((ζ : ℝ) / 32) 1
      (by norm_num) (by norm_num) (by
        have h : (ζ : ℝ) / 32 ≤ (1 / 4000 : ℝ) / 32 :=
          div_le_div_of_nonneg_right zSmall (by norm_num)
        have h2 : (1 / 4000 : ℝ) / 32 = 1 / 128000 := by norm_num
        linarith only [h, h2])]
    with N meanBound relBound
  intro odd rough u v _ _ _ hN n before fresh dim admit cg' prefixFits fieldFits floor
  subst hN
  have slotFits : (mainOneSlotFailed (u * v) n Bmain).depth ≤ fresh :=
    (depth_le_field (u * v) n Bmain).trans fieldFits
  have absolute : prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
      ∃ res tail,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm x.1)
          (fun i => classEquiv.symm (x.2.1 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (res, tail) ∧
        readEvent (mainOneSlotFailed (u * v) n Bmain)
          (fun b => b = true) (tail.take fresh)) ≤
      5 * Real.exp (-1 * H (u * v)) := by
    let e := (Equiv.prodAssoc (Classes u v) (Fin (raw (u * v) Bpriv ζ) → Classes u v)
      (Word (before + fresh))).symm
    have reassoc := prob_equiv e (fun x : (Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) ×
        Word (before + fresh) =>
      ∃ res tail,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm x.1.1)
          (fun i => classEquiv.symm (x.1.2 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2) = some (res, tail) ∧
        readEvent (mainOneSlotFailed (u * v) n Bmain)
          (fun b => b = true) (tail.take fresh))
    change prob (fun x : Seeded (Classes u v) (raw (u * v) Bpriv ζ) (before + fresh) =>
        ∃ res tail,
          (CofinalIdealPrivatePrefixCm.screens rh cg
            (classEquiv.symm x.1)
            (fun i => classEquiv.symm (x.2.1 i))
            CofinalPrivateHistoryPlanCm.empty).read (List.ofFn x.2.2) = some (res, tail) ∧
          readEvent (mainOneSlotFailed (u * v) n Bmain)
            (fun b => b = true) (tail.take fresh)) = _ at reassoc
    rw [reassoc]
    rw [prob_prod (fun (y : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v))
        (w : Word (before + fresh)) =>
      ∃ res tail,
        (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm y.1)
          (fun i => classEquiv.symm (y.2 i))
          CofinalPrivateHistoryPlanCm.empty).read (List.ofFn w) = some (res, tail) ∧
        readEvent (mainOneSlotFailed (u * v) n Bmain)
          (fun b => b = true) (tail.take fresh))]
    have fibre (y : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) :
        prob (fun w : Word (before + fresh) =>
          ∃ res tail,
            (CofinalIdealPrivatePrefixCm.screens rh cg
              (classEquiv.symm y.1)
              (fun i => classEquiv.symm (y.2 i))
              CofinalPrivateHistoryPlanCm.empty).read (List.ofFn w) = some (res, tail) ∧
            readEvent (mainOneSlotFailed (u * v) n Bmain)
              (fun b => b = true) (tail.take fresh)) ≤
          5 * Real.exp (-H (u * v)) := by
      have hfit : (CofinalIdealPrivatePrefixCm.screens rh cg
          (classEquiv.symm y.1)
          (fun i => classEquiv.symm (y.2 i))
          CofinalPrivateHistoryPlanCm.empty).depth ≤ before :=
        prefixFits _ _
      rw [suffix_mass _ _ before fresh hfit]
      have point : prob (fun w : Word fresh =>
          readEvent (mainOneSlotFailed (u * v) n Bmain)
            (fun b => b = true) (List.ofFn w)) ≤ 5 * Real.exp (-H (u * v)) := by
        rw [read_mass _ _ fresh slotFits]
        exact meanBound odd rough n dim
      exact mean_bound _ _ _ (fun _ => point)
    calc
      _ ≤ (∑ _ : Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v),
            5 * Real.exp (-H (u * v))) /
          (Fintype.card (Classes u v × (Fin (raw (u * v) Bpriv ζ) → Classes u v)) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => fibre y))
          (Nat.cast_nonneg _)
      _ = 5 * Real.exp (-H (u * v)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_comm (Fintype.card _ : ℝ)]
        exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      _ = 5 * Real.exp (-1 * H (u * v)) := by simp only [neg_one_mul]
  exact relBound _ admit _ floor absolute

end Wave3GConcreteMainOneSlotLossCm

#print axioms Wave3GConcreteMainOneSlotLossCm.mainOneSlotFailed
#print axioms Wave3GConcreteMainOneSlotLossCm.not_mainOneSlotFailed_dichotomy
#print axioms Wave3GConcreteMainOneSlotLossCm.depth_le_field
#print axioms Wave3GConcreteMainOneSlotLossCm.mainOneSlotFailed_mean
#print axioms Wave3GConcreteMainOneSlotLossCm.main_one_slot_failed_relative
