/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalRetimedFieldMissCm
public import CofinalRetimedCoefficientLossCm
public import FreshAuxReachedLawCm
public import CofinalIdealProbeLossCm
public import GroupedAuxFairCm
public import Wave3GMainTerminalGuard
public import FreshAuxUnitDebitCm
public import FreshAuxPaidPoolCm
public import CofinalIdealWinningFloorCm
import all Wave3GAuxSourcePopulation
import all FreshAuxReachedLawCm
import all CofinalRetimedFieldLawCm
import all ReachedPublicBlockReaderCm

@[expose] public section

noncomputable section
namespace Wave3GAuxOneSlotAndProbeCm

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 7500000

open Filter Real FiniteExpectation OriginalFieldLaw IntegerInputScales
open FifthIncoming FifthIncomingPublic
open OriginalFiniteCoefficientLaw CompatibleFiniteRoots PhysicalAcceptedMoments
open PhysicalAuxiliaryCountLaw PhysicalFiniteSampler
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted finish)
open BitYSetup.Field (baseForm)
open FifthOwnRationalPopulation hiding fieldHeight
open Wave3GPrivateTenMainInputs (fieldHeight)
open AuxiliaryPrintedScales (height)
open FairStoppedSuffix (Reader)
open FairStoppedSuffix.Reader
open CofinalIdealWinningFloorCm (readEvent)
open private height_sq from Wave3GAuxSourcePopulation
open scoped Classical Topology BigOperators

/-! ## 1. Exact fair-bit prefix reader -/

def exactBits : ℕ → FairStoppedSuffix.Reader (List Bool)
  | 0 => .done []
  | m + 1 =>
      .draw
        ((exactBits m).bind fun bs => .done (false :: bs))
        ((exactBits m).bind fun bs => .done (true :: bs))

private theorem bind_done_depth {α β : Type*} (s : Reader α) (g : α → β) :
    (s.bind fun x => .done (g x)).depth = s.depth := by
  induction s with
  | done x => rfl
  | draw l r ihl ihr =>
    simp [Reader.bind, Reader.depth, ihl, ihr]

private theorem bind_done_assoc {α β γ : Type*} (s : Reader α) (g : α → β) (h : β → Reader γ) :
    (s.bind fun x => .done (g x)).bind h = s.bind fun x => h (g x) := by
  induction s with
  | done x => rfl
  | draw l r ihl ihr =>
    simp [Reader.bind, ihl, ihr]

theorem exactBits_depth (m : ℕ) : (exactBits m).depth = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [exactBits, Reader.depth, bind_done_depth, ih, max_self]

theorem exactBits_read (m : ℕ) (bits : List Bool) (h : m ≤ bits.length) :
    (exactBits m).read bits = some (bits.take m, bits.drop m) := by
  induction m generalizing bits with
  | zero => simp [exactBits, Reader.read]
  | succ m ih =>
    cases bits with
    | nil => simp at h
    | cons b rest =>
      simp only [List.length_cons] at h
      have h' : m ≤ rest.length := by omega
      cases b with
      | false =>
        simp only [exactBits, Reader.read, execute_bind]
        rw [ih rest h']
        simp [List.take_succ_cons, List.drop_succ_cons]
      | true =>
        simp only [exactBits, Reader.read, execute_bind]
        rw [ih rest h']
        simp [List.take_succ_cons, List.drop_succ_cons]

theorem exactBits_readEvent_mean {B : Type*} (m : ℕ) (r : FairStoppedSuffix.Reader B)
    (test : B → Prop) (fits : r.depth ≤ m) :
    ((exactBits m).bind fun bs =>
        .done (CofinalIdealWinningFloorCm.readEvent r test bs)).mean
        PrivateVirtualUniform.indicator =
      r.mean (fun b => PrivateVirtualUniform.indicator (test b)) := by
  induction r generalizing m with
  | done b =>
    have : (fun bs : List Bool =>
        PrivateVirtualUniform.indicator
          (CofinalIdealWinningFloorCm.readEvent (.done b) test bs)) =
        fun _ => PrivateVirtualUniform.indicator (test b) := by
      funext bs
      simp [CofinalIdealWinningFloorCm.readEvent, Reader.read]
    rw [Reader.mean_bind]
    simp only [Reader.mean, this]
    exact (exactBits m).mean_const _
  | draw l r' ihl ihr =>
    have hd : (Reader.draw l r').depth = max l.depth r'.depth + 1 := rfl
    rw [hd] at fits
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hl : l.depth ≤ m' := by omega
    have hr : r'.depth ≤ m' := by omega
    have hsplit : ((exactBits (m' + 1)).bind fun bs =>
        .done (readEvent (.draw l r') test bs)) =
        .draw
          ((exactBits m').bind fun bs => .done (readEvent l test bs))
          ((exactBits m').bind fun bs => .done (readEvent r' test bs)) := by
      simp only [exactBits, Reader.bind, bind_done_assoc]
      rfl
    rw [hsplit]
    change (((exactBits m').bind fun bs => .done (readEvent l test bs)).mean
        PrivateVirtualUniform.indicator +
      ((exactBits m').bind fun bs => .done (readEvent r' test bs)).mean
        PrivateVirtualUniform.indicator) / 2 =
      (l.mean (fun b => PrivateVirtualUniform.indicator (test b)) +
       r'.mean (fun b => PrivateVirtualUniform.indicator (test b))) / 2
    rw [ihl m' hl, ihr m' hr]

/-! ## 2. Probe after exact prefix -/

theorem probe_after_exact_prefix {A : Type*} {N : ℕ} {k : A → ℕ}
    {n : ∀ a, NativeMixedLedger.FieldSlot (k a) → ℕ}
    (before : FairStoppedSuffix.Reader A) (cap : A → ℕ)
    (P : ∀ a, (i : NativeMixedLedger.FieldSlot (k a)) →
      NativeInitializedField.Proposal N (n a i))
    (ok : BitYProbeCount.Correct) (admit : A → Prop)
    (fits : ∀ a, admit a → (FreshProbeTapeCm.reader (P a) ok).depth ≤ cap a)
    (paid : ∀ a, admit a →
      (FreshProbeTapeCm.reader (P a) ok).mean
        (fun out => PrivateVirtualUniform.indicator
          (NativeProbeRejectionTable.Bad (LateUniformProbeFamily.Good (P a)) out)) ≤ 1 / 64) :
    (before.bind fun a => (exactBits (cap a)).bind fun bs =>
        .done (admit a ∧ CofinalIdealWinningFloorCm.readEvent
          (FreshProbeTapeCm.reader (P a) ok)
          (NativeProbeRejectionTable.Bad (LateUniformProbeFamily.Good (P a))) bs)).mean
        PrivateVirtualUniform.indicator ≤
      (1 / 64 : ℝ) * before.mean
        (fun a => PrivateVirtualUniform.indicator (admit a)) := by
  rw [Reader.mean_bind, mul_comm (1 / 64 : ℝ), ← Reader.mean_mul]
  apply PrintedDovetailRound.mean_mono
  intro a
  by_cases ha : admit a
  · have h1 : (fun bs : List Bool =>
        Reader.done
          (admit a ∧ CofinalIdealWinningFloorCm.readEvent
            (FreshProbeTapeCm.reader (P a) ok)
            (NativeProbeRejectionTable.Bad (LateUniformProbeFamily.Good (P a))) bs)) =
        fun bs => Reader.done
          (CofinalIdealWinningFloorCm.readEvent
            (FreshProbeTapeCm.reader (P a) ok)
            (NativeProbeRejectionTable.Bad (LateUniformProbeFamily.Good (P a))) bs) := by
      funext bs
      simp [ha]
    rw [h1, exactBits_readEvent_mean (cap a) (FreshProbeTapeCm.reader (P a) ok)
      (NativeProbeRejectionTable.Bad (LateUniformProbeFamily.Good (P a))) (fits a ha)]
    simpa [PrivateVirtualUniform.indicator, ha] using paid a ha
  · rw [Reader.mean_bind]
    have h0 : (fun bs : List Bool =>
        (Reader.done
          (admit a ∧ CofinalIdealWinningFloorCm.readEvent
            (FreshProbeTapeCm.reader (P a) ok)
            (NativeProbeRejectionTable.Bad (LateUniformProbeFamily.Good (P a))) bs)).mean
          PrivateVirtualUniform.indicator) =
        fun _ => (0 : ℝ) := by
      funext bs
      simp [Reader.mean, PrivateVirtualUniform.indicator, ha]
    rw [h0]
    simp [Reader.mean_const, PrivateVirtualUniform.indicator, ha]

/-! ## 3. Slot acceptance -/

def slotAccepted (N n : ℕ) [NeZero N] (out : Option FreshAuxReachedLawCm.Raw) : Prop :=
  ∃ leaf Q r xs, out = some ((Q, r), xs) ∧
    SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r xs = .row leaf

/-! ## 4. One-slot miss -/

private theorem slot_exponential_aux (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, PhysicalRationalEpochRate.slotPrice N ≤ exp (-(K * H N)) := by
  let scale := 16 * (max K 0 + 1)
  have sp : 0 < scale := mul_pos (by norm_num)
    (by have := le_max_right K (0 : ℝ); linarith)
  filter_upwards [AuxiliaryActualRootLaw.wide scale sp,
    timeTop.eventually_ge_atTop (log 2),
    InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N room time size
  have H0 : 0 ≤ H N := (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans time
  have one : (1 : ℝ) ≤ N.size := Nat.one_le_cast.mpr size
  have size2 : (N.size : ℝ) ≤ (N.size : ℝ) ^ 2 := le_self_pow₀ one (by decide)
  have root : sqrt (N.size : ℝ) ≤ (N.size : ℝ) :=
    sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, size2⟩
  have paid := mul_le_mul_of_nonneg_right (le_max_left K 0) H0
  have enough := room.trans (root.trans size2)
  dsimp only [scale] at enough
  unfold PhysicalRationalEpochRate.slotPrice
  rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_add]
  exact exp_le_exp.mpr (by linarith only [enough, time, paid])

theorem aux_one_slot_miss (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {δ : ℝ} (dp : 0 < δ) (K : ℝ) (gain : 0 < K) :
    ∀ᶠ N : ℕ in atTop,
      ∃ env : 0 < FifthIncoming.envSize (AuxiliaryPrintedScales.height δ N),
        ∀ [NeZero N], Odd N → MainPrivateGenusLimit.Rough N →
        ∀ {n : ℕ}, n + 2 ≤ N.size →
          (FreshAuxReachedLawCm.reader N (AuxiliaryPrintedScales.height δ N) n).mean
            (fun out => PrivateVirtualUniform.indicator (¬slotAccepted N n out)) ≤
            5 * Real.exp (-(K * IntegerInputScales.H N)) := by
  filter_upwards [FreshAuxUnitDebitCm.eventual rh dp K,
    slot_exponential_aux K,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually_ge_atTop 32,
    (AuxiliaryFieldGeometry.heightTop δ dp).eventually AuxiliaryFieldGeometry.priceSmall,
    Filter.eventually_gt_atTop (0 : ℕ),
    Wave3GMainTerminalGuard.rejection K 0 gain le_rfl
      (fun N => SharedRootDrawCm.noise N)
      (Filter.Eventually.of_forall fun _ => le_rfl),
    InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    AuxiliaryActualRootLaw.wide K gain] with N unit slot heightLarge price pos guard large largeExponent
  obtain ⟨env, bad⟩ := unit
  refine ⟨env, ?_⟩
  intro nz odd rough n degree
  let M := AuxiliaryPrintedScales.height δ N
  let R := FreshAuxReachedLawCm.reader N M n
  let L := PhysicalUnmarkedLaw.rational M env
  let live := PhysicalRationalEpochTape.live M N.size
  let σ := SharedRootDrawCm.noise N
  let jp : 0 < N.size := (by decide : 0 < 64).trans_le large
  let sp : 0 < σ := SharedRootDrawCm.noise_pos N
  have heightPos : 0 < M := (by decide : 0 < 32).trans_le heightLarge
  have heightLe : M ≤ N := (Nat.le_mul_of_pos_right _ heightPos).trans
    (by simpa only [pow_two] using height_sq (κ := δ) pos)
  have loss : 1 - live ≤ exp (-(K * H N)) :=
    (PhysicalRationalEpochRate.slot_loss rh heightLarge heightLe price env).trans slot
  have liveB := PhysicalRationalEpochRate.live_bounds M N.size
  have bad' : L.prob (fun a => ¬IsUnit (a.1 : ZMod N)) ≤ exp (-(K * H N)) := bad
  have badScaled := (mul_le_mul_of_nonneg_left bad' liveB.1).trans
    (mul_le_of_le_one_left (exp_pos _).le liveB.2)
  -- Decompose the miss indicator.
  have decompose : ∀ out : Option FreshAuxReachedLawCm.Raw,
      PrivateVirtualUniform.indicator (¬slotAccepted N n out) =
        (if out = none then (1 : ℝ) else 0) +
        out.elim 0 (fun z =>
          PrivateVirtualUniform.indicator
            (¬∃ leaf, SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n)
              z.1.1 z.1.2 z.2 = .row leaf)) := by
    intro out
    cases out with
    | none =>
      simp [PrivateVirtualUniform.indicator, slotAccepted]
    | some z =>
      obtain ⟨⟨Q, r⟩, xs⟩ := z
      by_cases h : ∃ leaf, SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n)
          Q r xs = .row leaf
      · have acc : slotAccepted N n (some ((Q, r), xs)) := ⟨h.choose, Q, r, xs, rfl, h.choose_spec⟩
        simp [PrivateVirtualUniform.indicator, acc, h]
      · have nacc : ¬slotAccepted N n (some ((Q, r), xs)) := by
          rintro ⟨leaf, Q', r', xs', heq, hres⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
          exact h ⟨leaf, hres⟩
        simp [PrivateVirtualUniform.indicator, nacc, h]
  rw [show (fun out => PrivateVirtualUniform.indicator (¬slotAccepted N n out)) =
      fun out => (if out = none then (1 : ℝ) else 0) +
        out.elim 0 (fun z =>
          PrivateVirtualUniform.indicator
            (¬∃ leaf, SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n)
              z.1.1 z.1.2 z.2 = .row leaf)) from funext decompose]
  rw [R.mean_add]
  -- First term: none mass.
  have noneMass : R.mean (fun out => if out = none then (1 : ℝ) else 0) ≤
      2 * exp (-(K * H N)) := by
    have partition : R.mean (fun out => if out = none then (1 : ℝ) else 0) +
        R.mean (fun out => out.elim 0 (fun _ => (1 : ℝ))) = 1 := by
      rw [← R.mean_add]
      have pointwise : (fun out : Option FreshAuxReachedLawCm.Raw =>
          (if out = none then (1 : ℝ) else 0) +
          out.elim 0 (fun _ => (1 : ℝ))) = fun _ => 1 := by
        funext out
        cases out <;> simp
      rw [pointwise, R.mean_const]
    have accepted : R.mean (fun out => out.elim 0 (fun _ => (1 : ℝ))) =
        live * (1 - L.prob (fun a => ¬IsUnit (a.1 : ZMod N))) := by
      dsimp only [R]
      rw [FreshAuxReachedLawCm.exact_mean (M := M) (n := n)
        ((by decide : 0 < 64).trans_le large) (NativeLiteralPrimeTest.correct rh grh) env]
      congr 1
      rw [jointMean]
      have marginal : (fun a : ℕ × ℕ =>
          (SharedRootDrawCm.coefficientLaw N n jp).mean
            (fun _ => if IsUnit (a.1 : ZMod N) then (1 : ℝ) else 0)) =
          fun a => (1 : ℝ) - (if ¬IsUnit (a.1 : ZMod N) then 1 else 0) := by
        funext a
        rw [Law.mean_const]
        by_cases unit : IsUnit (a.1 : ZMod N) <;> simp [unit]
      rw [marginal]
      change L.mean (fun a => (1 : ℝ) - (if ¬IsUnit (a.1 : ZMod N) then 1 else 0)) = _
      rw [L.mean_sub, L.mean_const, Law.prob]
      congr!
    rw [accepted] at partition
    have badScaled' := (mul_le_mul_of_nonneg_left bad' liveB.1).trans
      (mul_le_of_le_one_left (exp_pos _).le liveB.2)
    linarith only [partition, loss, badScaled']
  -- Second term: coefficient miss.
  have coeffMiss : R.mean (fun out => out.elim 0 (fun z =>
      PrivateVirtualUniform.indicator
        (¬∃ leaf, SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n)
          z.1.1 z.1.2 z.2 = .row leaf))) ≤ 3 * exp (-(K * H N)) := by
    dsimp only [R]
    rw [FreshAuxReachedLawCm.exact_mean (M := M) (n := n)
      ((by decide : 0 < 64).trans_le large) (NativeLiteralPrimeTest.correct rh grh) env]
    let f : FreshAuxReachedLawCm.Raw → ℝ := fun z =>
      PrivateVirtualUniform.indicator
        (¬∃ leaf, SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n)
          z.1.1 z.1.2 z.2 = .row leaf)
    have jointBound : (OriginalFieldLaw.joint L
        (fun _ => SharedRootDrawCm.coefficientLaw N n jp)).mean
        (fun x => if IsUnit (x.1.1 : ZMod N) then f (x.1, x.2) else 0) ≤
        3 * exp (-(K * H N)) := by
      rw [jointMean]
      have innerBound : ∀ (Q r : ℕ), Q ∈ fieldPrimes M → r ∈ offsets M →
          (SharedRootDrawCm.coefficientLaw N n jp).mean
            (fun xs => if IsUnit (Q : ZMod N) then f ((Q, r), xs) else 0) ≤
          3 * exp (-(K * H N)) := by
        intro Q r hQ hr
        by_cases unit : IsUnit (Q : ZMod N)
        · simp only [unit, ite_true]
          let seed := BitOrderedBaseSeed.seed N n M odd ((by decide : 4 ≤ 32).trans heightLarge)
          let g := emptySystem (n + 2)
          let P := vectors σ N.size sp jp (n + 2)
          let S := accepts id g.event
          let A := accept (N := N) Q r (seed.base.form Q r)
          have form : seed.base.form Q r = baseForm N n Q r := rfl
          have idx : log (g.index : ℝ) ≤ (0 : ℝ) * H N := by
            have index : g.index = 1 := by simp [g, CompatibleFiniteRoots.System.index]
            rw [index, Nat.cast_one, log_one, zero_mul]
          have conditional : 1 - (rootLaw g σ N.size sp jp).prob A ≤ exp (-(K * H N)) :=
            guard odd rough degree seed.base hQ hr unit g (fun i => Fin.elim0 i) idx le_rfl jp
          have remove := NativeEmptyCrtGuard.removeCondition P S A
          change 1 - P.prob A ≤ (1 - P.prob S) + (1 - (rootLaw g σ N.size sp jp).prob A) at remove
          have mass : P.prob S = FifthOwnFieldCount.finiteMean σ N.size (n + 2) (fun _ => 1) := by
            dsimp only [P, S, g]
            rw [emptyEvent, PhysicalMarkedGuardMeasure.mass]
            simp only [OriginalSignedRootTape.finiteMass, Set.indicator_univ, FifthOwnFieldCount.finiteMean]
          have exhaust := FifthOwnFieldCount.exhaustionBound σ N.size (n + 2) large sp degree
          have sizeOne : (1 : ℝ) ≤ N.size := Nat.one_le_cast.mpr ((by decide : 1 ≤ 64).trans large)
          have sq : sqrt (N.size : ℝ) ≤ (N.size : ℝ) :=
            sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, le_self_pow₀ sizeOne (by decide : (2 : ℕ) ≠ 0)⟩
          have tail : exp (-((N.size : ℝ)^10)) ≤ exp (-(K * H N)) :=
            exp_le_exp.mpr (neg_le_neg (largeExponent.trans
              (sq.trans (le_self_pow₀ sizeOne (by decide : (10 : ℕ) ≠ 0)))))
          have small : 1 - P.prob S ≤ 2 * exp (-(K * H N)) := by
            rw [mass]
            exact exhaust.trans (mul_le_mul_of_nonneg_left tail (by norm_num))
          have bounded : P.mean (fun xs => f ((Q, r), xs)) ≤ P.prob (fun xs => ¬ A xs) := by
            unfold Law.prob
            apply P.mono
            intro xs _
            by_cases accepted : A xs
            · have got := accepted
              change PhysicalFieldSetup.run (N := N) Q r (seed.base.form Q r) xs =
                .row (MainParentChildIncidences.tapeForm Q r (seed.base.form Q r) xs) at got
              rw [form] at got
              have hasLeaf : ∃ leaf, SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs = .row leaf :=
                ⟨⟨Q, r, xs, MainParentChildIncidences.tapeForm Q r (baseForm N n Q r) xs⟩,
                  by simp [SharedRootDrawCm.result, finish, got]⟩
              have zero : f ((Q, r), xs) = 0 := by
                simp [f, PrivateVirtualUniform.indicator, hasLeaf]
              rw [zero, ite_eq_right (fun no : ¬ A xs => no accepted)]
            · rw [ite_eq_left accepted]
              dsimp only [f]
              by_cases hl : ∃ leaf, SharedRootDrawCm.result (N := N) (baseForm N n) Q r xs = .row leaf <;>
                simp [PrivateVirtualUniform.indicator, hl]
          have complement := AcceptedCountTransfer.complement P A
          change P.mean (fun xs => f ((Q, r), xs)) ≤ _
          apply bounded.trans
          linarith only [remove, small, conditional, complement]
        · simp only [unit, ite_false, Law.mean_const]
          positivity
      have ratMean := PhysicalUnmarkedLaw.rationalMean M env
        (fun Q r => (SharedRootDrawCm.coefficientLaw N n jp).mean
          (fun xs => if IsUnit (Q : ZMod N) then f ((Q, r), xs) else 0))
      have ratConst := PhysicalUnmarkedLaw.rationalMean M env
        (fun _ _ => 3 * exp (-(K * H N)))
      dsimp only [L]
      change ((PhysicalUnmarkedLaw.rational M env).mean fun t =>
        (SharedRootDrawCm.coefficientLaw N n jp).mean fun xs =>
          if IsUnit (t.1 : ZMod N) then f ((t.1, t.2), xs) else 0) ≤ _
      rw [ratMean]
      have sumLe : originalMean M (fun Q r => (SharedRootDrawCm.coefficientLaw N n jp).mean
          (fun xs => if IsUnit (Q : ZMod N) then f ((Q, r), xs) else 0)) ≤
          originalMean M (fun _ _ => 3 * exp (-(K * H N))) := by
        unfold originalMean
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun Q hQ => Finset.sum_le_sum fun r hr => innerBound Q r hQ hr)
          env.le
      apply sumLe.trans
      rw [← ratConst, Law.mean_const]
    exact (mul_le_mul_of_nonneg_left jointBound liveB.1).trans
      (mul_le_of_le_one_left (by positivity) liveB.2)
  linarith only [noneMass, coeffMiss]

/-! ## 5. Grouped pool miss -/

def groupedPoolAccepted (N n : ℕ) [NeZero N]
    (gs : List (Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients))) : Prop :=
  ∃ g ∈ gs, ∃ Q r xs w, g = some ((Q, r), xs) ∧ w ∈ xs ∧
    ∃ leaf, SharedRootDrawCm.result (N := N) (BitYSetup.Field.baseForm N n) Q r w = .row leaf

theorem grouped_pool_miss_le_one_slot {N M n count groups : ℕ} [NeZero N]
    (hcount : 1 ≤ count) (hgroups : 1 ≤ groups) :
    (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n count) groups).mean
      (fun gs => PrivateVirtualUniform.indicator (¬groupedPoolAccepted N n gs)) ≤
    (FreshAuxReachedLawCm.reader N M n).mean
      (fun out => PrivateVirtualUniform.indicator (¬slotAccepted N n out)) := by
  obtain ⟨groups', rfl⟩ : ∃ g', groups = g' + 1 := ⟨groups - 1, by omega⟩
  obtain ⟨count', rfl⟩ : ∃ c', count = c' + 1 := ⟨count - 1, by omega⟩
  let tailPool := FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.group N M n (count' + 1)) groups'
  -- Unfold the outer pool once.
  rw [FreshAuxPaidPoolCm.pool, Reader.mean_bind]
  -- Bound the tail groups pointwise for any first group outcome `g₀`.
  have firstGroupOnly : ∀ g₀ : Option (GroupedAuxFairCm.Address × List GroupedAuxFairCm.Coefficients),
      (tailPool.bind fun rest => .done (g₀ :: rest)).mean
        (fun gs => PrivateVirtualUniform.indicator (¬groupedPoolAccepted N n gs)) ≤
      PrivateVirtualUniform.indicator (¬groupedPoolAccepted N n [g₀]) := by
    intro g₀
    rw [Reader.mean_bind]
    by_cases hg₀ : groupedPoolAccepted N n [g₀]
    · have hcons : ∀ rest, groupedPoolAccepted N n (g₀ :: rest) := by
        intro rest
        obtain ⟨g, hmem, Q, r, xs, w, heq, hw, leaf, hres⟩ := hg₀
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact ⟨g, by simp, Q, r, xs, w, heq, hw, leaf, hres⟩
      have hzero : (fun rest => (Reader.done (g₀ :: rest)).mean
          (fun gs => PrivateVirtualUniform.indicator (¬groupedPoolAccepted N n gs))) =
          fun _ => (0 : ℝ) := by
        funext rest
        simp [Reader.mean, PrivateVirtualUniform.indicator, hcons rest]
      rw [hzero, Reader.mean_const]
      simp [PrivateVirtualUniform.indicator, hg₀]
    · have hle1 : ∀ rest, (Reader.done (g₀ :: rest)).mean
          (fun gs => PrivateVirtualUniform.indicator (¬groupedPoolAccepted N n gs)) ≤ (1 : ℝ) := by
        intro rest
        by_cases hc : groupedPoolAccepted N n (g₀ :: rest) <;>
          simp [Reader.mean, PrivateVirtualUniform.indicator, hc]
      have hm := PrintedDovetailRound.mean_mono tailPool (g := fun _ => (1 : ℝ)) hle1
      rw [Reader.mean_const] at hm
      simpa [PrivateVirtualUniform.indicator, hg₀] using hm
  apply (PrintedDovetailRound.mean_mono _ firstGroupOnly).trans
  -- Compare `[g₀]` with the single-slot reader's mean.
  have slotMean : (FreshAuxReachedLawCm.reader N M n).mean
      (fun out => PrivateVirtualUniform.indicator (¬slotAccepted N n out)) =
      (FreshAddressTapeCm.reader N M).mean (fun out =>
        match out with
        | .row a =>
          (GroupedAuxFairCm.words N n).mean (fun w =>
            PrivateVirtualUniform.indicator (¬slotAccepted N n (some (a, w))))
        | _ => PrivateVirtualUniform.indicator (¬slotAccepted N n none)) := by
    rw [FreshAuxReachedLawCm.reader, Reader.mean_bind]
    apply congrArg (FreshAddressTapeCm.reader N M).mean
    funext out
    cases out with
    | failed => rfl
    | factor d safe => rfl
    | row a =>
      rw [Reader.mean_bind]
      rfl
  rw [slotMean, GroupedAuxFairCm.group, Reader.mean_bind]
  -- Now compare pointwise on the address outcome.
  apply PrintedDovetailRound.mean_mono
  intro out
  cases out with
  | failed =>
    simp [Reader.mean, PrivateVirtualUniform.indicator, slotAccepted, groupedPoolAccepted]
  | factor d safe =>
    simp [Reader.mean, PrivateVirtualUniform.indicator, slotAccepted, groupedPoolAccepted]
  | row a =>
    rw [Reader.mean_bind, FreshAuxPaidPoolCm.pool, Reader.mean_bind]
    apply PrintedDovetailRound.mean_mono
    intro w₀
    rw [Reader.mean_bind]
    by_cases h : slotAccepted N n (some (a, w₀))
    · have acc : ∀ rest, groupedPoolAccepted N n [some (a, w₀ :: rest)] := by
        intro rest
        obtain ⟨leaf, Q, r, xs, heq, hres⟩ := h
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨ha_eq, rfl⟩ := heq
        subst ha_eq
        exact ⟨some ((Q, r), w₀ :: rest), by simp, Q, r, w₀ :: rest, w₀,
          rfl, by simp, leaf, hres⟩
      have zero : (fun rest => (Reader.done (w₀ :: rest)).mean (fun xs =>
          (Reader.done (some (a, xs))).mean (fun g₀ =>
            PrivateVirtualUniform.indicator (¬groupedPoolAccepted N n [g₀])))) =
          fun _ => (0 : ℝ) := by
        funext rest
        simp [Reader.mean, PrivateVirtualUniform.indicator, acc rest]
      rw [zero, Reader.mean_const]
      simp [PrivateVirtualUniform.indicator, h]
    · have le1 : ∀ rest, (Reader.done (w₀ :: rest)).mean (fun xs =>
          (Reader.done (some (a, xs))).mean (fun g₀ =>
            PrivateVirtualUniform.indicator (¬groupedPoolAccepted N n [g₀]))) ≤ (1 : ℝ) := by
        intro rest
        by_cases hg : groupedPoolAccepted N n [some (a, w₀ :: rest)] <;>
          simp [Reader.mean, PrivateVirtualUniform.indicator, hg]
      have hm := PrintedDovetailRound.mean_mono
        (FreshAuxPaidPoolCm.pool (GroupedAuxFairCm.words N n) count')
        (g := fun _ => (1 : ℝ)) le1
      rw [Reader.mean_const] at hm
      simpa [PrivateVirtualUniform.indicator, h] using hm

end Wave3GAuxOneSlotAndProbeCm

#print axioms Wave3GAuxOneSlotAndProbeCm.exactBits_depth
#print axioms Wave3GAuxOneSlotAndProbeCm.exactBits_read
#print axioms Wave3GAuxOneSlotAndProbeCm.exactBits_readEvent_mean
#print axioms Wave3GAuxOneSlotAndProbeCm.probe_after_exact_prefix
#print axioms Wave3GAuxOneSlotAndProbeCm.aux_one_slot_miss
#print axioms Wave3GAuxOneSlotAndProbeCm.grouped_pool_miss_le_one_slot
