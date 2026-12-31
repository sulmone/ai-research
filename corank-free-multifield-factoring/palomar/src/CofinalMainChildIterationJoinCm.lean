/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainChildDeletionMomentCm
public import MainMarkedReaderIterationCm
public import Batteries.Tactic.OpenPrivate
import all MainRetimedPlanRateCm

@[expose] public section

/-! The root child reader on a genuine key is the counted inner reader
from the reached Main iteration, at the same depth and slope. -/
noncomputable section
namespace CofinalMainChildIterationJoinCm

open Filter Finset Real FiniteExpectation IntegerInputScales
open BitTape.Private.Entry (Setting)
open Wave3GPrivateTenMainInputs (law fieldHeight)
open FifthIncoming (envSize)
open FifthIncomingPublic (marked)
open Wave3GMainRoute10 (route10)
open MainRoutedSchedule (levelBits)
open MainRetimedMarkedReserveCm (plan level)
open MainMarkedReaderStepCm (label label_sum readerBad total)
open MainMarkedLateTotalErasureCm (Key children)
open MainMarkedFloorReaderSeedCm (Matches)
open MainHybridFairReaderCm (child inner)
open CofinalMainChildDeletionMomentCm (childMiss sampleMiss SampleAgreement)
open private stock_geometry from MainRetimedPlanRateCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 9000000

theorem «matches» {N k n : ℕ} {f : ℕ→ℕ→FieldIncidences.Form (n+2)}
    {z : PhysicalRootedLaw.Tape} {a : Setting k N} (same : SampleAgreement a f z) :
    Matches f z a :=
  ⟨same.deg,same.address,same.offset,same.coefficients,same.form⟩

theorem inner_key (B : ℚ) :
    ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ} (a : Setting k N) (i : Fin 10)
      (q : Key B N (levelBits N (route10 i+1))) (s : ZMod q.val),
      child (plan N B) a false N.size.size (route10 i) q.val s =
        inner (plan N B) a N.size.size (route10 i) q.val s := by
  filter_upwards [stock_geometry] with N stock
  intro k a i q s
  obtain ⟨above,cap⟩ := mem_Ioc.mp (mem_filter.mp q.property).1
  have floor : 2^(plan N B).schedule.terminal < q.val := by
    rw [(plan N B).floor_eq]
    exact above
  have route : route10 i+1 ≤ 6 := by fin_cases i <;> decide
  have upper := (stock.2.2 (route10 i+1) route).2 (Nat.zero_lt_succ (route10 i))
  have maxLabel : q.val ≤ 2^(plan N B).schedule.maxLabel :=
    cap.trans (Nat.pow_le_pow_right (by decide) upper)
  rw [child,ite_eq_right (not_le_of_gt floor),ite_eq_left maxLabel]

theorem bounded (B : ℚ) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : Fin 10) (n k : ℕ),
      let j := route10 i
      let e' := levelBits N (j+1)
      ∀ (large : 64 ≤ N.size) (env : 0 < envSize (fieldHeight N))
        (f : ℕ→ℕ→FieldIncidences.Form (n+2))
        (a : PhysicalRootedLaw.Tape→Setting k N)
        (recover : ℕ→ℕ→List (Option ℤ)→Option (Setting k N)),
      let L := law N B large env
      (∀ z∈L.support,∀ reached, recover z.1.1 z.1.2 z.2=some reached → reached=a z) →
      total B L f a N.size.size j ≤ (D N)^(-(5/2:ℝ)*IntegerInputScales.B N) →
      (∑ q : Key B N e',PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
        (fun z=>if sampleMiss B i recover q.val z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val) ≤
        (D N)^(-(5/2:ℝ)*IntegerInputScales.B N) := by
  filter_upwards [inner_key B] with N native
  intro i n k j e' large env f a recover L same debit
  have stage : level N B (j+1)=e' := by
    have route : j+1 ≤ 6 := by fin_cases i <;> decide
    rw [level,ite_eq_left route]
  let S := children B N e'
  let T := Key B N e'
  have per (q : T) : label L f (sampleMiss B i recover q.val) ≤
      label L f (readerBad B a N.size.size j q.val) := by
    have prime := (mem_filter.mp q.property).2
    rw [label_sum L f _ prime,label_sum L f _ prime]
    apply L.mono
    intro z support
    apply sum_le_sum
    intro t _
    let s : ZMod q.val := t
    by_cases bad : marked z.1.1 z.1.2 (f z.1.1 z.1.2) s z.2 ∧
        sampleMiss B i recover q.val z.1.1 z.1.2 s z.2
    · have actual : readerBad B a N.size.size j q.val z.1.1 z.1.2 s z.2 := by
        cases h : recover z.1.1 z.1.2 z.2 with
        | none => simp [sampleMiss,h] at bad
        | some selected =>
          have fail : childMiss B i selected q.val s := by simpa only [sampleMiss,h] using bad.2
          rw [same z support selected h] at fail
          unfold childMiss at fail
          rw [native (a z) i q s] at fail
          exact fail
      rw [ite_eq_left bad,ite_eq_left ⟨bad.1,actual⟩]
    · rw [ite_eq_right bad]
      split <;> positivity
  have left :
      (∑ q : T,PhysicalRootedLaw.count L (PhysicalRootedLaw.mark f)
        (fun z=>if sampleMiss B i recover q.val z.1.1.1 z.1.1.2 z.2 z.1.2 then (1:ℝ) else 0)/q.val) =
      ∑ q : T,label L f (sampleMiss B i recover q.val) := by
    apply sum_congr rfl
    intro q _
    unfold label
    rw [dite_eq_left ((mem_filter.mp q.property).2)]
  rw [left]
  refine (sum_le_sum (fun q _=>per q)).trans ?_
  rw [show (univ : Finset T)=S.attach from univ_eq_attach S,
    sum_attach S (fun q=>label L f (readerBad B a N.size.size j q))]
  unfold total at debit
  rw [stage] at debit
  exact debit

end CofinalMainChildIterationJoinCm

#print axioms CofinalMainChildIterationJoinCm.inner_key
#print axioms CofinalMainChildIterationJoinCm.bounded
