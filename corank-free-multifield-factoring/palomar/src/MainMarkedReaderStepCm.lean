/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedLateStepCm
public import MainMarkedStepPriceCm
public import MainHybridFairReaderCm
public import MainHybridFrameDebitCm
public import MainPrintedCapPartition
public import Batteries.Tactic.OpenPrivate
import all MainPrintedCapPartition
import all MainRetimedCutRecurrenceCm
import all MainHybridLevelGapCm
import all MainMarkedErasureExchangeCm

@[expose] public section

/-! Carry the real Main reader's smaller marked labels across the
computed cutoff and charge the active parent band against the same
resident child readers. -/
noncomputable section
namespace MainMarkedReaderStepCm

open Filter Finset Real IntegerInputScales OriginalFieldLaw FiniteExpectation
open FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation (rationalCutoff)
open Wave3GPrivateTenMainInputs (law degree fieldHeight)
open MainRetimedMarkedReserveCm (level plan step)
open MainRetimedCutRecurrenceCm (base stop floor_eq)
open private floor_lt_stop from MainRetimedCutRecurrenceCm
open private time_large from MainHybridLevelGapCm
open MainMarkedLateTotalErasureCm (children Key)
open MainMarkedErasureExchangeCm (badNat)
open MainMarkedLateStepCm (own center)
open MainMarkedFibreParentMeanCm (constant)
open MainMarkedLateParentPaymentCm (loss)
open MainInternalDepthFirst (budgetScale)
open MainHybridFrameDebitCm (failed)
open BitTape.Private.Entry (Setting)
open private residueSum from MainMarkedErasureExchangeCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 11600000

def readerBad {N k : ℕ} (B : ℚ) (a : PhysicalRootedLaw.Tape→Setting k N)
    (h j p : ℕ) (Q r : ℕ) (s : ZMod p) (xs : List (Option ℤ)) : Prop :=
  1/(budgetScale N:ℝ) < (MainHybridFairReaderCm.inner (plan N B) (a ⟨(Q,r),xs⟩) h j p s).mean failed

def label {n p : ℕ} (P : Law PhysicalRootedLaw.Tape) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : ℕ→ℕ→ZMod p→List (Option ℤ)→Prop) : ℝ :=
  if hp : p.Prime then
    let _ : NeZero p := ⟨hp.ne_zero⟩
    PhysicalRootedLaw.count P (PhysicalRootedLaw.mark f)
      (fun z=>if bad z.1.1.1 z.1.1.2 z.2 z.1.2 then 1 else 0)/p
  else 0

theorem label_sum {n p : ℕ} (P : Law PhysicalRootedLaw.Tape) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (bad : ℕ→ℕ→ZMod p→List (Option ℤ)→Prop) (prime : p.Prime) :
    label P f bad =
      P.mean (fun z=>∑ t∈range p,if marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 ∧
        bad z.1.1 z.1.2 (t:ZMod p) z.2 then 1/(p:ℝ) else 0) := by
  let _ : NeZero p := ⟨prime.ne_zero⟩
  unfold label PhysicalRootedLaw.count
  rw [dite_eq_left prime,div_eq_mul_inv,mul_comm,←P.mean_scale]
  apply P.congr
  intro z _
  rw [mul_sum,←residueSum p]
  apply sum_congr rfl
  intro t _
  unfold PhysicalRootedLaw.mark
  by_cases mark : marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 <;>
    by_cases fail : bad z.1.1 z.1.2 (t:ZMod p) z.2 <;> simp [mark,fail]

def total {N n k : ℕ} (B : ℚ) (P : Law PhysicalRootedLaw.Tape)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : PhysicalRootedLaw.Tape→Setting k N)
    (h j : ℕ) : ℝ :=
  ∑p∈children B N (level N B (j+1)),label P f (readerBad B a h j p)

theorem total_nonneg {N n k : ℕ} (B : ℚ) (P : Law PhysicalRootedLaw.Tape)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (a : PhysicalRootedLaw.Tape→Setting k N) (h j : ℕ) :
    0 ≤ total B P f a h j := by
  unfold total
  apply sum_nonneg
  intro p _
  unfold label
  split
  · apply div_nonneg _ (Nat.cast_nonneg _)
    unfold PhysicalRootedLaw.count
    apply P.mean_nonneg
    intro z _
    apply sum_nonneg
    intro s _
    split
    · change 0 ≤ if readerBad B a h j p z.1.1 z.1.2 s z.2 then (1:ℝ) else 0
      split <;> norm_num
    · exact le_rfl
  · exact le_rfl

theorem late (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n k : ℕ} (h j : ℕ),
      let e := level N B (j+1)
      let e' := level N B (j+2)
      let M := fieldHeight N
      n+2=degree N → 6 ≤ j+1 → e'≠base N B →
      (∀ q : Key B N e',4 ≤ q.val ∧ ¬q.val∣N) →
      (∀ l∈Ico e' e,∀ p∈CompleteBandMoment.band (2^l),2 < p ∧ LatePrivateCutoffs.units B N < p) →
      (∀ p : ℕ,p.Prime → p ≤ rationalCutoff N → ¬p∣N) →
      ∀ {b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀ (family : BaseFamily N n M b) (big : 64 ≤ N.size) (env : 0<envSize M)
        (a : PhysicalRootedLaw.Tape→Setting k N),
      let P := law N B big env
      let f := fun Q r=>family.form Q r
      let kids := fun q : Key B N e'=>readerBad B a h (j+1) q.val
      (∀ z∈P.support,∀ p : ℕ,∀ s : ZMod p,p.Prime → 2^e' < p → p ≤ 2^e →
        marked z.1.1 z.1.2 (f z.1.1 z.1.2) s z.2 →
        readerBad B a (h+1) j p z.1.1 z.1.2 s z.2 →
        own (N:=N) B e e' z.1.1 z.1.2 (f z.1.1 z.1.2) s z.2 ∨
        center (N:=N) B e e' z.1.1 z.1.2 (f z.1.1 z.1.2) s/4 <
          loss B N e e' z.1.1 z.1.2 (f z.1.1 z.1.2) s z.2 (badNat kids z.1.1 z.1.2 z.2)) →
      total B P f a (h+1) j ≤ (D N)^(-(11/4:ℝ)*IntegerInputScales.B N)+(D N)^(18137:ℝ)*total B P f a h (j+1) := by
  have bl : (9508/10000:ℚ) ≤ B :=
    (Rat.cast_le (K:=ℝ)).mp (by simpa only [Rat.cast_div,Rat.cast_ofNat] using lo)
  filter_upwards [MainMarkedLateStepCm.step_paid rh grh lo hi,MainMarkedStepPriceCm.price,
    MainMarkedOctaveLevelCm.geometry bl hi,time_large] with N paid price levels time
  intro n k h j e e' M deg j6 regular admissibleParents parentCaps rough b irr mon bd family big env a P f kids good
  let g := fun p=>label P f (readerBad B a (h+1) j p)
  let S := children B N e'
  let J := Ico e' e
  let U := total B P f a h (j+1)
  have geo := levels (j+1) j6 regular
  have down : e' ≤ e := geo.2.2.2.2.2.1
  have top : e ≤ FifthWindowCase.topBits N := geo.2.2.2.1
  have carried (p : ℕ) (hp : p∈S) : g p=label P f (readerBad B a h (j+1) p) := by
    have fit := (mem_Ioc.mp (mem_filter.mp hp).1).2
    have first := fit.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) down)
    have eq : readerBad B a (h+1) j p=readerBad B a h (j+1) p := by
      funext Q r s xs
      unfold readerBad
      change p ≤ 2^((plan N B).level (j+1)).bits at first
      change p ≤ 2^((plan N B).level (j+1)).frame.cut at fit
      rw [MainHybridFairReaderCm.inner,ite_eq_left first,ite_eq_left fit]
    exact congrArg (label P f) eq
  have carry : (∑p∈S,g p)=U := sum_congr rfl carried
  have partition : (∑p∈children B N e,g p)=(∑p∈S,g p)+∑l∈J,∑p∈CompleteBandMoment.band (2^l),g p := by
    have split := MainPrintedCapPartition.octaves down g
    rw [show (∑l∈J,∑p∈CompleteBandMoment.band (2^l),g p)=MainPrintedCapPartition.bandMass e' e g from split]
    simp only [children,MainPrintedCapPartition.bandMass,PrimeCharacteristic.primes,S]
    rw [sum_filter,sum_filter,sum_filter]
    have ord : 2^e' ≤ (2^e:ℕ) := Nat.pow_le_pow_right (by decide) down
    have next : e'=step N B e (BitPrivateNumberSchedule.high N e) := geo.1
    have eStop : stop N ≤ e' := by
      rw [next,step,ite_eq_right (not_le_of_gt geo.2.2.1)]
      exact le_max_left _ _
    have baseLo : base N B ≤ e' :=
      (floor_lt_stop ((by norm_num : (0:ℚ) ≤ 9508/10000).trans bl) hi ((by decide : 100 ≤ 10000).trans time)).le.trans eStop
    have cap : LatePrivateCutoffs.units B N ≤ (2^e':ℕ) := by
      rw [←Wave3GMainRetimedStop.cutoff,←floor_eq]
      exact Nat.pow_le_pow_right (by decide) baseLo
    exact (sum_Ioc_consecutive (fun p=>if p.Prime then g p else 0) cap ord).symm
  have equality : (∑q : Key B N e',PhysicalRootedLaw.count P (PhysicalRootedLaw.mark f)
      (fun z=>if kids q z.1.1.1 z.1.1.2 z.2 z.1.2 then 1 else 0)/q.val)=U := by
    change (∑q : Key B N e',_)=(∑p∈S,label P f (readerBad B a h (j+1) p))
    rw [show (univ : Finset (Key B N e'))=S.attach from univ_eq_attach S,
      ←sum_attach S (fun p=>label P f (readerBad B a h (j+1) p))]
    apply sum_congr rfl
    intro q _
    unfold label
    rw [dite_eq_left ((mem_filter.mp q.property).2)]
  have expand : (∑l∈J,∑p∈CompleteBandMoment.band (2^l),g p)=
      P.mean (fun z=>∑l∈J,∑p∈CompleteBandMoment.band (2^l),∑t∈range p,
        if marked z.1.1 z.1.2 (f z.1.1 z.1.2) (t:ZMod p) z.2 ∧
          readerBad B a (h+1) j p z.1.1 z.1.2 (t:ZMod p) z.2 then 1/(p:ℝ) else 0) := by
    rw [P.mean_sum]
    apply sum_congr rfl
    intro l _
    rw [P.mean_sum]
    exact sum_congr rfl (fun p hp=>label_sum P f _ (mem_filter.mp hp).2)
  have tail := paid (j+1) deg j6 regular admissibleParents parentCaps rough irr mon bd family big env kids
  dsimp only at tail
  rw [equality] at tail
  have parent : (∑l∈J,∑p∈CompleteBandMoment.band (2^l),g p) ≤
      54*(J.card:ℝ)*(D N)^(-6*IntegerInputScales.B N+3)+
        (4/constant)*((D N)^(18135:ℝ)*U+(D N)^(-3*IntegerInputScales.B N+3)) := by
    rw [expand]
    refine le_trans (P.mono ?_) tail
    intro z hz
    apply sum_le_sum
    intro l hl
    apply sum_le_sum
    intro p hp
    apply sum_le_sum
    intro t _
    have r := mem_Ioc.mp (mem_filter.mp hp).1
    have lRange := mem_Ico.mp hl
    have pHi : p ≤ 2^e := by
      have high : 2*2^l ≤ 2^e := by rw [mul_comm (2:ℕ),←pow_succ]; exact Nat.pow_le_pow_right (by decide) lRange.2
      exact r.2.trans high
    have pLo : 2^e'<p := (Nat.pow_le_pow_right (by decide) lRange.1).trans_lt r.1
    split
    · rename_i fail
      exact (ite_eq_left ⟨fail.1,good z hz p _ (mem_filter.mp hp).2 pLo pHi fail.1 fail.2⟩).symm.le
    · split <;> positivity
  have count : J.card ≤ N.size := by
    rw [show J=Ico e' e from rfl,Nat.card_Ico]
    refine (Nat.sub_le _ _).trans (top.trans ?_)
    unfold FifthWindowCase.topBits
    exact (Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have U0 : 0 ≤ U := total_nonneg B P f a h (j+1)
  change (∑p∈children B N e,g p) ≤ _
  rw [partition,carry]
  exact (add_le_add_right parent U).trans (by simpa only [add_assoc] using price J.card count U U0)

end MainMarkedReaderStepCm

#print axioms MainMarkedReaderStepCm.late
