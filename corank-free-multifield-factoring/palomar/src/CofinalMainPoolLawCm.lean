/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalRetimedFieldLawCm
public import RetimedMainNoisePoolCm
public import AcceptedFieldArchiveCm
public import CofinalLastAcceptedFieldLawCm
public import PhysicalAcceptedMoments
import all PhysicalAcceptedMoments
import all CofinalRetimedFieldLawCm
import all FreshAuxReachedLawCm

public section

/-! Bound the loss on the selected resident by the sum of losses over
the actual same-address coefficient slots. -/
noncomputable section
namespace CofinalMainPoolLawCm

open FairStoppedSuffix FairStoppedSuffix.Reader
open FiniteExpectation
open FifthIncoming (envSize)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open CofinalRetimedFieldLawCm (Raw)
open BitYSetup.Field (baseForm)
open FreshAuxPaidPoolCm (pool)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 8200000

theorem pool_eq (N n Q r σ slots : ℕ) [NeZero N] (bits : List Bool) :
    (pool (RetimedMainNoiseSlotCm.reader σ N n Q r) slots).read bits =
      RetimedMainNoisePoolCm.poolRun σ (baseForm N n) Q r slots bits := by
  induction slots generalizing bits with
  | zero => rfl
  | succ slots ih =>
    simp only [pool,RetimedMainNoisePoolCm.poolRun,Reader.execute_bind,RetimedMainNoiseSlotCm.reader_read]
    cases next : RetimedMainNoiseSlotCm.slotRun (N:=N) σ (baseForm N n) Q r bits with
    | none => rfl
    | some first =>
      obtain ⟨current,tail⟩ := first
      simp only [Option.bind_some,ih]
      cases RetimedMainNoisePoolCm.poolRun (N:=N) σ (baseForm N n) Q r slots tail with
      | none => rfl
      | some rest => cases rest; rfl

@[expose] def raw {n : ℕ} (a : Accepted n) : Raw := ((a.Q,a.r),a.coefficients)

@[expose] def selected {N n : ℕ} (rows : List (Outcome N (Accepted n))) : Option Raw :=
  ((AcceptedFieldArchiveCm.accepted rows.reverse).head?).map raw

@[expose] def selectReader (N n σ fields : ℕ) [NeZero N] : Reader (Option Raw) :=
  (FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)).bind (fun out=>
    match out with
    | .row (Q,r) => (pool (RetimedMainNoiseSlotCm.reader σ N n Q r) fields).bind
      (fun rows=>.done (selected rows))
    | _ => .done none)

theorem reads_head {N n σ fields Q r : ℕ} [NeZero N]
    {bits rest tail : List Bool} {rows : List (Outcome N (Accepted n))}
    {a : Accepted n} {later : List (Accepted n)}
    (address : (FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)).read bits=
      some (.row (Q,r),rest))
    (pool : RetimedMainNoisePoolCm.poolRun σ (baseForm N n) Q r fields rest=some (rows,tail))
    (head : AcceptedFieldArchiveCm.accepted rows.reverse=a::later) :
    (selectReader N n σ fields).read bits=some (some (raw a),tail) := by
  simp only [selectReader,Reader.execute_bind,address,pool_eq,pool,selected,head]
  rfl

private def keep {N n : ℕ} : Outcome N (Accepted n)→Option Raw
  | .row row=>some (raw row)
  | _=>none

private theorem selected_eq {N n : ℕ} (rows : List (Outcome N (Accepted n))) :
    selected rows=CofinalLastAcceptedFieldLawCm.last keep rows := by
  have accept_map (xs : List (Outcome N (Accepted n))) :
      (AcceptedFieldArchiveCm.accepted xs).map raw=xs.filterMap keep := by
    induction xs with
    | nil => rfl
    | cons first rest ih =>
      cases first with
      | failed => exact ih
      | factor _ _ => exact ih
      | row record => exact congrArg (List.cons (raw record)) ih
  rw [CofinalLastAcceptedFieldLawCm.reverse_head,←accept_map]
  unfold selected
  cases AcceptedFieldArchiveCm.accepted rows.reverse <;> rfl

def accepts (N n σ Q r : ℕ) [NeZero N] : ℝ :=
  (RetimedMainNoiseSlotCm.reader σ N n Q r).mean (fun x=>if keep x≠none then 1 else 0)

theorem accepts_eq (N n σ Q r : ℕ) [NeZero N] (sp : 0<σ) (jp : 0<N.size) :
    accepts N n σ Q r=(OriginalFiniteCoefficientLaw.vectors σ N.size sp jp (n+2)).prob
      (PhysicalAcceptedMoments.accept (N:=N) Q r (baseForm N n Q r)) := by
  rw [accepts,RetimedMainNoiseSlotCm.reader_mean σ N n Q r sp jp,Law.prob]
  apply Law.congr
  intro xs _
  unfold PhysicalAcceptedMoments.accept SharedRootDrawCm.result RoughInitializedSetupPacket.finish
  cases h : PhysicalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs with
  | failed => simp [keep,h]
  | factor _ _ => simp [keep,h]
  | row f =>
    have valid := PhysicalFieldSetup.returned (N:=N) Q r (baseForm N n Q r) xs f h
    simp [keep,h,valid.coefficients]

private theorem single {N n σ Q r : ℕ} [NeZero N]
    (pay : Raw→ℝ) (nonnegative : ∀ a,0≤pay a) :
    (RetimedMainNoiseSlotCm.reader σ N n Q r).mean (fun out=>(keep out).elim 0 pay)≤
      (RoughDyadicCoefficientCursor.vectorReader σ N.size (n+2)).mean
        (fun xs=>pay ((Q,r),xs)) := by
  rw [RetimedMainNoiseSlotCm.reader,Reader.mean_bind]
  apply RoughFieldProbeComposition.mean_mono_reached
  intro xs _
  unfold SharedRootDrawCm.result RoughInitializedSetupPacket.finish
  cases h : PhysicalFieldSetup.run (N:=N) Q r (baseForm N n Q r) xs with
  | failed => simpa [Reader.mean,h,keep] using nonnegative ((Q,r),xs)
  | factor _ _ => simpa [Reader.mean,h,keep] using nonnegative ((Q,r),xs)
  | row form => simp [Reader.mean,h,keep,raw]

private theorem atAddress {N n σ Q r fields : ℕ} [NeZero N]
    (pay : Raw→ℝ) (nonnegative : ∀ a,0≤pay a) (availability : (1/2:ℝ)≤accepts N n σ Q r) :
    (pool (RetimedMainNoiseSlotCm.reader σ N n Q r) fields).mean (fun rows=>(selected rows).elim 0 pay)≤
      2*(RoughDyadicCoefficientCursor.vectorReader σ N.size (n+2)).mean (fun xs=>pay ((Q,r),xs)) := by
  let slot := RetimedMainNoiseSlotCm.reader σ N n Q r
  let C := 2*(RoughDyadicCoefficientCursor.vectorReader σ N.size (n+2)).mean (fun xs=>pay ((Q,r),xs))
  have c0 : 0≤C := by
    unfold C
    apply mul_nonneg (by norm_num)
    rw [←Reader.mean_const _ 0]
    exact RoughFieldProbeComposition.mean_mono_reached _ _ _ (fun xs _=>nonnegative ((Q,r),xs))
  have debit := single (N:=N) (n:=n) (σ:=σ) (Q:=Q) (r:=r) pay nonnegative
  have limit : slot.mean (fun out=>(keep out).elim 0 pay)≤C*accepts N n σ Q r := by
    refine debit.trans ?_
    have paid := mul_le_mul_of_nonneg_left availability c0
    exact (show _=C*(1/2:ℝ) by unfold C; ring).le.trans paid
  let q := slot.mean (fun x=>if keep x=none then (1:ℝ) else 0)
  have q0 : 0≤q := by
    change 0 ≤ slot.mean (fun x=>if keep x=none then (1:ℝ) else 0)
    calc
      0 = slot.mean (fun _ => (0:ℝ)) := (Reader.mean_const slot 0).symm
      _ ≤ _ := RoughFieldProbeComposition.mean_mono_reached _ _ _ (fun x _=>by split <;> norm_num)
  simp only [selected_eq]
  exact (CofinalLastAcceptedFieldLawCm.price slot keep pay C limit fields).trans
    ((mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg q0 fields)) c0).trans_eq (mul_one C))

theorem priced {N n fields : ℕ} [NeZero N] (B : ℚ) (large : 64≤N.size)
    (degree : n+2=Wave3GPrivateTenMainInputs.degree N)
    (prime : ∀ p,NativeLiteralPrimeTest.test p=true ↔ p.Prime)
    (env : 0<envSize (Wave3GPrivateTenMainInputs.fieldHeight N))
    (pay : Raw→ℝ) (nonnegative : ∀ a,0≤pay a)
    (availability : ∀ Q r,RoughFieldProbeComposition.Reached
      (FreshAddressTapeCm.reader N (Wave3GPrivateTenMainInputs.fieldHeight N)) (.row (Q,r)) →
      (1/2:ℝ)≤accepts N n (RetimedMainExactSetupCm.sigma N B) Q r) :
    (selectReader N n (RetimedMainExactSetupCm.sigma N B) fields).mean (fun out=>out.elim 0 pay)≤
      2*(Wave3GPrivateTenMainInputs.law N B large env).mean (fun z=>pay (CofinalRetimedFieldLawCm.rawOf z)) := by
  have singleField := CofinalRetimedFieldLawCm.main_debit B large degree prime env pay nonnegative
  refine LE.le.trans ?_ (mul_le_mul_of_nonneg_left singleField (by norm_num))
  rw [selectReader,CofinalRetimedFieldLawCm.reader,Reader.mean_bind,Reader.mean_bind]
  rw [mul_comm (2:ℝ),←Reader.mean_mul]
  apply RoughFieldProbeComposition.mean_mono_reached
  intro address found
  cases address with
  | failed => simp only [Reader.mean,Option.elim_none,zero_mul,le_refl]
  | factor _ _ => simp only [Reader.mean,Option.elim_none,zero_mul,le_refl]
  | row address =>
    obtain ⟨Q,r⟩ := address
    rw [Reader.mean_bind,Reader.mean_bind]
    simp only [Reader.mean,Option.elim_some]
    rw [mul_comm _ (2:ℝ)]
    exact atAddress pay nonnegative (availability Q r found)

end CofinalMainPoolLawCm

#print axioms CofinalMainPoolLawCm.pool_eq
#print axioms CofinalMainPoolLawCm.reads_head
#print axioms CofinalMainPoolLawCm.priced
