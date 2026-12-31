module

public import WideReachedTrialLawCm
public import LateAuxiliaryExecutedFrame
import all LateAuxiliaryExecutedFrame

public section

/-! A marked internal slope supplies the coprimality used to pay the
retimed rational report. The rational cutoff can exceed its entered
algebraic prime. -/
noncomputable section
namespace WideReachedGateCm

open Finset FifthIncoming FifthOwnRationalPopulation
open FifthChildRationalPopulation (rawBox)
open FifthPrintedGateWiring (accepts acceptsSmooth rawChecks misses)
open AuxiliaryExecutedArguments (height rational algebraic acceptedRational)
open AuxiliaryExecutedFrame (Mode dispatchChild)
open AuxiliaryTaggedPopulation (keptDen)
open AuxiliaryExecutedGatePrice (orderedSmall childLoop32)
open AuxiliaryExecutedFrameGate (Numeric)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open FieldIncidences (Point)
open RelaxedDispatchCm (Mount)
open BitAuxiliaryNumberSchedule (Frame)
open WideReachedTrialLawCm (code domain)
open RoutedSourceTransaction (GateBounds)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4500000

private theorem internal {q y M V Q r : ℕ} {v : Point} {s : ZMod q}
    (prime : q.Prime) (ad : admissible q Q r s) (rp : 0 < r)
    (hv : v ∈ rawBox q M V Q r s) (raw : rawChecks v) {fs : SmallPart.Factors}
    (checked : accepts y (rational 1 Q r v) fs) :
    v ∈ AuxiliaryTaggedPoints.points q 1 y M V Q r s := by
  let rooted : Fact q.Prime := ⟨prime⟩
  obtain ⟨box,lt,lo,hi,phase,nq⟩ := mem_filter.mp hv
  obtain ⟨av,bv⟩ := mem_product.mp box
  have bQ : v.2 ≠ q := fun h => nq (h ▸ dvd_rfl)
  have unit : (height Q r v).Coprime q := by
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro dv
    have z : (height Q r v : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    have c : (height Q r v : ZMod q) = ((r : ZMod q) - (Q : ZMod q)*s)*(v.2 : ZMod q) := by
      unfold height
      rw [Nat.cast_sub lt.le,Nat.cast_mul,Nat.cast_mul,phase]
      ring
    rw [c] at z
    exact (mul_ne_zero (sub_ne_zero.mpr ad) (fun e => nq ((ZMod.natCast_eq_zero_iff _ _).mp e))) z
  have rat : accepts y (height Q r v) fs := by simpa [rational] using checked
  have num : height Q r v ∈ tagNumerators q y M V 1 := by
    unfold tagNumerators SmoothDenominatorMarginal.numerators
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,acceptsSmooth rat,unit⟩
    · apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      change M*V ≤ 16*height Q r v at lo
      omega
    · apply (Nat.le_div_iff_mul_le (by decide)).mpr
      simpa [height,Nat.mul_comm] using hi
  have aa : v.1 < r*V+1 := by
    have b := Nat.le_mul_of_pos_left V rp
    exact ((mem_range.mp av).trans_le b).trans (Nat.lt_succ_self _)
  have bb : v.2 ∈ keptDen V q 1 :=
    mem_erase.mpr ⟨raw.1.ne_one,mem_erase.mpr ⟨bQ,mem_filter.mpr ⟨bv,raw.1⟩⟩⟩
  have sum : Q*v.1+1*height Q r v=r*v.2 := by unfold height; rw [one_mul,Nat.add_sub_of_le lt.le]
  unfold AuxiliaryTaggedPoints.points RationalPointInverse.raw
  have numerator : PhysicalRationalHistogram.numerator Q r 1 v = height Q r v := by
    simp [PhysicalRationalHistogram.numerator,height]
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr aa,bb⟩,numerator ▸ num,numerator ▸ sum,phase⟩

variable {N : ℕ} {C : Type}

def admissibleMode (Q r : ℕ) : Mode → Prop
  | .source _ => True
  | .internal q s => admissible q Q r s

@[expose] def rationalPoints (c : Mount N) (R : Frame) (m : Mode) :=
  m.rationalSet c.rational c.field.S.height R.width c.field.Q c.field.r

@[expose] def ordinaryPoints (c : Mount N) (R : Frame) (m : Mode) :=
  m.ordinarySet c.field.F R.child c.rational c.field.S.height R.width c.field.Q c.field.r

theorem gates (c : Mount N) (R : Frame) (m : Mode) [Fintype C] (book : ∀ q : ℕ, ZMod q → C → Outcome N Word)
    {K : Finset Point} (pos : 0 < N) (base : 8 ≤ c.field.S.base)
    (prime : m.prime.Prime) (ad : admissibleMode c.field.Q c.field.r m)
    (hq : c.field.Q ∈ fieldPrimes c.field.S.height) (hr : c.field.r ∈ offsets c.field.S.height)
    (ratPay : Numeric N c.rational) (algPay : Numeric N R.child)
    (rSub : K ⊆ rationalPoints c R m) (aSub : K ⊆ ordinaryPoints c R m)
    (cap : ∀ v ∈ K, rational m.tag c.field.Q c.field.r v ≤ N^3 ∧ algebraic m.parent c.field.F v ≤ N^3)
    (next : ∀ v ∈ K, ∀ fs, accepts R.child (algebraic m.parent c.field.F v) fs →
      ∀ q ∈ ordered c.field.S.base c.field.bad fs,
        MainInternalDepthFirst.budgetScale N * ((univ : Finset C).filter
          (fun t => (book q (FifthSourceIncidence.pointSlope q v) t).failedFlag = true)).card ≤ Fintype.card C) :
    GateBounds (code c R m book) (rationalPoints c R m) (ordinaryPoints c R m) K := by
  have rp := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
  have supportR : ∀ v ∈ domain c R m, rawChecks v → ∀ fs,
      accepts c.rational (rational m.tag c.field.Q c.field.r v) fs → v ∈ rationalPoints c R m := by
    cases m with
    | source p => exact fun v hv raw _ paid => AuxiliaryExecutedArguments.sourceRational prime rp hv raw paid
    | internal q s => exact fun v hv raw _ paid => internal prime ad rp hv raw paid
  have supportA : ∀ v ∈ rationalPoints c R m, ∀ fs,
      accepts R.child (algebraic m.parent c.field.F v) fs → v ∈ ordinaryPoints c R m := by
    cases m with
    | source p => exact fun v hv _ paid => AuxiliaryExecutedArguments.sourceAlgebraic hv paid
    | internal q s =>
      let rooted : Fact q.Prime := ⟨prime⟩
      exact fun v hv _ paid => AuxiliaryExecutedArguments.internalAlgebraic hv paid
  have clean (v : Point) (hv : v ∈ K) : rawChecks v := by
    have fromCarrier := rSub hv
    have raw {q p : ℕ} (s : ZMod q) (pp : 0 < p)
        (h : v ∈ AuxiliaryTaggedPoints.points q p c.rational c.field.S.height R.width c.field.Q c.field.r s) :
        rawChecks v := by
      obtain ⟨d,_,_,_,_,cop,_⟩ := mem_filter.mp (AuxiliaryTaggedPoints.physical s pp hq hr h)
      exact ⟨(FifthIncoming.denominatorData (mem_product.mp d).2).1,cop⟩
    cases m with
    | source p => exact raw 0 prime.pos fromCarrier
    | internal q s => exact raw s (by decide) fromCarrier
  refine ⟨supportR,supportA,clean,?_,?_,?_⟩
  · intro h v hv
    have sm := AuxiliaryExecutedFrame.rationalSmooth m (rSub hv)
    exact (Nat.mul_le_mul_right _ (by decide : 16≤32)).trans
      (ratPay _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (cap v hv).1 sm)
  · intro h v g hv _ _
    have sm := AuxiliaryExecutedFrame.algebraicSmooth m c.field.F (aSub hv)
    exact (Nat.mul_le_mul_right _ (by decide : 16≤32)).trans
      (algPay _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)) (cap v hv).2 sm)
  · intro h v g z hv accepted
    let fs := ((code c R m book).algebraic h v g z).factors
    let qs := ordered c.field.S.base c.field.bad fs
    have len : qs.length ≤ N.size+1 := orderedSmall base accepted (cap v hv).2
    have each (q : ℕ) (hq : q ∈ qs) (u : Unit) :
        MainInternalDepthFirst.budgetScale N * ((univ : Finset C).filter
          (fun bits => (dispatchChild book v u q bits).2.failedFlag=true)).card ≤ Fintype.card C :=
      next v hv fs accepted q hq
    exact (Nat.mul_le_mul_right _ (by decide : 16≤32)).trans (childLoop32 (dispatchChild book v) qs len pos each)

end WideReachedGateCm

#print axioms WideReachedGateCm.gates
