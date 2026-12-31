module

public import MainResidentFloorWorkCm
public import RetimedMainFloorSharpRateCm
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The exact Main floor on the live recursive controller retains the
literal B−1e−5 retry rate, including physical classifier work. -/
noncomputable section
namespace MainResidentFloorHybridRateCm

open Filter BitTape
open BitYBackend (Rate Cost)
open BitTape.Private.Entry (Setting)
open RetimedMainCallbackCm (Plan)
open MainSettledSettingCm (accessor)
open RetimedMainFloorOrdinaryCm (floorContext request quota rawFare reportFare)
open MainResidentFloorWorkCm (fare fixed localFare)
open RetimedMainFloorSharpRateCm (units_rate)
open RetimedMainFloorRateCm (Rate0 rational_rate algebraic_rate)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

structure Job (N : ℕ) where
  k : ℕ
  q : ℕ
  plan : Plan N
  field : Setting k N
  slope : ZMod q
  budget : ℕ
  level : ℕ

variable {X : ℕ → Type} {jobs : ∀ N, X N → Job N}

private theorem spread {f : ℕ → ℕ} (scalar : Rate0 f) : Rate (X:=X) 0 (fun N _ => f N) :=
  ⟨scalar.sign, fun η h => (scalar.bound η h).mono (fun _ b _ => b ())⟩

def prep {N : ℕ} (j : Job N) := MainFloorHybridTrialCm.overhead
  (Trial.request (floorContext j.field j.slope j.budget j.level) (request j.plan j.field j.slope j.budget j.level)) true

private theorem reportWidth {N : ℕ} (j : Job N) : (request j.plan j.field j.slope j.budget j.level).params.Y =
    LatePrivateCutoffs.units j.plan.floor N := j.plan.floor_eq

theorem exact_rate {N0 : ℚ} (positive : (0 : ℝ) < (N0 - 1/100000 : ℚ))
    (same : ∀ N x, (jobs N x).plan.floor=N0) {span stack height : Cost X}
    (U : Rate 0 span) (W : Rate 0 stack) (H : Rate 0 height)
    (setup : Rate 0 (fun N x => prep (jobs N x))) :
    Rate (((N0-1/100000 : ℚ) : ℝ)) (fun N x =>
      let job := jobs N x
      fare job.plan job.field job.slope job.budget job.level (span N x) (stack N x) (height N x) +
        fixed (stack N x) (height N x)) := by
  let b := ((N0-1/100000 : ℚ) : ℝ)
  let entry := Setting.form accessor
  have floorPos : (0 : ℝ) < N0 := by push_cast at positive; norm_num at positive; linarith
  have q : Rate b (fun N x => quota (jobs N x).plan.floor N) := by
    refine (units_rate (X:=X) positive).mono (Eventually.of_forall fun N x => ?_)
    rw [same N x,quota]
  have fix : Rate 0 (fun N x => fixed (stack N x) (height N x)) := ((W.add H).add (.c 2)).pow _
  have desk : Rate 0 (fun N x => Trial.Auxiliary.space (Trial.Auxiliary.exponent entry ScreenReport.exponent) N (span N x)) :=
    ((((Rate.bits.add U).add (.c 2)).pow _).add U).add (.c 200)
  have routeCost := BitTape.Public.fee_rate Trial.Auxiliary.route (((Rate.c 2).left U).add (.c 20))
  have work := (((routeCost.add (BitTape.Public.susp_rate Trial.Auxiliary.ask (Trial.Auxiliary.close false) desk)).add
    (BitTape.Public.susp_rate Trial.Auxiliary.ask (Trial.Auxiliary.close true) desk)).add (Rate.c 5))
  have unit : Rate 0 (fun N x => RetimedMainFloorOrdinaryCm.unit entry N (span N x)) :=
    ((Rate.bits.add U).add (.c 2)).pow _
  have raw : Rate 0 (fun N x =>
      let j := jobs N x
      localFare j.plan j.field j.slope j.budget j.level (span N x)) :=
    setup.add (work.add (unit.left (spread rational_rate)))
  have alg : Rate 0 (fun N x =>
      let j := jobs N x
      reportFare entry N (span N x) (request j.plan j.field j.slope j.budget j.level).params.Y) := by
    apply (unit.left (spread (algebraic_rate floorPos))).mono
    refine Eventually.of_forall fun N x => ?_
    dsimp only
    rw [reportWidth,same N x]
    rfl
  have overhead := (Rate.c 3 : Rate (X:=X) 0 (fun _ _ => 3)).left fix
  have sum := ((fix.widen q.sign).add (((q.add ((Rate.c 1).widen q.sign)).right fix).add
    ((q.right raw).add ((q.right alg).add (q.right overhead))))).add (fix.widen q.sign)
  apply sum.mono
  refine Eventually.of_forall fun N x => ?_
  unfold fare Private.Source.bill
  dsimp only [entry]
  simp only [Nat.zero_add,Nat.one_mul]
  rw [show fixed (stack N x) (height N x)+2*fixed (stack N x) (height N x)=
    3*fixed (stack N x) (height N x) by omega]
  omega

end MainResidentFloorHybridRateCm

#print axioms MainResidentFloorHybridRateCm.exact_rate
