module

public import MainResidentDispatchCm
public import BitTapePrivateEntryCharge
import all BitTapePrivateEntryCharge

@[expose] public section

/-! Factor the fixed evaluator and room charges out of the retimed
recursion. The remaining integer recurrence uses exactly the frame
quotas and report cutoffs stored in the resident plan. -/
noncomputable section
namespace MainRecursiveFareCm

open Filter Real IntegerInputScales
open BitTape BitXCode
open BitTape.Private.Entry (Setting)
open BitTape.Private.Entry.Setting (mul mul_ge mul_step charge_one)
open BitYBackend (Rate Cost)
open BitYSource (reportScale)
open BitYSource.Climb (toll)
open LateInternalGatePrices (genus)
open RetimedMainCallbackCm (Plan Limits routes PriceBounds Fare fixed)
open BitReachedDescentCharge (perLaunchBudget)

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3100000

variable {N k : ℕ}

def line (N y alg children : ℕ) (b : Limits) :=
  (1 + b.raw*genus y + b.alg*alg) + b.cand*((N.size+1)*(toll N 0+children))

def internal (c : Plan N) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h+1, j =>
    let level := c.cut (j+1)
    let next := internal c h (j+1)
    max next (line N (FifthOwnRationalPopulation.rationalCutoff N)
      (reportScale level.fast (2^c.schedule.terminal) (2^level.next)) next level.limits)

def root (c : Plan N) (i : Fin 10) : ℕ :=
  line N (c.top i).rational (reportScale true (c.top i).base (c.top i).target)
    (internal c N.size.size (routes i)) (c.root i)

def largest (c : Plan N) := Finset.univ.sup (root c)

def F (D E : T) (N W : ℕ) := fixed D E W (N.size.size+1)
def Z (N S : ℕ) := Setting.routeTime N S
def V (D : T) (N S : ℕ) := Setting.space D ScreenReport.exponent N S

def charged (D E : T) (c : Plan N) (W S h j : ℕ) :=
  mul (F D E N W) (Z N S) (V D N S) h * internal c h j

def total (D E : T) (c : Plan N) (W S : ℕ) :=
  mul (F D E N W) (Z N S) (V D N S) (N.size.size+1) * largest c

private theorem internal_pos (c : Plan N) (h j : ℕ) : 1 ≤ internal c h j := by
  induction h generalizing j with
  | zero => exact le_rfl
  | succ h ih => exact (ih (j+1)).trans (le_max_left _ _)

theorem bounds (D E : T) (c : Plan N) (a : Setting k N) (W S : ℕ) :
    PriceBounds c a D E W S (charged D E c W S) (total D E c W S) := by
  constructor
  · intro h j
    have growth := mul_ge (F D E N W) (Z N S) (V D N S) h
    have positive := Nat.le_mul_of_pos_right
      (mul (F D E N W) (Z N S) (V D N S) h) (internal_pos c h j)
    exact (show F D E N W ≤ _ by omega).trans positive
  · intro h j
    unfold charged
    rw [mul_step]
    exact Nat.mul_le_mul (by omega) (le_max_left _ _)
  · intro h j p s prime small
    let e := c.cut (j+1)
    let y := FifthOwnRationalPopulation.rationalCutoff N
    let alg := reportScale e.fast (2^c.schedule.terminal) (2^e.next)
    have take := charge_one (N:=N) (F:=F D E N W) (Z:=Z N S) (V:=V D N S)
      (h:=h) (t:=internal c h (j+1)) e.limits.raw e.limits.alg e.limits.cand
      (genus y) alg (N.size+1) 1 (by unfold genus; positivity) le_rfl le_rfl
    have upper : line N y alg (internal c h (j+1)) e.limits ≤ internal c (h+1) j :=
      le_max_right _ _
    rw [one_mul] at take
    exact take.trans (Nat.mul_le_mul_left _ upper)
  · intro p prime small
    let i := c.tag p
    let e := c.top i
    have take := charge_one (N:=N) (F:=F D E N W) (Z:=Z N S) (V:=V D N S)
      (h:=N.size.size) (t:=internal c N.size.size (routes i)) (c.root i).raw (c.root i).alg (c.root i).cand
      (genus e.rational) (reportScale true e.base e.target) (N.size+1) 1
      (by unfold genus; positivity) le_rfl le_rfl
    have upper : root c i ≤ largest c :=
      Finset.le_sup (s:=Finset.univ) (f:=root c) (Finset.mem_univ i)
    rw [one_mul] at take
    exact take.trans (Nat.mul_le_mul_left _ upper)

open BitTape.Private.Source (private_depth)

theorem total_rate {X : ℕ → Type} (D E : T) (c : ∀ N, X N → Plan N)
    {span width : Cost X} (U : Rate 0 span) (W : Rate 0 width) {b : ℝ}
    (aggregate : Rate b (fun N x => largest (c N x))) :
    Rate b (fun N x => total D E (c N x) (width N x) (span N x) +
      F D E N (width N x)) := by
  have poly : Rate 0 (fun N x => F D E N (width N x)) :=
    ((W.add private_depth).add (.c 2)).pow _
  have setup : Rate 0 (fun N x => Z N (span N x)) := Setting.route_rate U
  have report : Rate 0 (fun N x => V D N (span N x)) :=
    Setting.space_rate D ScreenReport.exponent U
  have depth : Rate (X:=X) 0 (fun N _ => (2:ℕ)^(N.size.size+1)) := by
    have base : Rate (X:=X) 0 (fun N _ => LateInternalOverhead.multiplier N) :=
      Rate.small LateInternalOverhead.multiplierRate
    refine (base.left (Rate.c 2)).mono (Eventually.of_forall fun N _ => ?_)
    unfold LateInternalOverhead.multiplier
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left
      (by have h : 0<(N.size+1)^2 := by positivity
          omega) _)
  have multiplier := (((((Rate.c 2).left poly).add setup).add report).add (.c 1)).left depth
  exact (multiplier.left aggregate).add (poly.widen aggregate.sign)

/-- Once the explicit numerical row recurrence is paid with a strict
margin, the single uniform physical callback fits the printed launch. -/
theorem within_launch {X : ℕ → Type} (D E : T) (c : ∀ N, X N → Plan N)
    {span width : Cost X} (U : Rate 0 span) (W : Rate 0 width) {b : ℝ}
    (aggregate : Rate b (fun N x => largest (c N x))) (margin : b < 1921/2000) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N,
      total D E (c N x) (width N x) (span N x) + F D E N (width N x) ≤ perLaunchBudget N := by
  let ε := (1921/2000-b)/2
  have ep : 0<ε := by dsimp only [ε]; positivity
  have nominal : b+ε ≤ 1921/2000 := by dsimp only [ε]; linarith
  filter_upwards [(total_rate D E c U W aggregate).bound ε ep,
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N bound positive
  intro x
  exact (Nat.cast_le (α:=ℝ)).mp ((bound x).trans
    ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right nominal positive)).trans (Nat.le_ceil _)))

end MainRecursiveFareCm

#print axioms MainRecursiveFareCm.bounds
#print axioms MainRecursiveFareCm.within_launch
