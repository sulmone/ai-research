module

public import Wave3GPrivateTenMainInputs
public import BitTapeSharpSources
import all BitTapeSharpSources

@[expose] public section

/-! A mounted ten-tag Main itinerary, with Brown's original reached private
reader, recursive child keys, and charged stack. -/
noncomputable section
namespace RetimedMainCallbackCm

open BitTape
open BitTape.Private.Source
open BitTape.Private.Entry (Served Setting)
open BitYSource
open BitYSource.Rank (Request)
open BitXCode (T num)
open BitYCost (Call)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open SmallFactorStreamedTrials (Input ret)
open Wave3GPrivateTenMainInputs (base width fieldHeight degree)
open BitTape.TreeIO (state)
open LateInternalGatePrices (genus)
open BitReachedDescentCharge (perLaunchBudget)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {k N : ℕ}

def routes : Fin 10 → ℕ := ![5, 3, 2, 2, 1, 1, 1, 0, 0, 0]

structure Limits where
  raw : ℕ
  alg : ℕ
  cand : ℕ

/-- Each internal level records the parent exponent, the next report
exponent, and the exact paid report mode selected by the mounted itinerary. -/
structure Cut where
  bits : ℕ
  next : ℕ
  fast : Bool
  limits : Limits

structure Plan (N : ℕ) where
  floor : ℚ
  tag : ℕ → Fin 10
  maxLabel : ℕ
  cut : ℕ → Cut
  root : Fin 10 → Limits

namespace Plan

variable (c : Plan N)

def top (i : Fin 10) : BitPrivateTopInput.Params :=
  let e := MainRoutedSchedule.levelBits N (routes i)
  let u := c.root i
  ⟨fieldHeight N, width N c.floor e, FifthOwnRationalPopulation.rationalCutoff N,
    2 ^ base N c.floor, 2 ^ MainRoutedSchedule.levelBits N (routes i + 1),
    u.raw, u.alg, u.cand⟩

def level (j : ℕ) : BitPrivateRecursiveInput.Level :=
  let e := c.cut j
  ⟨e.bits, ⟨fieldHeight N, width N c.floor e.bits, FifthOwnRationalPopulation.rationalCutoff N,
    base N c.floor, c.maxLabel, e.next, e.fast, N.size + 1,
    e.limits.raw, e.limits.alg, e.limits.cand⟩⟩

def schedule : BitPrivateRecursiveInput.Schedule :=
  ⟨base N c.floor, c.maxLabel, c.level⟩

theorem floor_eq : 2 ^ c.schedule.terminal = LatePrivateCutoffs.units c.floor N := by
  change 2 ^ base N c.floor = _
  rw [base, LatePrivateCutoffs.units, Nat.size_pow, Nat.add_sub_cancel]

variable (a : Setting k N)

def branch (inside : Bool) (h j : ℕ) : BitYSource.Kids.Branch N :=
  if inside then
    Climb.next a.rh a.grh (Forms.region N a.bad true a.s) c.schedule h j
  else
    BitPrivateRecursiveInput.launch a.rh a.grh BitCantorBudgetedTrial.execute
      N a.s.Q a.s.r c.schedule (Forms.form true a.s) a.bad h j

def first (p : ℕ) : Request N :=
  let i := c.tag p
  (Forms.region N a.bad false a.s).top p (BitPrivateTopInput.slope p a.s.Q a.s.r).val
    (c.branch a false N.size.size (routes i)) .nil (c.top i)

def later (p : ℕ) (s : ZMod p) (h j : ℕ) : Request N :=
  (Forms.region N a.bad true a.s).internal p s.val (c.branch a true h j) .nil (c.level j).frame

def start (p : ℕ) : Dispatched N :=
  let i := c.tag p
  let t := c.top i
  .frame (a.ctx false N.size.size (routes i)) (c.first a p) t.raw t.algebraic t.candidates

def stage (p : ℕ) (s : ZMod p) (h j : ℕ) : Dispatched N :=
  let i := (c.level j).frame
  .frame (a.ctx true h j) (c.later a p s h j) i.raw i.algebraic i.candidates

def skip (p : ℕ) (s : ZMod p) : ℕ → ℕ → Dispatched N
  | 0, _ => .failed
  | h+1, j =>
    let e := c.level (j+1)
    if p ≤ 2 ^ e.bits then
      if p ≤ 2 ^ e.frame.cut then skip p s h (j+1)
      else c.stage a p s h (j+1)
    else .failed

def choose (inside : Bool) (p : ℕ) (s : ZMod p) (h j : ℕ) : Dispatched N :=
  if p ≤ 2 ^ c.schedule.terminal then (if inside then .failed else .empty)
  else if p ≤ 2 ^ c.schedule.maxLabel then c.skip a p s h j else .failed

def source (p : ℕ) : Input (Outcome N Word) :=
  invoke (c.start a p) (a.once false)

theorem steps (p : ℕ) (s : ZMod p) (h j : ℕ) :
    Climb.recursor a.rh a.grh (Forms.region N a.bad true a.s) c.schedule h j p s =
      invoke (c.skip a p s h j) (a.once true) := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    rw [Climb.rec_step, skip]
    by_cases high : p ≤ 2 ^ (c.level (j+1)).bits
    · have ok : p ≤ 2 ^ (c.schedule.atLevel (j+1)).bits := high
      rw [ite_eq_left high, ite_eq_left ok]
      by_cases low : p ≤ 2 ^ (c.level (j+1)).frame.cut
      · have ok' : p ≤ 2 ^ (c.schedule.atLevel (j+1)).frame.cut := low
        rw [ite_eq_left low, ite_eq_left ok']
        exact ih _
      · have ok' : ¬p ≤ 2 ^ (c.schedule.atLevel (j+1)).frame.cut := low
        rw [ite_eq_right low, ite_eq_right ok']
        change _ = BitYSource.Frame.run ((c.later a p s h (j+1)).trial a.rh a.grh true) _ _ _
        rw [later, BitYSource.Rank.Region.int_trial]
        rfl
    · have ok : ¬p ≤ 2 ^ (c.schedule.atLevel (j+1)).bits := high
      rw [ite_eq_right high, ite_eq_right ok]
      rfl

theorem child (inside : Bool) (h j p : ℕ) (s : ZMod p) (hp : p.Prime) :
    c.branch a inside h j p s = invoke (c.choose a inside p s h j) (a.once true) := by
  have prime := (NativeLiteralPrimeTest.correct a.rh a.grh p).mpr hp
  have e := c.steps a p s h j
  funext bits
  by_cases lo : p ≤ 2 ^ c.schedule.terminal
  · cases inside <;> simp only [branch, Climb.next, BitPrivateRecursiveInput.launch, choose,
      BitPrivateRecursiveInput.legalTest, prime, lo, Nat.not_lt.mpr lo, false_and,
      decide_false, Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;> rfl
  have lt := Nat.lt_of_not_ge lo
  by_cases hi : p ≤ 2 ^ c.schedule.maxLabel
  · cases inside <;> simp only [branch, Climb.next, BitPrivateRecursiveInput.launch, choose,
      BitPrivateRecursiveInput.legalTest, prime, lo, lt, hi, true_and, decide_true,
      Bool.and_true, Bool.false_eq_true, ite_true, ite_false] <;> exact congrFun e bits
  · cases inside <;> simp only [branch, Climb.next, BitPrivateRecursiveInput.launch, choose,
      BitPrivateRecursiveInput.legalTest, prime, lo, lt, hi, true_and, decide_false,
      Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;> rfl

end Plan

variable {c : Plan N} {a : Setting k N}
variable {D E : T} {W S : ℕ}

def program (D E : T) : Draw.Block Pair.Port :=
  BitTape.Private.Source.program E (Setting.controller D ScreenReport.block)

/-- Values visible to the physical dispatch closure and resident field reader.
The root packet is unchanged from the private factor scanner's call. -/
structure Ready (c : Plan N) (a : Setting k N) (D E : T) (W S : ℕ) : Prop where
  first : ∀ p, p.Prime → p ≤ N →
    Boundary E (.pair a.key (num p)) (c.start a p) W
  next : ∀ inside h j p (s : ZMod p), p.Prime → p.size ≤ 3 * N.size + 1 →
    Boundary E (childRequest (a.ctx inside h j) p s) (c.choose a inside p s h j) W
  topOk : ∀ p, p.Prime → p ≤ N →
    Trial.Ok (Setting.form D) (a.ctx false N.size.size (routes (c.tag p))) (c.first a p)
      (Setting.span N S)
  innerOk : ∀ p (s : ZMod p) h j, p.Prime → p.size ≤ 3 * N.size + 1 →
    Trial.Ok (Setting.form D) (a.ctx true h j) (c.later a p s h j) (Setting.span N S)

def fixed (D E : T) (W H : ℕ) : ℕ :=
  (W+H+2) ^ (BitTape.Private.Source.realize E (Setting.controller D ScreenReport.block)).choose

abbrev Runs (D E : T) (N W S H : ℕ) :=
  Work E (Setting.controller D ScreenReport.block) N W
    (Setting.space D ScreenReport.exponent N S) (fixed D E W H)

def rawFee (D : T) (N S : ℕ) (r : Request N) : ℕ :=
  Setting.routeTime N S + Setting.space D ScreenReport.exponent N S * genus r.params.y

def algFee (D : T) (N S : ℕ) (r : Request N) : ℕ :=
  Setting.space D ScreenReport.exponent N S *
    BitYSource.reportScale r.params.fast r.params.base r.params.Y

def Fare (D E : T) (N W S H : ℕ) (r : Request N) (b : Limits) (child : ℕ) : ℕ :=
  bill (fixed D E W H) (rawFee D N S r) (algFee D N S r) child
    b.raw b.alg b.cand r.params.room

/-- A checked fare envelope at every level. Carries make no reader call. -/
structure PriceBounds (c : Plan N) (a : Setting k N) (D E : T) (W S : ℕ)
    (fee : ℕ → ℕ → ℕ) (root : ℕ) : Prop where
  floor : ∀ h j, fixed D E W (N.size.size+1) ≤ fee h j
  carry : ∀ h j, fee h (j+1) ≤ fee (h+1) j
  step : ∀ h j p (s : ZMod p), p.Prime → p.size ≤ 3 * N.size + 1 →
    Fare D E N W S (N.size.size+1) (c.later a p s h (j+1))
      (c.cut (j+1)).limits (fee h (j+1)) ≤ fee (h+1) j
  top : ∀ p, p.Prime → p ≤ N →
    Fare D E N W S (N.size.size+1) (c.first a p) (c.root (c.tag p))
      (fee N.size.size (routes (c.tag p))) ≤ root

variable {fee : ℕ → ℕ → ℕ} {cost : ℕ}

def Promise (c : Plan N) (a : Setting k N) (D E : T) (W S : ℕ)
    (fee : ℕ → ℕ → ℕ) (h j : ℕ) : Prop :=
  ∀ (p : ℕ) (s : ZMod p), p.Prime → p.size ≤ 3 * N.size + 1 → ∀ key,
    Boundary E key (c.skip a p s h j) W →
    Runs D E N W S (N.size.size+1) h key (invoke (c.skip a p s h j) (a.once true))
      (fee h j)

private theorem childWork (ready : Ready c a D E W S)
    (bounds : PriceBounds c a D E W S fee cost) {h j : ℕ}
    (ih : Promise c a D E W S fee h j) (inside : Bool)
    (p : ℕ) (s : ZMod p) (prime : p.Prime) (small : p.size ≤ 3*N.size+1) :
    Runs D E N W S (N.size.size+1) h (childRequest (a.ctx inside h j) p s)
      (c.branch a inside h j p s) (fee h j) := by
  have go := ready.next inside h j p s prime small
  rw [c.child a inside h j p s prime]
  unfold Plan.choose at go ⊢
  by_cases low : p ≤ 2 ^ c.schedule.terminal
  · simp only [ite_eq_left low] at go ⊢
    cases inside
    · exact (Work.empty go).extend (Nat.zero_le h) (bounds.floor _ _)
    · exact (Work.fail go).extend (Nat.zero_le h) (bounds.floor _ _)
  simp only [ite_eq_right low] at go ⊢
  by_cases high : p ≤ 2 ^ c.schedule.maxLabel
  · simp only [ite_eq_left high] at go ⊢
    exact ih p s prime small _ go
  · simp only [ite_eq_right high] at go ⊢
    exact (Work.fail go).extend (Nat.zero_le h) (bounds.floor _ _)

private theorem promise (ready : Ready c a D E W S)
    (bounds : PriceBounds c a D E W S fee cost) (h j : ℕ) :
    Promise c a D E W S fee h j := by
  induction h generalizing j with
  | zero =>
    intro p s prime small key go
    exact (Work.fail go).extend le_rfl (bounds.floor _ _)
  | succ h ih =>
    intro p s prime small key go
    rw [Plan.skip] at go ⊢
    by_cases high : p ≤ 2 ^ (c.level (j+1)).bits
    · simp only [ite_eq_left high] at go ⊢
      by_cases low : p ≤ 2 ^ (c.level (j+1)).frame.cut
      · simp only [ite_eq_left low] at go ⊢
        exact (ih (j+1) p s prime small _ go).extend (Nat.le_succ h) (bounds.carry _ _)
      simp only [ite_eq_right low] at go ⊢
      have ticket : Ticket (Setting.controller D ScreenReport.block) (a.ctx true h (j+1))
          (c.later a p s h (j+1)) true (a.once true (c.later a p s h (j+1)))
          (rawFee D N S (c.later a p s h (j+1))) (algFee D N S (c.later a p s h (j+1)))
          (Setting.space D ScreenReport.exponent N S) :=
        a.ticket ScreenReport.all_exec (ready.innerOk p s h (j+1) prime small)
      have run := Work.serve (h := h) (by exact le_rfl) go ticket
        (childWork ready bounds (ih (j+1)) true)
      exact run.extend le_rfl (bounds.step h j p s prime small)
    · simp only [ite_eq_right high] at go ⊢
      exact (Work.fail go).extend (Nat.zero_le _) (bounds.floor _ _)

theorem rootWork (ready : Ready c a D E W S)
    (bounds : PriceBounds c a D E W S fee cost)
    (p : ℕ) (prime : p.Prime) (small : p ≤ N) :
    Runs D E N W S (N.size.size+1) (N.size.size+1) (.pair a.key (num p)) (c.source a p) cost := by
  have ticket : Ticket (Setting.controller D ScreenReport.block)
      (a.ctx false N.size.size (routes (c.tag p))) (c.first a p) false
      (a.once false (c.first a p)) (rawFee D N S (c.first a p)) (algFee D N S (c.first a p))
      (Setting.space D ScreenReport.exponent N S) :=
    a.ticket ScreenReport.all_exec (ready.topOk p prime small)
  have run := Work.serve (h := N.size.size) (by exact le_rfl) (ready.first p prime small) ticket
    (childWork ready bounds (promise ready bounds N.size.size (routes (c.tag p))) false)
  exact run.extend le_rfl (bounds.top p prime small)

/-- The charged callback has the exact root and return ports expected by the
private factor-list scanner. Each reached child shares its parent's field,
and the returned suffix is the suffix of the very same input stream. -/
theorem served (ready : Ready c a D E W S)
    (bounds : PriceBounds c a D E W S fee cost) (inputFits : N.size+1 ≤ W)
    (outputFits : output N (Setting.space D ScreenReport.exponent N S) (N.size.size+1) ≤ W)
    (paid : cost + fixed D E W (N.size.size+1) ≤ perLaunchBudget N) :
    Served (program D E) a.key N W (c.source a) := by
  intro p prime small bits tail result reach
  obtain ⟨used, same, fit, exec⟩ :=
    (BitTape.Private.Source.realize E (Setting.controller D ScreenReport.block)).choose_spec
      inputFits outputFits (rootWork ready bounds p prime small) reach
  exact ⟨used, same, fit, exec.mono paid⟩

end RetimedMainCallbackCm

#print axioms RetimedMainCallbackCm.Plan.floor_eq
#print axioms RetimedMainCallbackCm.served
