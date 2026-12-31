module

public import MainResidentDispatchCm
public import MainRecursiveFareCm
public import RetimedMainReachedCm
public import Batteries.Tactic.OpenPrivate
import all RetimedMainReachedCm

@[expose] public section

/-! Run the physically resident Main plan through the same recursive
interpreter for every numerical input and every mounted itinerary. -/
noncomputable section
namespace MainResidentRunCm

open BitTape BitXCode
open BitTape.Private.Entry (Served Setting)
open BitTape.Private.Entry.Setting (span)
open BitTape.Private.Source
open BitTape.TreeIO (width)
open RetimedMainCallbackCm (Plan routes PriceBounds Promise Runs rawFee algFee fixed program)
open RetimedMainWidthCm (Visible root_bound child_bound root_ok inner_ok)
open MainResidentDispatchCm (Bound dispatch rootFee childFee)
open MainSettledSettingCm (accessor)
open MainRecursiveFareCm (F V total)
open BitReachedDescentCharge (perLaunchBudget)
open private choose_width from RetimedMainReachedCm

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3300000

variable {k N S W : ℕ} {c : Plan N} {a : Setting k N} {probes : T}

structure Ready (c : Plan N) (a : Setting k N) (probes : T) (S W : ℕ) : Prop where
  visible : Visible c a accessor S
  mounted : Bound c a probes
  tag : ∀ p, p.Prime → p ≤ N → c.tag p = RetimedMainTagCm.tag N p
  windows : ∀ i, TenScreenNumericCm.bottom N i - 1 ≤ S ∧ TenScreenNumericCm.top N i ≤ S
  table : RetimedMainWalkCm.Table c (RetimedMainTableCm.selector c) S
  base : c.schedule.terminal ≤ S
  labels : c.schedule.maxLabel ≤ S
  span : span N S ≤ W
  entry : rootFee N S (RetimedMainTagCm.price N S)+20 ≤ W
  child : childFee N S+20 ≤ W

private theorem root_boundary (ready : Ready c a probes S W) {p : ℕ}
    (prime : p.Prime) (small : p ≤ N) :
    Boundary dispatch (a.rootKey p) (c.start a p) W :=
  ⟨(root_bound ready.visible small).trans ready.span, (root_ok ready.visible prime small).1.trans ready.span,
    (MainResidentDispatchCm.root_dispatch ready.mounted ready.visible.fits ready.windows ready.tag
      prime small).mono ready.entry⟩

private theorem child_boundary (ready : Ready c a probes S W) (inside : Bool)
    {h j p : ℕ} (hj : h+j≤N.size.size+5) (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    Boundary dispatch (a.childKey inside h j p s) (c.choose a inside p s h j) W :=
  ⟨(child_bound ready.visible inside hj small pos s).trans ready.span,
    (choose_width ready.visible inside hj small pos s).trans ready.span,
    (MainResidentDispatchCm.next_dispatch ready.mounted ready.visible.fits.bound.2.1 ready.table
      ready.base ready.labels inside hj small pos s).mono ready.child⟩

variable {fee : ℕ → ℕ → ℕ} {cost : ℕ}

private theorem childWork (ready : Ready c a probes S W)
    (bounds : PriceBounds c a accessor dispatch W S fee cost) {h j : ℕ}
    (hj : h+j≤N.size.size+5) (ih : Promise c a accessor dispatch W S fee h j) (inside : Bool)
    (p : ℕ) (s : ZMod p) (prime : p.Prime) (small : p.size ≤ 3*N.size+1) :
    Runs accessor dispatch N W S (N.size.size+1) h (childRequest (a.ctx inside h j) p s)
      (c.branch a inside h j p s) (fee h j) := by
  have go := child_boundary ready inside hj small prime.pos s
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

private theorem promise (ready : Ready c a probes S W)
    (bounds : PriceBounds c a accessor dispatch W S fee cost) (h j : ℕ) (hj : h+j≤N.size.size+5) :
    Promise c a accessor dispatch W S fee h j := by
  induction h generalizing j with
  | zero =>
    intro p s prime small key go
    exact (Work.fail go).extend le_rfl (bounds.floor _ _)
  | succ h ih =>
    intro p s prime small key go
    have nextBound : h+(j+1)≤N.size.size+5 := by omega
    have prev := ih (j+1) nextBound
    rw [Plan.skip] at go ⊢
    by_cases high : p ≤ 2 ^ (c.level (j+1)).bits
    · simp only [ite_eq_left high] at go ⊢
      by_cases low : p ≤ 2 ^ (c.level (j+1)).frame.cut
      · simp only [ite_eq_left low] at go ⊢
        exact (prev p s prime small _ go).extend (Nat.le_succ h) (bounds.carry _ _)
      simp only [ite_eq_right low] at go ⊢
      have ticket : Ticket (Setting.controller accessor ScreenReport.block) (a.ctx true h (j+1))
          (c.later a p s h (j+1)) true (a.once true (c.later a p s h (j+1)))
          (rawFee accessor N S (c.later a p s h (j+1))) (algFee accessor N S (c.later a p s h (j+1)))
          (Setting.space accessor ScreenReport.exponent N S) :=
        a.ticket ScreenReport.all_exec (inner_ok ready.visible nextBound small prime.pos s).2
      have run := Work.serve (h := h) (by exact le_rfl) go ticket
        (childWork ready bounds nextBound prev true)
      exact run.extend le_rfl (bounds.step h j p s prime small)
    · simp only [ite_eq_right high] at go ⊢
      exact (Work.fail go).extend (Nat.zero_le _) (bounds.floor _ _)

theorem rootWork (ready : Ready c a probes S W)
    (bounds : PriceBounds c a accessor dispatch W S fee cost) {p : ℕ} (prime : p.Prime) (small : p ≤ N) :
    Runs accessor dispatch N W S (N.size.size+1) (N.size.size+1) (a.rootKey p) (c.source a p) cost := by
  have levelBound := Nat.add_le_add_left (RetimedMainWidthCm.route_bound (c.tag p)) N.size.size
  have ticket : Ticket (Setting.controller accessor ScreenReport.block)
      (a.ctx false N.size.size (routes (c.tag p))) (c.first a p) false
      (a.once false (c.first a p)) (rawFee accessor N S (c.first a p)) (algFee accessor N S (c.first a p))
      (Setting.space accessor ScreenReport.exponent N S) :=
    a.ticket ScreenReport.all_exec (root_ok ready.visible prime small).2
  have run := Work.serve (h := N.size.size) (by exact le_rfl) (root_boundary ready prime small) ticket
    (childWork ready bounds levelBound (promise ready bounds _ _ levelBound) false)
  exact run.extend le_rfl (bounds.top p prime small)

def engine : Draw.Block Pair.Port := program accessor dispatch

/-- One fixed callback uses the actual numerals and original resident
field on every reached private-prime read. -/
theorem served (ready : Ready c a probes S W) (inputFits : N.size+1 ≤ W)
    (outputFits : output N (V accessor N S) (N.size.size+1) ≤ W)
    (paid : total accessor dispatch c W S + F accessor dispatch N W ≤ perLaunchBudget N) :
    Served engine a.key N W (c.source a) := by
  intro p prime small bits tail result reach
  have bounds := MainRecursiveFareCm.bounds accessor dispatch c a W S
  obtain ⟨used, same, fit, ran⟩ :=
    (BitTape.Private.Source.realize dispatch (Setting.controller accessor ScreenReport.block)).choose_spec
      inputFits outputFits (rootWork ready bounds prime small) reach
  exact ⟨used, same, fit, ran.mono paid⟩

end MainResidentRunCm

#print axioms MainResidentRunCm.served
