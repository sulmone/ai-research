module

public import RetimedMainWidthCm

@[expose] public section

/-! Run the mounted retimed Main dispatcher with the bounded depth and
level that actually reach the private factor-list callback. -/
noncomputable section
namespace RetimedMainReachedCm

open BitTape
open BitTape.Private.Source
open BitTape.Private.Entry (Served Setting)
open BitTape.Private.Entry.Setting (childCost span)
open BitTape.TreeIO (width)
open BitXCode (T num)
open RetimedMainCallbackCm (Plan routes PriceBounds Promise Runs rawFee algFee fixed program)
open BitReachedDescentCharge (perLaunchBudget)

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {k N M W : ℕ} {c : Plan N} {a : Setting k N} {D : T}

abbrev code (D : T) (c : Plan N) := RetimedMainDispatchCm.dispatch D c

structure Mounted (c : Plan N) (a : Setting k N) (D : T) (M W : ℕ) : Prop where
  visible : RetimedMainWidthCm.Visible c a D M
  marked : a.Marked
  tag : ∀ p, p.Prime → p ≤ N → c.tag p = RetimedMainTagCm.tag N p
  windows : ∀ i, TenScreenNumericCm.bottom N i - 1 ≤ M ∧ TenScreenNumericCm.top N i ≤ M
  table : RetimedMainWalkCm.Table c (RetimedMainTableCm.selector c) M
  base : c.schedule.terminal ≤ M
  labels : c.schedule.maxLabel ≤ M
  span : span N M ≤ W
  entry : RetimedMainRootCm.entryPrice N (M+RetimedMainTagCm.price N M)+20 ≤ W
  child : childCost N M+20 ≤ W

open RetimedMainWidthCm (Visible root_bound child_bound root_ok inner_ok)

private theorem failed_width : width (dispatchTree (.failed : Dispatched N)) ≤ span N M := by
  change 1 ≤ span N M
  unfold span
  omega

private theorem empty_width : width (dispatchTree (.empty : Dispatched N)) ≤ span N M := by
  change 3 ≤ span N M
  unfold span
  omega

private theorem skip_width (vis : Visible c a D M)
    {p : ℕ} (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p)
    (h j : ℕ) (hj : h+j≤N.size.size+5) :
    width (dispatchTree (c.skip a p s h j)) ≤ span N M := by
  induction h generalizing j with
  | zero => exact failed_width
  | succ h ih =>
    rw [Plan.skip]
    split
    · split
      · exact ih (j+1) (by omega)
      · exact (inner_ok vis (show h+(j+1)≤N.size.size+5 by omega) small pos s).1
    · exact failed_width

private theorem choose_width (vis : Visible c a D M) (inside : Bool)
    {h j p : ℕ} (hj : h+j≤N.size.size+5) (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    width (dispatchTree (c.choose a inside p s h j)) ≤ span N M := by
  unfold Plan.choose
  split
  · cases inside
    · exact empty_width
    · exact failed_width
  · split
    · exact skip_width vis small pos s h j hj
    · exact failed_width

private theorem root_boundary (ready : Mounted c a D M W) {p : ℕ}
    (prime : p.Prime) (small : p ≤ N) :
    Boundary (code D c) (a.rootKey p) (c.start a p) W :=
  ⟨(root_bound ready.visible small).trans ready.span,
    (root_ok ready.visible prime small).1.trans ready.span,
    (RetimedMainDispatchCm.root_call ready.marked ready.visible.fits ready.visible.get
      ready.windows ready.tag p prime small).mono ready.entry⟩

private theorem child_boundary (ready : Mounted c a D M W) (inside : Bool)
    {h j p : ℕ} (hj : h+j≤N.size.size+5) (small : p.size≤3*N.size+1) (pos : 0<p) (s : ZMod p) :
    Boundary (code D c) (a.childKey inside h j p s) (c.choose a inside p s h j) W :=
  ⟨(child_bound ready.visible inside hj small pos s).trans ready.span,
    (choose_width ready.visible inside hj small pos s).trans ready.span,
    (RetimedMainDispatchCm.next_call ready.visible.get ready.visible.fits.bound.2.1 ready.table
      ready.base ready.labels inside hj small pos s).mono ready.child⟩

variable {fee : ℕ → ℕ → ℕ} {cost : ℕ}

private theorem childWork (ready : Mounted c a D M W)
    (bounds : PriceBounds c a D (code D c) W M fee cost) {h j : ℕ}
    (hj : h+j≤N.size.size+5) (ih : Promise c a D (code D c) W M fee h j) (inside : Bool)
    (p : ℕ) (s : ZMod p) (prime : p.Prime) (small : p.size ≤ 3*N.size+1) :
    Runs D (code D c) N W M (N.size.size+1) h (childRequest (a.ctx inside h j) p s)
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

private theorem promise (ready : Mounted c a D M W)
    (bounds : PriceBounds c a D (code D c) W M fee cost) (h j : ℕ) (hj : h+j≤N.size.size+5) :
    Promise c a D (code D c) W M fee h j := by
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
      have ticket : Ticket (Setting.controller D ScreenReport.block) (a.ctx true h (j+1))
          (c.later a p s h (j+1)) true (a.once true (c.later a p s h (j+1)))
          (rawFee D N M (c.later a p s h (j+1))) (algFee D N M (c.later a p s h (j+1)))
          (Setting.space D ScreenReport.exponent N M) :=
        a.ticket ScreenReport.all_exec (inner_ok ready.visible nextBound small prime.pos s).2
      have run := Work.serve (h := h) (by exact le_rfl) go ticket
        (childWork ready bounds nextBound prev true)
      exact run.extend le_rfl (bounds.step h j p s prime small)
    · simp only [ite_eq_right high] at go ⊢
      exact (Work.fail go).extend (Nat.zero_le _) (bounds.floor _ _)

theorem rootWork (ready : Mounted c a D M W)
    (bounds : PriceBounds c a D (code D c) W M fee cost) {p : ℕ} (prime : p.Prime) (small : p ≤ N) :
    Runs D (code D c) N W M (N.size.size+1) (N.size.size+1) (a.rootKey p) (c.source a p) cost := by
  have levelBound := Nat.add_le_add_left (RetimedMainWidthCm.route_bound (c.tag p)) N.size.size
  have ticket : Ticket (Setting.controller D ScreenReport.block)
      (a.ctx false N.size.size (routes (c.tag p))) (c.first a p) false
      (a.once false (c.first a p)) (rawFee D N M (c.first a p)) (algFee D N M (c.first a p))
      (Setting.space D ScreenReport.exponent N M) :=
    a.ticket ScreenReport.all_exec (root_ok ready.visible prime small).2
  have run := Work.serve (h := N.size.size) (by exact le_rfl) (root_boundary ready prime small) ticket
    (childWork ready bounds levelBound (promise ready bounds _ _ levelBound) false)
  exact run.extend le_rfl (bounds.top p prime small)

/-- The actual retimed dispatch, report gates, and recursive stack occupy
the same callback port as the stock factor-list scanner. -/
theorem served (ready : Mounted c a D M W)
    (bounds : PriceBounds c a D (code D c) W M fee cost) (inputFits : N.size+1 ≤ W)
    (outputFits : output N (Setting.space D ScreenReport.exponent N M) (N.size.size+1) ≤ W)
    (paid : cost + fixed D (code D c) W (N.size.size+1) ≤ perLaunchBudget N) :
    Served (program D (code D c)) a.key N W (c.source a) := by
  intro p prime small bits tail result reach
  obtain ⟨used, same, fit, exec⟩ :=
    (BitTape.Private.Source.realize (code D c) (Setting.controller D ScreenReport.block)).choose_spec
      inputFits outputFits (rootWork ready bounds prime small) reach
  exact ⟨used, same, fit, exec.mono paid⟩

end RetimedMainReachedCm

#print axioms RetimedMainReachedCm.served
