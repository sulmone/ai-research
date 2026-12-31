module

public import MainHybridReaderCm
public import MainHybridParityCm
import all MainFloorHybridTrialCm

public section

/-! The fixed Main controller executes the same reader whose high
columns cancel. Regular frames reenter through the original child port. -/
noncomputable section
namespace MainHybridRunCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (width)
open BitTape.Private.Entry (Setting)
open BitTape.Private.Source (Work Boundary Ticket Done childRequest dispatchTree bill)
open MainInternalChildLoop (Outcome)
open RetimedMainCallbackCm (Plan routes rawFee algFee)
open MainResidentFloorDispatchCm (dispatch choose stage skip)
open MainResidentFloorWorkCm (engine fixed fare)
open RetimedMainFloorOrdinaryCm (floorContext request issued trialSpace)
open MainSettledSettingCm (accessor)
open MainHybridReaderCm (withChild source branch descend)
open MainFloorHybridTrialCm (block overhead isMarked)

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 5300000

variable {N k : ℕ} {c : Plan N} {a : Setting k N} {S U W : ℕ}

abbrev desk (N U : ℕ) := trialSpace (Setting.form accessor) N U
abbrev fuel (N : ℕ) := N.size.size+1
abbrev Runs (N W U : ℕ) := Work dispatch block N W (desk N U) (fixed W (fuel N))

structure Ready (c : Plan N) (a : Setting k N) (S U W : ℕ) : Prop where
  geometry : MainHybridParityCm.Geometry a
  root : ∀ p, p.Prime → p≤N → Boundary dispatch (a.rootKey p) (c.start a p) W
  entry : ∀ inside h j q (s : ZMod q), h+j ≤ N.size.size+5 → q.Prime → q.size≤3*N.size+1 →
    Boundary dispatch (a.childKey inside h j q s) (choose c a inside s h j) W
  top : ∀ p, p.Prime → p≤N → Trial.Ok (Setting.form accessor) (a.ctx false N.size.size (routes (c.tag p)))
    (c.first a p) (Setting.span N S)
  normal : ∀ h j q (s : ZMod q), h+j ≤ N.size.size+5 → q.Prime → q.size≤3*N.size+1 →
    Trial.Ok (Setting.form accessor) (a.ctx true h j) (c.later a q s h j) (Setting.span N S)
  floor : ∀ h j q (s : ZMod q), h+j ≤ N.size.size+5 → q.Prime → q.size≤3*N.size+1 →
    Trial.Ok (Setting.form accessor) (floorContext a s h j) (request c a s h j) U
  stopFits : ∀ h j q (s : ZMod q), h+j ≤ N.size.size+5 → q.Prime → q.size≤3*N.size+1 →
    ∀ p (t : ZMod p), p.Prime → p.size≤3*N.size+1 → width (childRequest (floorContext a s h j) p t)≤W
  chargeFits : 20 ≤ W
  regularDesk : Setting.space accessor ScreenReport.exponent N S ≤ desk N U

def charge (N S W : ℕ) (ctx : T) (r : BitYSource.Rank.Request N) (b : RetimedMainCallbackCm.Limits) (child : ℕ) :=
  bill (fixed W (fuel N)) (overhead (Trial.request ctx r) false + rawFee accessor N S r)
    (algFee accessor N S r) child b.raw b.alg b.cand r.params.room

structure Paid (c : Plan N) (a : Setting k N) (S U W : ℕ) (cost : ℕ → ℕ → ℕ) (top : ℕ) : Prop where
  stop : ∀ h j, fixed W (fuel N) ≤ cost h j
  carry : ∀ h j, cost h (j+1) ≤ cost (h+1) j
  inner : ∀ h j p (s : ZMod p), p.Prime → p.size ≤ 3*N.size+1 →
    charge N S W (a.ctx true h (j+1)) (c.later a p s h (j+1)) (c.cut (j+1)).limits (cost h (j+1)) ≤ cost (h+1) j
  floor : ∀ h j p (s : ZMod p), p.Prime → p.size ≤ 3*N.size+1 →
    fare c a s h (j+1) U W (fuel N) ≤ cost (h+1) j
  root : ∀ p, p.Prime → p≤N →
    charge N S W (a.ctx false N.size.size (routes (c.tag p))) (c.first a p) (c.root (c.tag p))
      (cost N.size.size (routes (c.tag p))) ≤ top

variable {cost : ℕ → ℕ → ℕ} {top : ℕ}

@[expose] def Promise (c : Plan N) (a : Setting k N) (U W : ℕ) (cost : ℕ → ℕ → ℕ) (h j : ℕ) : Prop :=
  ∀ p (s : ZMod p), p.Prime → p.size ≤ 3*N.size+1 → ∀ key,
    Boundary dispatch key (skip c a s h j) W → Runs N W U h key (descend c a h j p s) (cost h j)

private theorem child (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    {h j : ℕ} (fit : h+j ≤ N.size.size+5) (ih : Promise c a U W cost h j) (inside : Bool)
    (p : ℕ) (s : ZMod p) (prime : p.Prime) (small : p.size≤3*N.size+1) :
    Runs N W U h (a.childKey inside h j p s) (branch c a inside h j p s) (cost h j) := by
  have go := ready.entry inside h j p s fit prime small
  unfold branch
  unfold MainResidentFloorDispatchCm.choose at go
  by_cases low : p≤2^c.schedule.terminal
  · rw [ite_eq_left low] at go ⊢
    cases inside
    · exact (Work.empty go).extend (Nat.zero_le _) (paid.stop _ _)
    · exact (Work.fail go).extend (Nat.zero_le _) (paid.stop _ _)
  rw [ite_eq_right low] at go ⊢
  by_cases high : p≤2^c.schedule.maxLabel
  · rw [ite_eq_left high] at go ⊢
    exact ih _ _ prime small _ go
  · rw [ite_eq_right high] at go ⊢
    exact (Work.fail go).extend (Nat.zero_le _) (paid.stop _ _)

private theorem normal_ticket {r : BitYSource.Rank.Request N} {l : Bool} {h j : ℕ}
    (ready : Ready c a S U W) (ok : Trial.Ok (Setting.form accessor) (a.ctx l h j) r (Setting.span N S)) :
    Ticket block (a.ctx l h j) r l (a.once l r)
      (overhead (Trial.request (a.ctx l h j) r) false + rawFee accessor N S r)
      (algFee accessor N S r) (desk N U) := by
  have mark : isMarked (Trial.request (a.ctx l h j) r).left.left.right = false := rfl
  intro bits tail z hit
  exact MainFloorHybridTrialCm.from_private mark (a.ticket ScreenReport.all_exec ok) le_rfl le_rfl ready.regularDesk hit

private theorem descend_work (ready : Ready c a S U W) (paid : Paid c a S U W cost top)
    (h j : ℕ) (fit : h+j ≤ N.size.size+5) : Promise c a U W cost h j := by
  induction h generalizing j with
  | zero =>
    intro p s prime small key go
    rw [descend]
    exact (Work.fail go).extend le_rfl (paid.stop _ _)
  | succ h ih =>
    intro p s prime small key go
    have nextFit : h+(j+1) ≤ N.size.size+5 := by omega
    have previous := ih (j+1) nextFit
    rw [MainResidentFloorDispatchCm.skip] at go
    rw [MainHybridReaderCm.descend_step]
    by_cases range : p ≤ 2^(c.level (j+1)).bits
    · rw [ite_eq_left range] at go ⊢
      by_cases carry : p ≤ 2^(c.level (j+1)).frame.cut
      · rw [ite_eq_left carry] at go ⊢
        exact (previous p s prime small key go).extend (Nat.le_succ h) (paid.carry _ _)
      · rw [ite_eq_right carry] at go ⊢
        by_cases floor : (c.cut (j+1)).next = c.schedule.terminal
        · rw [MainResidentFloorDispatchCm.stage,ite_eq_left floor] at go
          rw [ite_eq_left floor]
          have box : 16 ≤ (request c a s h (j+1)).s.M*(request c a s h (j+1)).s.V :=
            ready.geometry.height.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
          have worked := MainResidentFloorWorkCm.work c a s h (j+1) U W (fuel N) key prime.pos
            ready.geometry.Q ready.geometry.r box (ready.floor h (j+1) p s nextFit prime small)
            go (ready.stopFits h (j+1) p s nextFit prime small) ready.chargeFits
          exact worked.extend (Nat.succ_le_succ (Nat.zero_le _)) (paid.floor h j p s prime small)
        · rw [MainResidentFloorDispatchCm.stage,ite_eq_right floor] at go
          rw [ite_eq_right floor]
          let r := withChild (c.later a p s h (j+1)) (branch c a true h (j+1))
          let b := (c.cut (j+1)).limits
          have changed : Boundary dispatch key (.frame (a.ctx true h (j+1)) r b.raw b.alg b.cand) W := go
          have ok : Trial.Ok (Setting.form accessor) (a.ctx true h (j+1)) r (Setting.span N S) :=
            ready.normal h (j+1) p s nextFit prime small
          have served := Work.serve (h:=h) ok.2.2.2.2 changed (normal_ticket ready ok)
            (child ready paid nextFit previous true)
          exact served.extend le_rfl (paid.inner h j p s prime small)
    · rw [ite_eq_right range] at go ⊢
      exact (Work.fail go).extend (Nat.zero_le _) (paid.stop _ _)

theorem root_work (ready : Ready c a S U W) (paid : Paid c a S U W cost top) {p : ℕ}
    (prime : p.Prime) (small : p≤N) : Runs N W U (fuel N) (a.rootKey p) (source c a p) top := by
  have fit := Nat.add_le_add_left (RetimedMainWidthCm.route_bound (c.tag p)) N.size.size
  let r := withChild (c.first a p) (branch c a false N.size.size (routes (c.tag p)))
  let b := c.root (c.tag p)
  have boundary : Boundary dispatch (a.rootKey p) (.frame (a.ctx false N.size.size (routes (c.tag p))) r b.raw b.alg b.cand) W :=
    ready.root p prime small
  have ok : Trial.Ok (Setting.form accessor) (a.ctx false N.size.size (routes (c.tag p))) r (Setting.span N S) :=
    ready.top p prime small
  have run := Work.serve (h:=N.size.size) ok.2.2.2.2 boundary (normal_ticket ready ok)
    (child ready paid fit (descend_work ready paid _ _ fit) false)
  exact run.extend le_rfl (paid.root p prime small)

theorem run (ready : Ready c a S U W) (paid : Paid c a S U W cost top) {p : ℕ}
    (prime : p.Prime) (small : p≤N) (size : N.size+1≤W)
    (stack : BitTape.Private.Source.output N (desk N U) (fuel N)≤W) :
    Done engine N W (a.rootKey p) (source c a p) (top+fixed W (fuel N)) := by
  intro bits tail reached hit
  exact (BitTape.Private.Source.realize dispatch block).choose_spec size stack (root_work ready paid prime small) hit

end MainHybridRunCm

#print axioms MainHybridRunCm.run
