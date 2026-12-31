/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridReaderCm
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The live Main callbacks are finite fair readers. Each frame keeps
its actual rank, both charged reports, and the ordered child suffix. -/
noncomputable section
namespace MainHybridFairReaderCm

open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request Region)
open BitYSource.Point (Task)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report reject)
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open SmallFactorStreamedTrials (read_bind read_map)
open MainHybridReaderCm (withChild branch source descend)
open RetimedMainCallbackCm (Plan routes)
open RetimedMainFloorOrdinaryCm (completed)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6200000

variable {N k : ℕ}

def fastReport (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N base target a : ℕ) : Reader Report :=
  if fit : 0<a ∧ a≤N^3 then
    (ReachedFastGateDraft.combinedReader rh grh NativeLiteralPrimeTest.test (N^3) N.size base target
      N.size a fit.1).bind fun t => .done (BitPrivateReportInput.emit target t)
  else .done (BitPrivateReportInput.empty a target)

theorem fast_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (N base target a : ℕ) :
    (fastReport rh grh N base target a).read = BitPrivateReportInput.combined rh grh
      BitCantorBudgetedTrial.execute N base target a := by
  by_cases fit : 0<a ∧ a≤N^3
  · rw [fastReport,dite_eq_left fit]
    exact (BitPrivateReportInput.combined_eq rh grh _ (BitCantorBudgetedTrial.exact_trial rh grh) _ _ _ _ fit).symm
  · simp only [fastReport,BitPrivateReportInput.combined,dite_eq_right fit]; rfl

def report (t : Task N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Reader Report :=
  if t.live then
    if t.fast then fastReport rh grh N t.base t.Y t.b
    else ReachedFloorTrialDraft.rational rh grh N t.Y t.b
  else .done (BitPrivateReportInput.empty t.b t.Y)

private theorem report_eq (t : Task N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    (report t rh grh).read = t.second rh grh := by
  unfold report Task.second
  split
  · cases t.fast
    · rw [ite_eq_right (by decide : false ≠ true)]
      exact (BitPrivateReportInput.rational_eq rh grh _ (BitCantorBudgetedTrial.exact_trial rh grh) _ _ _).symm
    · rw [ite_eq_left rfl]
      exact fast_eq rh grh _ _ _ _
  · rfl

def children (t : Task N) (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (a : Report) :=
  ReachedFloorTrialDraft.childrenReader (fun q => child q (FifthSourceIncidence.pointSlope q t.v))
    t.room (BitPrivateChildrenInput.childList t.base t.bad a.factors)

def point (t : Task N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (marked : Bool) : Reader (Result N Unit) :=
  let r := ReachedFloorTrialDraft.pointReader N t.p t.y t.Y t.a t.b t.v
    (ReachedFloorTrialDraft.rational rh grh N t.y t.a) (report t rh grh) (children t child)
  if marked then mapped r ReachedInternalLiveDraft.internalize else r

theorem point_eq (t : Task N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (marked : Bool)
    (same : ∀ q s, (child q s).read = t.child q s) :
    (point t rh grh child marked).read = t.play rh grh marked := by
  have rational : t.first rh grh = (ReachedFloorTrialDraft.rational rh grh N t.y t.a).read :=
    BitPrivateReportInput.rational_eq rh grh _ (BitCantorBudgetedTrial.exact_trial rh grh) _ _ _
  have childrenEq : t.children = fun a => (children t child a).read := by
    funext a
    unfold Task.children BitPrivateChildrenInput.descend children
    rw [← BitPrivateChildrenInput.children_eq]
    congr 1
    funext q
    exact (same q _).symm
  funext coins
  unfold point Task.play
  rw [rational,←report_eq t rh grh,childrenEq,BitPrivatePointInput.run_eq rh grh]
  cases marked
  · rfl
  · rw [ite_eq_left rfl,read_map,Region.map_true]

def rank (r : Request N) : Reader ℕ :=
  mapped (SmallFactorFairBlocks.digit ((ReachedStripDigit.population r.s.q r.s.M r.s.V r.s.Q r.s.r
    r.s.slope)-1).size) Fin.val

theorem rank_eq (r : Request N) : (rank r).read =
    BitPrivateRankInput.rankInput r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope := by
  rw [rank,BitPrivateRankInput.rankInput,read_map,SmallFactorStreamedTrials.digit_agrees]

def once (r : Request N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (marked : Bool) : Reader (Result N Unit) :=
  (rank r).bind fun i =>
    match PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i with
    | none => .done ⟨reject,(),.failed⟩
    | some v => point (r.task marked v) rh grh child marked

theorem once_eq (r : Request N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (marked : Bool)
    (same : ∀ q s, (child q s).read = r.params.child q s) : (once r rh grh child marked).read = r.trial rh grh marked := by
  unfold once Request.trial BitPrivateRankInput.rankThen
  rw [read_bind,rank_eq]
  congr 1
  funext i
  unfold Request.after
  cases found : PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i with
  | none => rfl
  | some v => exact point_eq (r.task marked v) rh grh child marked same

def frame (r : Request N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (marked : Bool) (raw alg cand : ℕ) :=
  mapped (ReachedFloorCounterDraft.drive (once r rh grh child marked) raw alg cand) Prod.snd

theorem frame_eq (r : Request N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (marked : Bool)
    (same : ∀ q s, (child q s).read = r.params.child q s) (raw alg cand : ℕ) :
    (frame r rh grh child marked raw alg cand).read = BitYSource.Frame.run (r.trial rh grh marked) raw alg cand := by
  unfold frame BitYSource.Frame.run
  rw [read_map,←BitPrivateFrameInput.drive_eq,once_eq r rh grh child marked same]

def inner (c : Plan N) (a : Setting k N) : ℕ → ℕ → (q : ℕ) → ZMod q → Reader (Outcome N Word)
  | 0,_,_,_ => .done .failed
  | h+1,j,q,s =>
    if q ≤ 2^(c.level (j+1)).bits then
      if q ≤ 2^(c.level (j+1)).frame.cut then inner c a h (j+1) q s
      else if (c.cut (j+1)).next = c.schedule.terminal then completed c a s h (j+1)
      else
        let child := fun p u => if p ≤ 2^c.schedule.terminal then .done .failed
          else if p ≤ 2^c.schedule.maxLabel then inner c a h (j+1) p u else .done .failed
        let r := withChild (c.later a q s h (j+1)) (branch c a true h (j+1))
        let b := (c.cut (j+1)).limits
        frame r a.rh a.grh child true b.raw b.alg b.cand
    else .done .failed

def child (c : Plan N) (a : Setting k N) (inside : Bool) (h j q : ℕ) (s : ZMod q) : Reader (Outcome N Word) :=
  if q ≤ 2^c.schedule.terminal then if inside then .done .failed else .done (.row [])
  else if q ≤ 2^c.schedule.maxLabel then inner c a h j q s else .done .failed

theorem inner_eq (c : Plan N) (a : Setting k N) :
    ∀ h j q (s : ZMod q), (inner c a h j q s).read = descend c a h j q s := by
  intro h
  induction h with
  | zero => intros; rfl
  | succ h ih =>
    intro j q s
    rw [inner,MainHybridReaderCm.descend_step]
    by_cases range : q ≤ 2^(c.level (j+1)).bits
    · rw [ite_eq_left range,ite_eq_left range]
      by_cases carry : q ≤ 2^(c.level (j+1)).frame.cut
      · rw [ite_eq_left carry,ite_eq_left carry]; exact ih _ _ _
      · rw [ite_eq_right carry,ite_eq_right carry]
        by_cases floor : (c.cut (j+1)).next = c.schedule.terminal
        · rw [ite_eq_left floor,ite_eq_left floor]
        · rw [ite_eq_right floor,ite_eq_right floor]
          apply frame_eq
          intro p u
          change (child c a true h (j+1) p u).read = branch c a true h (j+1) p u
          unfold child branch
          by_cases lo : p ≤ 2^c.schedule.terminal
          · rw [ite_eq_left lo,ite_eq_left lo]; rfl
          · rw [ite_eq_right lo,ite_eq_right lo]
            by_cases hi : p ≤ 2^c.schedule.maxLabel
            · rw [ite_eq_left hi,ite_eq_left hi]; exact ih _ _ _
            · rw [ite_eq_right hi,ite_eq_right hi]; rfl
    · rw [ite_eq_right range,ite_eq_right range]; rfl

theorem child_eq (c : Plan N) (a : Setting k N) (inside : Bool) (h j q : ℕ) (s : ZMod q) :
    (child c a inside h j q s).read = branch c a inside h j q s := by
  unfold child branch
  by_cases lo : q ≤ 2^c.schedule.terminal
  · rw [ite_eq_left lo,ite_eq_left lo]; cases inside <;> rfl
  · rw [ite_eq_right lo,ite_eq_right lo]
    by_cases hi : q ≤ 2^c.schedule.maxLabel
    · rw [ite_eq_left hi,ite_eq_left hi]; exact inner_eq c a _ _ _ _
    · rw [ite_eq_right hi,ite_eq_right hi]; rfl

def root (c : Plan N) (a : Setting k N) (p : ℕ) : Reader (Outcome N Word) :=
  let child := child c a false N.size.size (routes (c.tag p))
  let r := withChild (c.first a p) (branch c a false N.size.size (routes (c.tag p)))
  let b := c.root (c.tag p)
  frame r a.rh a.grh child false b.raw b.alg b.cand

theorem root_eq (c : Plan N) (a : Setting k N) (p : ℕ) : (root c a p).read = source c a p :=
  frame_eq _ _ _ _ false (child_eq c a false N.size.size (routes (c.tag p))) _ _ _

end MainHybridFairReaderCm

#print axioms MainHybridFairReaderCm.root_eq
