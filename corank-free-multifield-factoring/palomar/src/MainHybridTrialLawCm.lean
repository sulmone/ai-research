/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainHybridFrameDebitCm

@[expose] public section

/-! Reindex the live Main strip rank and both actual report readers
onto the finite transaction book used for the stopped debit. -/
noncomputable section
namespace MainHybridTrialLawCm

open Finset FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open ReachedProductMeanDraft (avg avg_const avg_prod avg_fst avg_equiv)
open BitYSource.Rank (Request)
open BitYSource.Point (Task)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report reject)
open FifthOwnRawSearch (rankSpace ranks)
open FifthChildRationalPopulation (rawBox)
open FifthIncoming (fieldPrimes offsets)
open FifthSourceIncidence (pointSlope)
open MainHybridFrameDebitCm (mark)
open MainHybridFairReaderCm (once rank point report children fastReport)
open RoutedSourceTransaction (Code RankBlock)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 29500
set_option maxHeartbeats 6800000

variable {N : ℕ} {C : Type}

abbrev RatTape (r : Request N) := MainExecutedRationalGate.Tape N r.params.y
abbrev LowTape (r : Request N) := MainExecutedRationalGate.Tape N r.params.Y
abbrev HighTape (r : Request N) := FastEllipticTreeGate.GateTape (N^3) N.size r.params.base r.params.Y N.size
abbrev AlgTape (r : Request N) := LowTape r × HighTape r

def algebraicBook (t : Task N) (coins : MainExecutedRationalGate.Tape N t.Y ×
    FastEllipticTreeGate.GateTape (N^3) N.size t.base t.Y N.size) : Report :=
  if t.live then
    if t.fast then
      if fit : 0<t.b ∧ t.b≤N^3 then
        (FastEllipticTreeGate.report NativeLiteralPrimeTest.test (N^3) N.size t.base t.Y N.size
          t.b fit.1 fit.2 coins.2).report t.Y
      else BitPrivateReportInput.empty t.b t.Y
    else (MainExecutedRationalGate.report N t.Y t.b coins.1).report t.Y
  else BitPrivateReportInput.empty t.b t.Y

theorem report_mean (t : Task N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (pay : Report → ℝ) :
    (report t rh grh).mean pay = avg (fun coins => pay (algebraicBook t coins)) := by
  by_cases live : t.live = true
  · by_cases fast : t.fast = true
    · simp only [report,algebraicBook,ite_eq_left live,ite_eq_left fast]
      by_cases fit : 0<t.b ∧ t.b≤N^3
      · simp only [fastReport,dite_eq_left fit,mean_bind,mean]
        rw [avg_prod (fun (_ : MainExecutedRationalGate.Tape N t.Y)
          (bits : FastEllipticTreeGate.GateTape (N^3) N.size t.base t.Y N.size) =>
            pay ((FastEllipticTreeGate.report NativeLiteralPrimeTest.test (N^3) N.size t.base t.Y N.size
              t.b fit.1 fit.2 bits).report t.Y))]
        rw [avg_const]
        exact ReachedFastGateDraft.combined_mean rh grh _ _ _ _ _ _ _ fit.1 fit.2
          (fun tree => pay (BitPrivateReportInput.emit t.Y tree))
      · simp only [fastReport,dite_eq_right fit,mean,avg_const]
    · simp only [report,algebraicBook,ite_eq_left live,ite_eq_right fast]
      rw [avg_fst (B:=FastEllipticTreeGate.GateTape (N^3) N.size t.base t.Y N.size)
        (fun bits : MainExecutedRationalGate.Tape N t.Y => pay ((MainExecutedRationalGate.report N t.Y t.b bits).report t.Y))]
      exact ReachedFloorTrialDraft.rational_mean rh grh N t.Y t.b pay
  · simp only [report,algebraicBook,ite_eq_right live,mean,avg_const]

def domain (r : Request N) (s : ZMod r.s.q) := rawBox r.s.q r.s.M r.s.V r.s.Q r.s.r s

def code (r : Request N) (s : ZMod r.s.q) (marked : Bool) (book : ∀ q : ℕ, ZMod q → C → Outcome N Word) :
    Code N r.params.p r.params.y r.params.Y (domain r s) (fun v => (r.task marked v).a)
      (fun v => (r.task marked v).b) Unit (RatTape r) (AlgTape r) (Tape C r.params.room) where
  rational _ v bits := (MainExecutedRationalGate.report N r.params.y (r.task marked v).a bits).report r.params.y
  algebraic _ v _ := algebraicBook (r.task marked v)
  resume _ _ := ()
  cont _ v _ _ a bits := MainInternalChildLoop.run (fun (_ : Unit) q t => ((),book q (pointSlope q v) t))
    r.params.room (ordered r.params.base r.params.bad a.factors) bits ()

theorem once_mean (r : Request N) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (marked : Bool)
    (s : ZMod r.s.q) (slope : r.s.slope=s.val) (positive : 0<r.s.q)
    (hq : r.s.Q ∈ fieldPrimes r.s.M) (hr : r.s.r ∈ offsets r.s.M) (box : 16≤r.s.M*r.s.V)
    [Fintype C] [Nonempty C] (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word))
    (book : ∀ q : ℕ, ZMod q → C → Outcome N Word)
    (childLaw : ∀ q s (pay : Outcome N Word → ℝ), (child q s).mean pay = avg (fun t => pay (book q s t)))
    (pay : Result N Unit → ℝ) : (once r rh grh child marked).mean pay =
      avg (fun bits : RankBlock (domain r s) (RatTape r) (AlgTape r) (Tape C r.params.room) =>
        pay (mark marked (RoutedSourceTransaction.trial (code r s marked book) () bits))) := by
  let D := domain r s
  let S := code r s marked book
  let Coin := RatTape r × (AlgTape r × Tape C r.params.room)
  let inhabited := MainInternalRecursiveExecution.tapeNonempty C r.params.room
  have count : ReachedStripDigit.population r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope = D.card := by
    rw [slope]
    exact PhysicalStripRank.fullCount s positive hq hr (PhysicalStripRank.stripFits box)
  obtain ⟨e,decode,_⟩ := PhysicalStripRankLaw.permutation s positive hq hr (PhysicalStripRank.stripFits box)
  let atRank : ℕ → Reader (Result N Unit) := fun i => match PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i with
    | none => Reader.done ⟨reject,(),.failed⟩
    | some v => point (r.task marked v) rh grh child marked
  have each (i : Fin (rankSpace D.card)) : (atRank i.val).mean pay =
      avg (fun b : Coin => pay (mark marked (RoutedSourceTransaction.trial S () (e i,b)))) := by
    have decoded : ranks (domain r s) (e i) = PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i.val := by
      rw [slope]
      exact decode i
    cases hit : PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i.val with
    | none =>
      have same : mark marked (⟨reject,(),.failed⟩ : Result N Unit) = ⟨reject,(),.failed⟩ := by cases marked <;> rfl
      simp only [atRank,hit,mean,RoutedSourceTransaction.trial,decoded,Option.elim,same,S,code,avg_const]
    | some v =>
      simp only [atRank,hit,RoutedSourceTransaction.trial,decoded,Option.elim]
      let t := r.task marked v
      let c (a : Report) (bits : Tape C r.params.room) := (S.cont () v
        (Classical.choice inferInstance) (Classical.choice inferInstance) a bits).2
      have downstream (a : Report) (φ : Outcome N (List Word) → ℝ) :
          (children t child a).mean φ = avg (fun b => φ (c a b)) := by
        unfold children c
        rw [BitPrivateChildrenInput.child_list]
        exact ReachedFloorTrialDraft.children_mean (fun q => child q (pointSlope q v))
          (fun q b => book q (pointSlope q v) b) (fun q => childLaw q (pointSlope q v)) _ _ φ
      let normal := ReachedFloorTrialDraft.pointReader N t.p t.y t.Y t.a t.b t.v
        (ReachedFloorTrialDraft.rational rh grh N t.y t.a) (report t rh grh) (children t child)
      have law :=
        ReachedFloorTrialDraft.point_mean N t.p t.y t.Y t.a t.b t.v (S.rational () v)
          (S.algebraic () v (Classical.choice inferInstance)) c _ _ _
          (ReachedFloorTrialDraft.rational_mean rh grh N t.y t.a) (report_mean t rh grh) downstream
          (fun z => pay (mark marked z))
      have reading : (point t rh grh child marked).mean pay = normal.mean (fun z => pay (mark marked z)) := by
        cases marked
        · rfl
        · exact map_mean normal ReachedInternalLiveDraft.internalize pay
      rw [reading]
      dsimp only [normal]
      rw [law]
      apply congrArg avg
      funext b
      rfl
  change ((rank r).bind atRank).mean pay = _
  rw [mean_bind,rank,count,map_mean,SmallFactorFairBlocks.digit_mean]
  change avg (fun i : Fin (rankSpace D.card) => (atRank i.val).mean pay) = _
  simp_rw [each]
  calc
    _ = avg (fun b : RankBlock D (RatTape r) (AlgTape r) (Tape C r.params.room) =>
        pay (mark marked (RoutedSourceTransaction.trial S () (e b.1,b.2)))) := (avg_prod _).symm
    _ = _ := avg_equiv (Equiv.prodCongr e (Equiv.refl Coin))
      (fun b : Fin (rankSpace D.card) × Coin => pay (mark marked (RoutedSourceTransaction.trial S () b)))

end MainHybridTrialLawCm

#print axioms MainHybridTrialLawCm.once_mean
