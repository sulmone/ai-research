module

public import WideReachedFrameQuotaCm
public import RelaxedReturnedColumnsCm
public import ReachedAuxiliaryFrame
public import Batteries.Tactic.OpenPrivate
import all RelaxedReturnedColumnsCm
import all ReachedAuxiliaryFrame
import all RelaxedTerminalReaderCm

@[expose] public section

/-! The wide reader uses its exact strip rank and separate report
cutoffs. Reindex the physical padded ranks to the finite transaction
tape at the same resident field, preserving its actual child law. -/
noncomputable section
namespace WideReachedTrialLawCm

open Finset
open FifthIncoming (fieldPrimes offsets)
open FairStoppedSuffix FairStoppedSuffix.Reader FairCursorLaw
open ReachedProductMeanDraft (avg avg_const avg_prod avg_equiv)
open FifthOwnRawSearch (rankSpace ranks)
open FifthChildRationalPopulation (rawBox)
open MainInternalChildLoop (Outcome Tape ordered)
open MainInternalRequestLoop (Word)
open FifthRecursiveSourceTransaction (Result)
open FifthPrintedGateWiring (Report rawChecks reject)
open AuxiliaryExecutedFrame (Mode dispatchChild)
open AuxiliaryExecutedArguments (rational algebraic)
open AuxiliaryExecutedGatePrice (Coins report)
open RoutedSourceTransaction (Code RankBlock)
open RelaxedDispatchCm (Mount)
open BitAuxiliaryNumberSchedule (Frame)
open BitTape.Trial (got)
open BitTape.Trial.Auxiliary (inside task)
open BitYPublic.Floor.Rank (decoded chosen)
open RelaxedTerminalReaderCm (onceReader)
open private rankReader pointReader childrenReader from RelaxedTerminalReaderCm
open private arguments from RelaxedReturnedColumnsCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6500000

variable {N : ℕ} {C : Type}

def domain (c : Mount N) (R : Frame) (m : Mode) :=
  m.domain c.field.S.height R.width c.field.Q c.field.r

def code (c : Mount N) (R : Frame) (m : Mode) (book : ∀ q : ℕ, ZMod q → C → Outcome N Word) :
    Code N m.prime c.rational R.child (domain c R m) (rational m.tag c.field.Q c.field.r)
      (algebraic m.parent c.field.F) Unit (Coins N c.rational) (Coins N R.child) (Tape C (N.size+1)) where
  rational _ v := report N c.rational (rational m.tag c.field.Q c.field.r v)
  algebraic _ v _ := report N R.child (algebraic m.parent c.field.F v)
  resume _ _ := ()
  cont _ v _ _ alg bits := MainInternalChildLoop.run (dispatchChild book v) (N.size+1)
    (ordered c.field.S.base c.field.bad alg.factors) bits ()

theorem once (c : Mount N) (R : Frame) (m : Mode) (rows : List Frame)
    (positive : 0 < m.prime) (hq : c.field.Q ∈ fieldPrimes c.field.S.height)
    (hr : c.field.r ∈ offsets c.field.S.height) (box : 16 ≤ c.field.S.height * R.width)
    [Fintype C] [Nonempty C]
    (child : ∀ q : ℕ, ZMod q → Reader (Outcome N Word)) (book : ∀ q : ℕ, ZMod q → C → Outcome N Word)
    (childLaw : ∀ q s (pay : Outcome N Word → ℝ), (child q s).mean pay = avg (fun t => pay (book q s t)))
    (pay : Result N Unit → ℝ) :
    (onceReader (c.job R m rows) m c.field.rh c.field.grh child).mean pay =
      avg (fun t : RankBlock (domain c R m) (Coins N c.rational) (Coins N R.child) (Tape C (N.size+1)) =>
        pay (RoutedSourceTransaction.trial (code c R m book) () t)) := by
  let r := c.job R m rows
  let s := LateAuxiliaryFloorRank.residue c.field.Q c.field.r m
  let D := domain c R m
  let S := code c R m book
  let B := Coins N c.rational × (Coins N R.child × Tape C (N.size+1))
  let population : Nonempty (Tape C (N.size+1)) := MainInternalRecursiveExecution.tapeNonempty C _
  have eq : D = rawBox m.prime c.field.S.height R.width c.field.Q c.field.r s :=
    LateAuxiliaryFloorRank.domain _ _ _ _ _
  have count : ReachedStripDigit.population r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope = D.card :=
    (PhysicalStripRank.fullCount s positive hq hr (PhysicalStripRank.stripFits box)).trans (congrArg Finset.card eq.symm)
  obtain ⟨e, decodedRank⟩ : ∃ e : Equiv.Perm (Fin (rankSpace D.card)),
      ∀ i, ranks D (e i) = PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i.val := by
    rw [eq]
    obtain ⟨e,law,_⟩ := PhysicalStripRankLaw.permutation s positive hq hr (PhysicalStripRank.stripFits box)
    exact ⟨e,law⟩
  let branch := fun i => if got r i then pointReader (task r (inside m) i) c.field.rh c.field.grh child
    else Reader.done ⟨⟨none,false,false,false⟩,(),.failed⟩
  have point (i : Fin (rankSpace D.card)) :
      (branch i.val).mean pay = avg (fun t : B => pay (RoutedSourceTransaction.trial S () (e i,t))) := by
    have actual : (decoded (r.job i.val).p).1 =
        PhysicalStripRank.decode r.s.q r.s.M r.s.V r.s.Q r.s.r r.s.slope i.val := r.decode_eq _
    have decodedEq : ranks (domain c R m) (e i) = (decoded (r.job i.val).p).1 :=
      (decodedRank i).trans actual.symm
    cases found : (decoded (r.job i.val).p).1 with
    | none =>
      simp only [branch,got,found,Option.isSome_none,Bool.false_and,Bool.false_eq_true,ite_false,
        RoutedSourceTransaction.trial,decodedEq,Option.elim,mean,S,code,reject,avg_const]
    | some v =>
      have chosen : (r.job i.val).v = v := by unfold BitYSource.Rank.Job.v BitYPublic.Floor.Rank.chosen; rw [found]; rfl
      let t := task r (inside m) i.val
      have vExact : t.v = v := chosen
      obtain ⟨aExact,bExact⟩ := arguments (c:=c) R m rows i.val
      change t.a = _ at aExact
      change t.b = _ at bExact
      have ratEq : t.a = rational m.tag c.field.Q c.field.r v := aExact.trans (congrArg _ vExact)
      have algEq : t.b = algebraic m.parent c.field.F v := bExact.trans (congrArg _ vExact)
      have terms (a : Report) : childrenReader t child a = ReachedAuxiliaryFrame.childRead c.field.S.base c.field.bad v child a := by
        unfold childrenReader ReachedAuxiliaryFrame.childRead
        rw [BitPrivateChildrenInput.child_list,vExact]
        rfl
      unfold branch got
      rw [found,Option.isSome_some,Bool.true_and]
      simp only [RoutedSourceTransaction.trial,decodedEq,found,Option.elim]
      by_cases raw : rawChecks v
      · have flag : BitPrivatePointInput.rawTest (r.job i.val).v = true := by
          rw [chosen,BitPrivatePointInput.raw_test c.field.rh c.field.grh]
          exact raw
        rw [ite_eq_left flag]
        change (ReachedFloorTrialDraft.pointReader N t.p t.y t.Y t.a t.b t.v
          (ReachedFloorTrialDraft.rational c.field.rh c.field.grh N t.y t.a)
          (ReachedFloorTrialDraft.rational c.field.rh c.field.grh N t.Y t.b) (childrenReader t child)).mean pay = _
        rw [ratEq,algEq,vExact,show childrenReader t child = _ from funext terms]
        exact ReachedFloorTrialDraft.point_mean N m.prime c.rational R.child
          (rational m.tag c.field.Q c.field.r v) (algebraic m.parent c.field.F v) v
          (S.rational () v) (S.algebraic () v (Classical.choice inferInstance))
          (ReachedAuxiliaryFrame.childBook c.field.S.base c.field.bad v book) _ _ _
          (ReachedFloorTrialDraft.rational_mean _ _ _ _ _) (ReachedFloorTrialDraft.rational_mean _ _ _ _ _)
          (fun a φ => ReachedFloorTrialDraft.children_mean (fun q => child q (FifthSourceIncidence.pointSlope q v))
            (fun q b => book q (FifthSourceIncidence.pointSlope q v) b) (fun q => childLaw q _) _ _ φ) pay
      · have flag : BitPrivatePointInput.rawTest (r.job i.val).v = false := by
          rw [chosen,←Bool.not_eq_true,BitPrivatePointInput.raw_test c.field.rh c.field.grh]
          exact raw
        simp [flag,FifthRecursiveSourceTransaction.point,raw,mean,avg_const,S,code,reject]
  change ((rankReader r).bind branch).mean pay = _
  rw [mean_bind,rankReader,count,map_mean,SmallFactorFairBlocks.digit_mean]
  change avg (fun i : Fin (rankSpace D.card) => (branch i.val).mean pay) = _
  simp_rw [point]
  calc
    _ = avg (fun t : RankBlock D (Coins N c.rational) (Coins N R.child) (Tape C (N.size+1)) =>
        pay (RoutedSourceTransaction.trial S () (e t.1,t.2))) := (avg_prod _).symm
    _ = _ := avg_equiv (Equiv.prodCongr e (Equiv.refl B))
      (fun t : Fin (rankSpace D.card) × B => pay (RoutedSourceTransaction.trial S () t))

end WideReachedTrialLawCm

#print axioms WideReachedTrialLawCm.once
