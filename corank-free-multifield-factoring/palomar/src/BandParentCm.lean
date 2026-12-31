module

public import BandScreenCm
public import BitYArithmeticDiv
import all BitYArithmeticDiv

public section

/-! Check divisibility and divide out a marked parent before screening.
An invalid parent leaves the screen inactive. -/
noncomputable section
namespace BandParentCm

open BitTape BitXCode BitYCost
open BitYArithmetic (divCost div_counted)
open BitYPre (eq_apply lt_apply and_apply mod_apply)
open FifthPrintedGateWiring (Report)
open TreeIO (state)

structure Job where
  raw : BandScreenCm.Request
  parent : ℕ

@[expose] noncomputable def Job.input (j : Job) : T := .pair (num j.parent) j.raw.input

@[expose] noncomputable def Job.quotient (j : Job) : BandScreenCm.Request :=
  { j.raw with cofactor := j.raw.cofactor / j.parent }

@[expose] noncomputable def Job.valid (j : Job) : Bool := decide (0 < j.parent) && decide (j.raw.cofactor % j.parent = 0)

theorem Job.valid_iff (j : Job) : j.valid = true ↔ 0 < j.parent ∧ j.parent ∣ j.raw.cofactor := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]

@[expose] noncomputable def Job.ready (j : Job) : T := if j.valid then j.quotient.input else .nil

private noncomputable def normCode := T.arg.snd.snd.snd.snd.snd
private noncomputable def parentCode := T.arg.fst
private noncomputable def parentPositive := T.app (.app ltCode (.literal (num 0))) parentCode
private noncomputable def divisible :=
  T.app (.app eqCode (.app (.app modCode normCode) parentCode)) (.literal (num 0))
private noncomputable def quotientCode := T.app (.app divCode normCode) parentCode

private noncomputable def openBody : T :=
  let data := T.arg.snd
  let job := T.mk data.fst (.mk data.snd.fst (.mk data.snd.snd.fst (.mk data.snd.snd.snd.fst quotientCode)))
  .branch (.app (.app YPrograms.code.Bool.and parentPositive) divisible)
    (.literal (.pair .nil (.bit false))) (.mk job (.literal (.bit true)))

noncomputable def openProgram : T := .pair openBody .nil

@[expose] noncomputable def Job.parseCost (j : Job) : ℕ :=
  2 * divCost j.raw.cofactor j.parent + 400

private theorem open_run (j : Job) :
    Call openProgram j.input (.pair j.ready (.bit j.valid)) j.parseCost := by
  apply Call.body
  let ρ := TreeIO.frame openBody j.input .nil
  have a : Within .arg ρ j.input 2 := Within.arg
  have p : Within parentCode ρ (num j.parent) 3 := a.left
  have n : Within normCode ρ (num j.raw.cofactor) 7 := a.right.right.right.right.right
  have positive := lt_apply (Within.literal (y := num 0)) p
  have rem := mod_apply n p
  have exactParent := eq_apply rem (Within.literal (y := num 0))
  have gate := and_apply positive exactParent
  change Within _ _ (.bit j.valid) _ at gate
  cases valid : j.valid
  · rw [valid] at gate
    simp only [Job.ready, valid, reduceCtorEq, ite_false]
    exact (gate.no Within.literal).mono (by unfold Job.parseCost; simp; omega)
  · rw [valid] at gate
    simp only [Job.ready, valid, ite_true]
    have pExact : BitXHeap.Tree.Counted parentCode ρ (num j.parent) 3 := .fst (.fst .env)
    have nExact : BitXHeap.Tree.Counted normCode ρ (num j.raw.cofactor) 7 :=
      .snd (.snd (.snd (.snd (.snd (.fst .env)))))
    have divided := div_counted nExact pExact
    have openJob := a.right.left.mk
      (a.right.right.left.mk (a.right.right.right.left.mk (a.right.right.right.right.left.mk divided)))
    exact (gate.yes (openJob.mk Within.literal)).mono (by unfold Job.parseCost; simp; omega)

noncomputable def parse := TreeIO.body openProgram

theorem parse_run (j : Job) :
    parse.Exec (state j.input true) (state j.ready j.valid)
      (TreeIO.bill openProgram j.input j.ready j.valid j.parseCost) :=
  TreeIO.one (open_run j)

noncomputable def block := parse.draw.seq (BandScreenCm.block.again .second)

theorem reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (j : Job)
    (valid : j.valid = true) {w tail : List Bool} {report : Report}
    (read : BitYSource.read rh grh j.raw.fast j.raw.N j.raw.base j.raw.cutoff j.quotient.cofactor w =
      some (report, tail)) :
    ∃ used, w = used ++ tail ∧
      block.Exec (state j.input true) (state (BandScreenCm.result j.quotient report) false) used
        (TreeIO.bill openProgram j.input j.ready true j.parseCost + 1 +
          (BandScreenCm.price j.quotient report + 2 + 1)) := by
  obtain ⟨used, eq, reach⟩ := BandScreenCm.reached rh grh j.quotient read
  have prep := (parse_run j).draw
  simp only [Job.ready, valid, ite_true] at prep
  refine ⟨used, eq, ?_⟩
  simpa only [List.nil_append, block, Job.ready, valid, ite_true] using prep.seq (Suspend.once reach)

theorem malformed (j : Job) (invalid : j.valid = false) :
    block.Exec (state j.input true) (state .nil false) []
      (TreeIO.bill openProgram j.input j.ready false j.parseCost + 1 + 1) := by
  have prep := (parse_run j).draw
  simp only [Job.ready, invalid, reduceCtorEq, ite_false] at prep
  simpa only [block, Job.ready, invalid, reduceCtorEq, ite_false, List.nil_append] using
    prep.seq (Suspend.bypass (P := BandScreenCm.block) (y := .nil))

theorem marked_hit (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (j : Job) (report : Report) (valid : j.valid = true)
    (accepted : BitPrivatePointInput.acceptTest j.raw.cutoff j.quotient.cofactor report.factors = true) :
    ScalarPopulations.hit j.raw.cutoff j.parent j.raw.cofactor := by
  exact ⟨((j.valid_iff).mp valid).2, FifthPrintedGateWiring.acceptsSmooth
    ((BitPrivatePointInput.accept_test rh grh _ _ _).mp accepted)⟩

end BandParentCm

#print axioms BandParentCm.parse_run
#print axioms BandParentCm.reached
#print axioms BandParentCm.malformed
#print axioms BandParentCm.marked_hit
