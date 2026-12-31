module

public import BitTapeScreenReport
public import BitTapeTrialPoint
public import ScalarPopulations
import all BitTapeScreenReport
import all BitTapeTrialPoint
import all ScalarPopulations

public section

/-! Brown's physical report verifier with the cutoff on the input tape.
Keep the factors and record whether they certify the entire cofactor. -/
noncomputable section
namespace BandScreenCm

open BitTape BitXCode BitYCost
open BitPrivatePointInput (acceptTest)
open FifthPrintedGateWiring (Report acceptsSmooth)
open TreeIO (state)

structure Request where
  fast : Bool
  N : ℕ
  base : ℕ
  cutoff : ℕ
  cofactor : ℕ

@[expose] def Request.input (r : Request) :=
  ScreenReport.input r.fast r.N r.base r.cutoff r.cofactor

@[expose] def result (r : Request) (report : Report) :=
  T.pair (.bit (acceptTest r.cutoff r.cofactor report.factors)) (ScreenReport.output report)

private def prepare : T := .pair (.mk .arg (.literal (.bit true))) .nil

private def checkBody : T :=
  .mk (BitYSource.Point.select BitYFlagAccept.code T.arg.snd.snd.snd.snd.fst T.arg.snd.snd.snd.snd.snd T.arg.fst)
    T.arg.fst

private def commit : T := .pair (.mk checkBody (.literal (.bit false))) .nil

def block := Suspend.step prepare commit ScreenReport.block

private theorem prepare_run (r : Request) :
    Call prepare r.input (.pair r.input (.bit true)) 4 :=
  Call.body (Within.mk Within.arg Within.literal)

private theorem commit_run (r : Request) (report : Report)
    (valid : BitYSource.Point.proper r.N report) :
    Call commit (.pair (ScreenReport.output report) r.input) (.pair (result r report) (.bit false))
      (BitYFlagAccept.limit (3 * r.N.size + 1) + 40) := by
  apply Call.body
  have a : Within .arg (TreeIO.frame (.mk checkBody (.literal (.bit false)))
      (.pair (ScreenReport.output report) r.input) .nil) (.pair (ScreenReport.output report) r.input) 2 :=
    Within.arg
  have check := BitYFlagAccept.measured valid.1 (BitYPrivate.factors_repr report.factors)
    a.right.right.right.right.left a.right.right.right.right.right a.left.left
  exact ((check.mk a.left).mk Within.literal).mono (by omega)

def price (r : Request) (report : Report) :=
  Suspend.roundFee prepare commit r.input r.input (ScreenReport.output report) (result r report)
    true false 4 (BitYFlagAccept.limit (3 * r.N.size + 1) + 40)
      (ScreenReport.cost ScreenReport.exponent r.fast r.N r.base r.cutoff r.cofactor)

theorem reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (r : Request)
    {w tail : List Bool} {report : Report}
    (read : BitYSource.read rh grh r.fast r.N r.base r.cutoff r.cofactor w = some (report, tail)) :
    ∃ used, w = used ++ tail ∧
      block.Exec (state r.input true) (state (result r report) false) used (price r report) := by
  obtain ⟨used, eq, run⟩ := ScreenReport.all_exec rh grh r.fast r.N r.base r.cutoff r.cofactor read
  have valid := BitYSource.Point.report_ok rh grh r.fast r.N r.base r.cutoff r.cofactor report w tail read
  exact ⟨used, eq, Suspend.go (prepare_run r) run (commit_run r report valid)⟩

theorem certified_cofactor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (r : Request) (report : Report)
    (accepted : acceptTest r.cutoff r.cofactor report.factors = true) :
    ScalarPopulations.ordinary r.cutoff r.cofactor = 1 := by
  have h := acceptsSmooth ((BitPrivatePointInput.accept_test rh grh _ _ _).mp accepted)
  simp only [ScalarPopulations.ordinary, ite_eq_left h]

/-- The upper scan certifies the rational quotient by the marked prime
and the full algebraic norm at separate cutoffs. -/
theorem source_accepts (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rational algebraic : Request) (rat alg : Report) (marked norm : ℕ)
    (parent : 0 < marked) (full : norm = marked * rational.cofactor)
    (ratPass : acceptTest rational.cutoff rational.cofactor rat.factors = true)
    (algPass : acceptTest algebraic.cutoff algebraic.cofactor alg.factors = true) :
    ScalarPopulations.hit rational.cutoff marked norm ∧
      ScalarPopulations.ordinary algebraic.cutoff algebraic.cofactor = 1 := by
  have cofactor := acceptsSmooth ((BitPrivatePointInput.accept_test rh grh _ _ _).mp ratPass)
  refine ⟨⟨⟨rational.cofactor, full⟩, ?_⟩, certified_cofactor rh grh algebraic alg algPass⟩
  rw [full, Nat.mul_div_cancel_left _ parent]
  exact cofactor

/-- The lower scan uses the selected modular root and certifies the
entire algebraic quotient by its marked prime. -/
theorem anchor_accepts (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (rational algebraic : Request) (rat alg : Report) (marked norm : ℕ)
    (root : Prop) (selected : root) (parent : 0 < marked) (full : norm = marked * algebraic.cofactor)
    (ratPass : acceptTest rational.cutoff rational.cofactor rat.factors = true)
    (algPass : acceptTest algebraic.cutoff algebraic.cofactor alg.factors = true) :
    ScalarPopulations.ordinary rational.cutoff rational.cofactor = 1 ∧
      (root ∧ ScalarPopulations.hit algebraic.cutoff marked norm) := by
  have cofactor := acceptsSmooth ((BitPrivatePointInput.accept_test rh grh _ _ _).mp algPass)
  refine ⟨certified_cofactor rh grh rational rat ratPass, selected, ⟨algebraic.cofactor, full⟩, ?_⟩
  rw [full, Nat.mul_div_cancel_left _ parent]
  exact cofactor

end BandScreenCm

#print axioms BandScreenCm.reached
#print axioms BandScreenCm.source_accepts
#print axioms BandScreenCm.anchor_accepts
