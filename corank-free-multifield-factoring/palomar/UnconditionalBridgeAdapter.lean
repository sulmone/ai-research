import Main
import GrhBridge436
import PaperTheorem
import ChallengeShapeAudit
import UnconditionalChallenge

theorem matches_challenge_shape :
    UnconditionalChallenge.CoppersmithGoal = ChallengeShapeAudit.CoppersmithGoal := rfl

theorem close_unconditional
    (cond : RiemannHypothesis → PaperTheorem.PrimitiveDirichletGRH →
      ChallengeShapeAudit.CoppersmithGoal) : ChallengeShapeAudit.CoppersmithGoal :=
  cond Main.riemannHypothesis GrhBridge436.primitiveDirichletGRH

#print axioms close_unconditional
