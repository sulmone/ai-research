module

public import Main
public import GrhBridge436
public import PaperTheorem
public import ChallengeShapeAudit
public import UnconditionalChallenge
import all Main
import all GrhBridge436
import all PaperTheorem
import all ChallengeShapeAudit
import all UnconditionalChallenge

@[expose] public section

theorem matches_challenge_shape :
    UnconditionalChallenge.CoppersmithGoal = ChallengeShapeAudit.CoppersmithGoal := rfl

theorem close_unconditional
    (cond : RiemannHypothesis → PaperTheorem.PrimitiveDirichletGRH →
      ChallengeShapeAudit.CoppersmithGoal) : ChallengeShapeAudit.CoppersmithGoal :=
  cond Main.riemannHypothesis GrhBridge436.primitiveDirichletGRH

#print axioms close_unconditional
