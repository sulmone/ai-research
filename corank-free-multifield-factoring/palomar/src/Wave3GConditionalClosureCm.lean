/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GFloorDataCm
public import Wave3GConcreteGoldenMasterCloseFinalNeonTopCm

@[expose] public section

/-! Phase B closure: end-to-end conditional Coppersmith theorem
(`RiemannHypothesis -> PaperTheorem.PrimitiveDirichletGRH -> ChallengeShapeAudit.CoppersmithGoal`). -/
noncomputable section
namespace Wave3GConditionalClosureCm

set_option autoImplicit false

theorem completeFactorisation_coppersmith_conditional :
    RiemannHypothesis → PaperTheorem.PrimitiveDirichletGRH → ChallengeShapeAudit.CoppersmithGoal :=
  Wave3GConcreteGoldenMasterCloseFinalNeonTopCm.completeFactorisation_coppersmith_conditional

end Wave3GConditionalClosureCm

#print axioms Wave3GConditionalClosureCm.completeFactorisation_coppersmith_conditional
