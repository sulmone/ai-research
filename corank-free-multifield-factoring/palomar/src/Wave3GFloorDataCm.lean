/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GConcreteGoldenMasterCloseFinalNeonTopCm

@[expose] public section

/-! Phase B subdivided floor data for the oversampled Wide-first production floor,
discharged by `Wave3GConcreteGoldenMasterCloseFinalNeonTopCm.subdivided_ideal_floor_data`. -/
noncomputable section
namespace Wave3GFloorDataCm

set_option autoImplicit false

theorem subdivided_floor_data
    (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    Wave3GConcreteGoldenStage34InstCloseCm.SubdividedGoldenIdealFloorData rh grh :=
  Wave3GConcreteGoldenMasterCloseFinalNeonTopCm.subdivided_ideal_floor_data rh grh

end Wave3GFloorDataCm

#print axioms Wave3GFloorDataCm.subdivided_floor_data
