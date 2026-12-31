/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OriginalMainCalibration
import all OriginalMainCalibration

@[expose] public section

noncomputable section
namespace Wave3GMainRetimedIdealPair
open Real IntegerInputScales FifthOwnRationalPopulation

/-- Deterministic saddle and reference requirements at one routed
physical axis. Each cropped node lies in the same original level. -/
structure AxisBounds (N e e' : ℕ) (X : ℝ) : Prop where
  outer : ∀ p : ℕ,0 < p → p ≤ 2^e →
    rootScale N ≤ 10*FixedContentBand.index e' ⌊X⌋₊ p ∧
      FixedContentBand.index e' ⌊X⌋₊ p ≤ 3*rootScale N
  cropped : ∀ z p : ℕ,0 < p → p ≤ 2^e →
    X/(2*(((2^e':ℕ):ℝ)^(256:ℝ))) ≤ (z:ℝ) → (z:ℝ) ≤ X →
    0 < z ∧ p ≤ z ∧ rootScale N ≤ 10*FixedContentBand.index e' z p ∧
      FixedContentBand.index e' z p ≤ 3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N) ≤ FixedContentBand.dens e' z p

end Wave3GMainRetimedIdealPair
