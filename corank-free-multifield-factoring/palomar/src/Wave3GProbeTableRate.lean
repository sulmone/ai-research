/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SharedProbeTablesCm
public import Wave3GProbeVisitRate

@[expose] public section

noncomputable section

namespace Wave3GProbeTableRate

open BitYBackend (Cost Rate)
open scoped Classical

/-- Coefficient and metadata lookup are charged on the arbitrary-size
resident family. Positional lookup has only the slot rate. -/
theorem table_visit_rate {X : ℕ → Type} {η : ℝ} {n m B K : Cost X}
    (degree : Rate 0 n) (slots : Rate η m) (coeffWidth : Rate 0 B) (coeffLookup : Rate 0 K) :
    Rate η (fun N x => SharedProbeTablesCm.visit N (n N x) (m N x) (B N x) (K N x)) := by
  have cn (u : ℕ) := Rate.c (X:=X) u
  have access := slots.right (((cn 15).left slots.size).add (cn 30))
  have input := (Rate.bits (X:=X)).add (cn 2)
  have width : Rate 0 (fun N (_ : X N) => (LateUniformProbeFamily.width N).size) := by
    have r := ((cn 2).left (Rate.bits (X:=X))).add (cn 1)
    exact r.mono (Filter.Eventually.of_forall (fun N _=>by
      change (2^(2*N.size)).size≤_
      rw [Nat.size_pow]))
  have metaRate := (((((Rate.bits (X:=X)).add degree).add width).add coeffWidth).add coeffLookup).add (cn 2)
  exact ((access.add ((input.pow (BitYSeed.exp BitYFamily.widthFast)).widen slots.sign)).add
    ((metaRate.pow BitYMetadata.exponent).widen slots.sign)).add ((cn 150).widen slots.sign)

end Wave3GProbeTableRate

#print axioms Wave3GProbeTableRate.table_visit_rate
