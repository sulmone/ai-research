-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Axiom audit for `EllipticCoverage.FinalTheorems`.
Each `#print axioms` must list strictly `[propext, Classical.choice, Quot.sound]`.
-/
module

public import EllipticCoverage.FinalTheorems

@[expose] public section

#print axioms EllipticCoverage.Final.theorem_1_1_elliptic_interval_coverage
#print axioms EllipticCoverage.Final.theorem_1_2_factorial_diameter
#print axioms EllipticCoverage.Final.theorem_1_3_obstruction_threshold
#print axioms EllipticCoverage.Final.theorem_1_4_lambert_w_threshold
#print axioms EllipticCoverage.Final.theorem_1_5_size_chebyshev
#print axioms EllipticCoverage.Final.theorem_1_5_bucket_variance_mean
#print axioms EllipticCoverage.Final.theorem_1_6_hasse
#print axioms EllipticCoverage.Final.theorem_1_7_dyadic_energy
#print axioms EllipticCoverage.Final.theorem_1_8_nonpaired_collisions
#print axioms EllipticCoverage.Final.theorem_1_9_prime_density_one
