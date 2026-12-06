-- SPDX-License-Identifier: Apache-2.0
/-
Copyright (c) 2026 Diana Sulmone. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Axiom check for the composition modules: every top-level theorem must depend
only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/
module

public import EllipticCoverage.Composition.Coverage
public import EllipticCoverage.Composition.PaperComposition

@[expose] public section

#print axioms EllipticCoverage.Composition.sumset_card_ge_of_collision_pairs
#print axioms EllipticCoverage.Composition.cs_coverage
#print axioms EllipticCoverage.Composition.energy_pos
#print axioms EllipticCoverage.Composition.card_mF_le_choose
#print axioms EllipticCoverage.Composition.card_mF_ge_choose_sub_collisions
#print axioms EllipticCoverage.Composition.coverage_lower_bound_finite
#print axioms EllipticCoverage.Composition.sixteen_pow_le_log_pow
#print axioms EllipticCoverage.Composition.m_log_m_le
#print axioms EllipticCoverage.Composition.coverage_lower_main_finite
#print axioms EllipticCoverage.Composition.coverage_upper_obstruction
#print axioms EllipticCoverage.Composition.factorial_two_sided_finite
#print axioms EllipticCoverage.Composition.union_bad_fraction_le
#print axioms EllipticCoverage.Composition.good_fraction_of_union
#print axioms EllipticCoverage.Composition.block_fractions_to_density_one
#print axioms EllipticCoverage.Composition.mem_biInter_finset
#print axioms EllipticCoverage.Composition.diagonalized_finite_intersections
