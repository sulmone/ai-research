import GrhConsequences

/-! `#print axioms` for every main declaration of the core library.
Run from the package root: `lake env lean scripts/Axioms.lean`.
Expected: every line lists a subset of `[propext, Classical.choice, Quot.sound]`. -/

-- Shared analytic interface
#print axioms CharSum.psi1_eq_psi1_one
#print axioms CharSum.sq_le_of_trivial_on_primes
-- Primitive roots
#print axioms PrimRoot.orderOf_prod_witnesses_of_factorization
#print axioms PrimRoot.orderOf_prod_witnesses
#print axioms PrimRoot.orderOf_prod_witnesses_zmod
#print axioms PrimRoot.isPrimitiveRoot_prod_witnesses_zmod
#print axioms PrimRoot.factorize_eq
#print axioms PrimRoot.factorize_prod
#print axioms PrimRoot.factorize_prime
#print axioms PrimRoot.oracleCalls_length_le
#print axioms PrimRoot.oracleCalls_le
#print axioms PrimRoot.factorFuel_eq_map_oracleCalls
#print axioms PrimRoot.factorize_eq_map_oracleCalls
#print axioms PrimRoot.encodeNat_length
#print axioms PrimRoot.factorize_oracle_cost
#print axioms PrimRoot.RR_factorize_cost_bits
#print axioms PrimRoot.primRoot_orderOf
#print axioms PrimRoot.primRoot_orderOf_full
#print axioms PrimRoot.exists_char_of_mem_primeFactors
#print axioms PrimRoot.witness_le_of_smoothed
#print axioms PrimRoot.witness_le_of_smoothed_weak
#print axioms PrimRoot.primRoot_orderOf_of_smoothed
#print axioms PrimRoot.deterministic_primRoot
#print axioms PrimRoot.deterministic_primRoot_weak
#print axioms PrimRoot.psi1_eq_mul_bachSum
#print axioms PrimRoot.witness_le_of_bach21
#print axioms PrimRoot.primRoot_orderOf_of_bach21
#print axioms PrimRoot.deterministic_primRoot_bach
#print axioms PrimRoot.deterministic_primRoot_of_skeleton
#print axioms PrimRoot.witness_le_of_subgroupBound
#print axioms PrimRoot.primRoot_orderOf_of_subgroupBound
#print axioms PrimRoot.deterministic_primRoot_subgroup
-- Miller witnesses
#print axioms Miller.strongLiars_le_proper_subgroup
#print axioms Miller.bachSubgroupBound_of_unit
#print axioms Miller.exists_small_millerWitness
#print axioms Miller.exists_millerWitness_le_two_log_sq
#print axioms Miller.exists_small_nonresidue
#print axioms Miller.exists_small_nonresidue_unit
#print axioms Miller.miller_witness_of_grh
#print axioms Miller.exists_char_trivial_on
#print axioms Miller.subgroupBound_of_smoothed
#print axioms Miller.exists_millerWitness_of_smoothed
#print axioms Miller.miller_witness_of_grh_smoothed
#print axioms Miller.millerWitness_le_two_log_sq_lt_1000
#print axioms Miller.two_not_strongLiar_lt_1000
-- ePrint 2026/3020: Lemma 4.4 and the mod-12 example
#print axioms Eprint3020.CosetUpdate.lemma_4_4_a
#print axioms Eprint3020.CosetUpdate.lemma_4_4_a'
#print axioms Eprint3020.CosetUpdate.lemma_4_4_b
#print axioms Eprint3020.CosetUpdate.update_eq_coset
#print axioms Eprint3020.CosetUpdate.kerLat_contains
#print axioms Eprint3020.CosetUpdateExample.card_update_step2_by_theorem
#print axioms Eprint3020.CosetUpdateExample.update_step2_brute
#print axioms Eprint3020.CosetUpdateExample.step2_lattice_shrinks
#print axioms Eprint3020.CosetUpdateExample.card_update_step1_by_theorem
#print axioms Eprint3020.CosetUpdateExample.step1_halving
-- Proposition 4.1
#print axioms Eprint3020.FixedShift.label_eq_of_nsmul
#print axioms Eprint3020.FixedShift.abstract_soundness
#print axioms Eprint3020.FixedShift.prop_4_1
-- Improvement round: Bezout extraction, parity descent, second moment
#print axioms Eprint3020.Bezout.dependency_cancels
#print axioms Eprint3020.Bezout.bezout_combine
#print axioms Eprint3020.Bezout.primitive_form_surjective
#print axioms Eprint3020.Bezout.primitive_form_fiber_card
#print axioms Eprint3020.ParityDescent.descend_mem
#print axioms Eprint3020.SecondMoment.main_A
#print axioms Eprint3020.SecondMoment.sol_ge_nonzero
#print axioms Eprint3020.SecondMoment.main_B
#print axioms Eprint3020.SecondMoment.main_B_corollary
#print axioms Eprint3020.SecondMoment.prob_X_eq_one_ge_sol
-- Lemma 3.2 and 7/8 coverage
#print axioms Eprint3020.Coverage.coverage_of_Phi_lt
#print axioms Eprint3020.Coverage.coverage_tuples
#print axioms Eprint3020.Coverage.expect_Phi_le
#print axioms Eprint3020.Coverage.exists_le_avg
#print axioms Eprint3020.Coverage.var_W_le
#print axioms Eprint3020.Coverage.avg_W
#print axioms Eprint3020.Coverage.avg_C_le_paper
#print axioms Eprint3020.Coverage.avg_C_le_2048
#print axioms Eprint3020.Coverage.exists_good_seed_of_moments
#print axioms Eprint3020.Coverage.lemma_3_2
#print axioms Eprint3020.CoverageExample.hashHyp_toy
-- Lemma 5.1(ii) recombination, modulo (D.12)
#print axioms Eprint3020.Recombination.NodeData.recombination
#print axioms Eprint3020.Recombination.NodeData.recombination_superset
#print axioms Eprint3020.Recombination.NodeData.recombination_trunc
#print axioms Eprint3020.Recombination.NodeData.lemma51_ii
#print axioms Eprint3020.Recombination.NodeData.sum_filter_eq_sum_superset
#print axioms Eprint3020.Recombination.NodeData.lemma51_ii_superset
#print axioms Eprint3020.Recombination.BTN.Fdef_one
#print axioms Eprint3020.Recombination.BTN.Fdef_eq_Fnode
#print axioms Eprint3020.Recombination.BTN.btn_lemma51_ii
#print axioms Eprint3020.Recombination.btn_lemma51_ii_two_adic
#print axioms Eprint3020.Recombination.btn_lemma51_ii_ZMod
#print axioms Eprint3020.Recombination.coeff_mul_split
#print axioms Eprint3020.Recombination.coeff_prod_split_univ
#print axioms Eprint3020.Recombination.NodeData.child_eq_packets
