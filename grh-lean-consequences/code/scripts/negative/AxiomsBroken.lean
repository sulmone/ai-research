import GrhBridge

/-! `#print axioms` for the bridged theorems. Run from `bridge/`:
`lake env lean scripts/Axioms.lean` (inside the sandbox, see `../scripts/bridge-build.sh`). -/

#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms Factoring.subexponentialRate
#print axioms GrhBridge.grh_statement_agrees
#print axioms GrhBridge.grh
#print axioms GrhBridge.rrTheorem1
#print axioms GrhBridge.deterministic_primRoot_bach_grh
#print axioms GrhBridge.deterministic_primRoot_skeleton_grh
#print axioms GrhBridge.primRoot_final
#print axioms GrhBridge.primRoot_final_subgroup
#print axioms GrhBridge.miller_witness_grhLean
#print axioms GrhBridge.miller_witness_grhLean_smoothed

-- deliberately broken: an error after all valid records
#print axioms GrhBridge.noSuchDeclaration
