# F1 — Family-Twisted Evaluation Inequality and Trivial-Family Obstruction (Lean 4)

A Lean 4 library built on the readable edition of the Lean proof of GRH for Dirichlet $L$-functions (`lsernau/grh-lean`, subdirectory `grh`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache-2.0).

- **Toolchain:** Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (pinned via `grh-lean`).
- **Licence:** Apache-2.0 (`LICENSE`, `NOTICE`).
- **Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` across all 28 declarations printed by `F1Audit.lean` (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom axioms). See `AXIOMS.log`.

## Modules

1. `F1/TwistedEvaluation.lean` — Special cases of `New.TwistedLattice.covolume_add_index_nonneg` (`F1.neg_le_covolume_add_index`, `F1.neg_le_covolume_add_index_of_allowed`, `F1.covolume_add_index_nonneg_of_one_allowed`, `F1.heightLe_zero_one`).
2. `F1/LocalGram.lean` & `F1/SlopeForm.lean` — Local determinant bounds and finite-sum place inequality (`F1.sum_form`) proved from the definitions and lemmas of `grh-lean`.
3. `F1/UntwistedFamily.lean` & `F1/UntwistedMainPair.lean` — Proves that the trivial family of twists is not regular (`F1.not_isRegularFamily_one`, specializing upstream theorems) and that the "few congruences" denominator bound fails for the trivial twist at every step within the budget (`F1.exists_forall_not_isDenominatorBound_one`, adapting one ~100-line proof of `grh-lean`; see `NOTICE`).
4. `F1.lean` & `F1Audit.lean` — Library root and `#print axioms` audit target.

## Build

```bash
lake build F1 F1Audit
```
