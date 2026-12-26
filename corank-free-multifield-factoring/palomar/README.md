# Palomar Archive Package: Unconditional Complete Integer Factorisation at $C_m$ (`Lean 4.36.0`)

Target theorem: `OneNorm.completeFactorisation` in [`Solution.lean`](Solution.lean), verified against the standalone Mathlib-only [`Challenge.lean`](Challenge.lean) under Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).

## Contents

- `Challenge.lean` (MIT, adapted from Adam Brown's `CompleteFactorisation20261216`; see `LICENSE-MIT`): standalone Mathlib-only specification of `OneNorm.completeFactorisation` at Coppersmith's constant $C_m = ((92 + 26\sqrt{13})/27)^{1/3} = 1.9018836118648394\dots$ with both analytic premises (`RH` and primitive Dirichlet `GRH`) removed.
- `Solution.lean` (`Apache-2.0 AND MIT`): unconditional proof of `OneNorm.completeFactorisation` importing `FinalComposition.lean` (`completeFactorisation_coppersmith_unconditional`), which composes `Wave3GConditionalClosureCm.completeFactorisation_coppersmith_conditional` (`src/`) with `UnconditionalBridgeAdapter.lean` (`Main.riemannHypothesis` and `GrhBridge436.primitiveDirichletGRH`).
- `lean-toolchain` (`leanprover/lean4:v4.36.0`) & `LICENSE-MIT` (Adam Brown MIT license for adapted interface/modules).
- `comparator.json` & `formalization.yaml`: four-key Palomar comparator configuration and `v0.4` formalization metadata.
- `PalomarShapeAudit.lean`, `ReleaseAudit.lean`, `release-inside.sh`: independent dual-environment expression-shape comparator, full transitive private-import environment and axiom auditor, and offline runner.
- `shape-audit.json`, `release-audit.json`, `RECEIPT.md`, `replay-pass1.log`, `replay-pass2.log`: machine-generated verification artifacts from the two air-gapped Bubblewrap replays and `leanchecker Solution`.
- `src/`: all `1999` first-party Lean `4.36.0` source modules:
  - `1973` transitive closure modules above the pinned base (`928` replayed from source in Pass 1 and Pass 2 with `100%` matching `.olean` SHA-256 digests + `1045` pre-audited Wave 3C–3G closure modules), plus
  - `26` first-party Links 1–4, machine-port, and bridge modules (`ParsevalPrimeStrip.lean`, `Link1DeterminantPairs.lean`, `BezoutSublatticeEquidist.lean`, `DiscreteGaussianPoisson.lean`, `BoundedMultiplicitySmooth.lean`, `PaleyZygmundBoosting.lean`, `ArcsBoundApache.lean`, `ChallengeShapeAudit.lean`, `GrhBridge436.lean`, etc.).

## External Upstream Dependencies (Not Vendored in `src/`)

Rebuilding `Solution.lean` from cold scratch on an external host requires the three pinned upstream Lean `4.36.0` repositories alongside `src/`:
1. **Lean `v4.36.0` & Mathlib 4** (`leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Apache-2.0).
2. **Adam Brown, `CompleteFactorisation20261216`** (commit `1579061e78f399910ec944f75ad725a1e97ef60c`, MIT; `AGPL-3.0` `ArcsBound.lean` is retired and replaced by our clean-room Apache-2.0 `src/ArcsBoundApache.lean`).
3. **`grh-compact-436`** (commit `db0584906129144754909eff9b5b18932b5c78e2`, building on `lsernau/grh-lean`, Apache-2.0; bridged by `src/GrhBridge436.lean`).

## Verification Summary

- **Lean toolchain:** `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Two-pass air-gapped `.olean` replay (`bwrap --unshare-all --clearenv`):** `928/928` replayed closure modules bit-identical (`SHA-256` match `100%`) across `1973` closure modules (`1045` pre-audited base `.olean`s)
- **`leanchecker Solution`:** exit `0`
- **`PalomarShapeAudit.lean` (`shape-audit.json`):** `shape_matches: true`, axioms `["propext", "Classical.choice", "Quot.sound"]` (normalizing Lean 4.36 per-module deduplicated compiler helpers `_proof_*` / `match_*` while recursively checking exact universe parameters, types, and definition ASTs)
- **`ReleaseAudit.lean` (`release-audit.json`):**
  - `strict_environment_passed: true`, `release_ready: true`
  - `imported_modules: 20247`
  - `environment_constants: 1168919` (`private_names: 228768`)
  - `project_theorem_count: 230289` (`project_theorems_three_axioms_only: true`, `0` violations)
  - `apache_arcs_only: true` (`retired_arcs_modules: []`, `0` `AGPL-3.0`)

## Offline Candidate Replay

Inside an air-gapped container with the pinned Lean `4.36.0` toolchain, Mathlib package paths, and compiled upstream dependency objects (`grh-compact-436`, Brown's MIT single-field objects with `ArcsBoundApache.lean`, and compiled `src/` objects):

```bash
bash release-inside.sh /path/to/new-output "$mathlib_paths" "$solution_object_paths" /path/to/verified-packages
```
