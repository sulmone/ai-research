# Palomar Verification Receipt (`Release 6.0.0`)

- **Target declaration:** `OneNorm.completeFactorisation` (`Solution.lean` vs standalone Mathlib-only `Challenge.lean`)
- **Lean commit:** `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` (`v4.36.0`)
- **Conditional closure root:** `Wave3GConditionalClosureCm.completeFactorisation_coppersmith_conditional`
- **Closure scope & bundled sources:** `1999` first-party Lean `4.36.0` source modules archived in `src/` (`1973` transitive closure modules = `928` replayed from source in Pass 1 & Pass 2 + `1045` pre-audited Wave 3C–3G base modules, plus `26` first-party Links 1–4 / `ArcsBoundApache.lean` / `GrhBridge436.lean` base modules); external upstream repos (`Mathlib 4`, Brown MIT `1579061e`, `grh-compact-436@db058490`) are pinned by commit.
- **Two-pass air-gapped replay (`bwrap --unshare-all --clearenv`):** `928/928` replayed closure modules compiled from source in Pass 1 and Pass 2 with `100%` matching `.olean` SHA-256 digests (`replay-pass1.log`, `replay-pass2.log`).
- **Dual-environment shape audit (`PalomarShapeAudit.lean` -> `shape-audit.json`):** `shape_matches = true`, `solution_axioms = ["propext", "Classical.choice", "Quot.sound"]` (including Lean 4.36 per-module deduplicated compiler-helper bridge for `_proof_*` theorems and `match_*` definitions, checking full type and value ASTs).
- **External kernel replay (`leanchecker Solution`):** exit `0`.
- **Deep environment & axiom audit (`ReleaseAudit.lean` -> `release-audit.json`):**
  - `strict_environment_passed = true`
  - `release_ready = true`
  - `imported_modules = 20247`
  - `environment_constants = 1168919` (`environment_private_names = 228768`)
  - `project_theorem_count = 230289` (`project_theorems_three_axioms_only = true`)
  - `no_non_toolchain_axioms_declared = true`
  - `apache_arcs_only = true` (`retired_arcs_modules = []`)
