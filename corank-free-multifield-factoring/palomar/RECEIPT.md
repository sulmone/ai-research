# Palomar Verification Receipt (`sulmone/unconditional-factorisation-cm@cd8ef6bc`)

- **Canonical standalone Lake repository:** [`sulmone/unconditional-factorisation-cm`](https://github.com/sulmone/unconditional-factorisation-cm) at commit `cd8ef6bc5a29e7eb3c49e9a2952375e798899d2e` (this `palomar/` directory is an exact source mirror of that verified commit)
- **Pinned public Lean `v4.36.0` `module`-system dependencies (`lakefile.toml` / `lake-manifest.json`):**
  - **Mathlib 4:** `leanprover-community/mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`)
  - **GRH (`grh-compact-436` `module` port):** [`sulmone/grh-compact-436-module`](https://github.com/sulmone/grh-compact-436-module) at commit `f2e4f0a928bc50ead54baa654fef4b4626cc5ecd` (`794 / 794` modules, Apache-2.0)
  - **OneNormFactorisation (library-only base):** [`sulmone/one-norm-factorisation-lib`](https://github.com/sulmone/one-norm-factorisation-lib) at commit `ff84faef37d977f91f8245581d280a3f6c7d134e` (Apache-2.0 + MIT base over Brown `1579061e78f3`, with MIT `DZ436/P0127` & `P0379` kernel-replay fixes from `a8955ed640`, a private-proof kernel-replay fix in `DZ436/P0305`, and clean-room Apache-2.0 `ArcsBoundApache.lean` replacing `AGPL-3.0` `ArcsBound.lean`)
- **Target declaration:** `OneNorm.completeFactorisation` (`Solution.lean` vs standalone Mathlib-only `Challenge.lean`, `202` lines, `7,426` bytes)
- **Lean toolchain:** `leanprover/lean4:v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
- **Conditional closure root:** `Wave3GConditionalClosureCm.completeFactorisation_coppersmith_conditional`

## Official Palomar Mechanical Verification (Run `52564874238`)

- **Workflow run:** [`PalomarRegistry/PalomarSubmission` Run `52564874238`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52564874238) (`palomar-namespace-16x32-v1`, archived verbatim in [`palomar-mechanical-report.json`](palomar-mechanical-report.json))
- **Status:** `status: "pass"`, `stage: "complete"`, `challenge.trust_level: "high"` (`untrusted_sources: []`), `0` errors, `0` OOM kills (**awaiting Palomar Registry editorial review**)

| Stage | Elapsed | Peak Memory | OOM Kills | Outcome |
| :--- | ---: | ---: | ---: | :--- |
| `solution-build` (`35,662` jobs, cold build from source) | `10,326.2 s` (`2h52m`) | `21.49 GB` | `0` | **Pass** |
| `solution-export` (`leanexport`, `379,464` decls, `9.44 GB`) | `402.0 s` (`6m42s`) | `19.29 GB` | `0` | **Pass** |
| `comparator` (`lake comparator` + Lean default kernel) | `5,605.0 s` (`1h33m`) | `25.93 GB` | `0` | **Pass** |
| `second-kernel` (`con-ron v4.37.0-rc2 --jobs=2 --verified`, SHA-256 `ef724495…`) | `332.9 s` (`5m33s`) | `7.77 GB` | `0` | **Pass** |
| `nanoda` (`nanoda_bin`, third independent kernel) | `1,011.0 s` (`16m51s`) | `13.45 GB` | `0` | **Pass** |

## Local Audits (`shape-audit.json` & `release-audit.json`)

- **Dual-environment strict shape audit (`PalomarShapeAudit.lean` → [`shape-audit.json`](shape-audit.json)):** `shape_matches: true` (exact `ConstantInfo` equality between `Challenge` and `Solution`), `solution_axioms: ["propext", "Classical.choice", "Quot.sound"]`.
- **Full transitive private-import environment & axiom audit (`ReleaseAudit.lean` → [`release-audit.json`](release-audit.json)):**
  - `imported_modules: 20247` (at `.private` level)
  - `environment_constants: 1170210` (`environment_private_names: 268544`)
  - `project_theorem_count: 231520` (`project_theorems_three_axioms_only: true`, `project_theorem_violations: []`)
  - `no_non_toolchain_axioms_declared: true`
  - `apache_arcs_only: true` (`retired_arcs_modules: []`, `0` `AGPL-3.0`)
  - `target_axioms: ["propext", "Classical.choice", "Quot.sound"]`
