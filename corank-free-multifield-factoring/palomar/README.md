# Unconditional Complete Integer Factorisation at the Coppersmith Coefficient ($C_m = 1.901883612\dots$)

Lean `v4.36.0` (`module`-system) formalization of `OneNorm.completeFactorisation` proving unconditional complete integer factorisation for every binary integer $N \ge 2$ in expected randomized bit time
$$
\mathbb{E}[T_N] \le \exp\!\left((C_m + \varepsilon)(\log N)^{1/3}(\log\log N)^{2/3}\right),
\qquad
C_m = \left(\frac{92 + 26\sqrt{13}}{27}\right)^{1/3} = 1.9018836118648394\dots
$$
by a single finite probabilistic multitape Turing machine, discharging both the Riemann Hypothesis and primitive Dirichlet GRH via Lean `v4.36.0` `module`-ported `grh-compact-436`.

- **Paper:** [hexagon:2612.03591v2](https://hexagonmath.org/abs/2612.03591)
- **Canonical Standalone Lake Repository:** [sulmone/unconditional-factorisation-cm@cd8ef6bc](https://github.com/sulmone/unconditional-factorisation-cm/tree/cd8ef6bc5a29e7eb3c49e9a2952375e798899d2e) (this `palomar/` folder mirrors that exact commit)
- **Official Palomar Mechanical Verification:** [`PalomarRegistry/PalomarSubmission` Run `52564874238`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52564874238) (`status: "pass"`, `challenge.trust_level: "high"`, **all 3 independent kernels passed**: Lean kernel / `lake comparator`, `con-ron v4.37.0-rc2`, and `nanoda`; archived in [palomar-mechanical-report.json](palomar-mechanical-report.json) and summarized in [RECEIPT.md](RECEIPT.md); awaiting Palomar editorial review)
- **Release `6.0.0` Archive:** [sulmone/ai-research tag `6.0.0`](https://github.com/sulmone/ai-research/releases/tag/6.0.0)
- **Comparator Target:** `OneNorm.completeFactorisation` in [Solution.lean](Solution.lean) against standalone Mathlib-only [Challenge.lean](Challenge.lean) (`202` lines, `7,426` bytes; configured in [comparator.json](comparator.json)).

## Verification Summary (Official Palomar 3-Kernel Run & Local Audits)

Verified from a 100% cold build on Palomar's official `palomar-namespace-16x32-v1` runner ([Run `52564874238`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52564874238), `4h57m49s` total, `0` errors, `0` OOM kills) using Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`):

| Check | Result |
|---|---|
| Official Palomar `solution-build` (`35,662` jobs, cold build) | **Pass** (`10,326.2s`, peak `21.49 GB`, `0` OOM kills) |
| Official Palomar `solution-export` (`leanexport`, `379,464` decls) | **Pass** (`402.0s`, peak `19.29 GB`, `9.44 GB` export) |
| Official Palomar `comparator` (`lake comparator` + Lean kernel) | **Pass** (`5,605.0s`, peak `25.93 GB`, `0` OOM kills; `challenge.trust_level: "high"`) |
| Official Palomar `second-kernel` (`con-ron v4.37.0-rc2 --jobs=2 --verified`) | **Pass** (`332.9s`, peak `7.77 GB`, binary SHA-256 `ef724495…`) |
| Official Palomar `nanoda` (`nanoda_bin`, third independent kernel) | **Pass** (`1,011.0s`, peak `13.45 GB`) |
| `grh-compact-436` (`module` port) | `794 / 794` (`100%`), `leanchecker Main` exit `0`, `leanchecker GrhBridge436` exit `0`, strictly `[propext, Classical.choice, Quot.sound]` |
| `cm-palomar/src` + top-level (`module` port) | `1,999 / 1,999` `src/` + `5 / 5` top-level (`100%`, `0` failed, `0` panics under `LEAN_ABORT_ON_PANIC=1`) |
| `PalomarShapeAudit.lean` ([`shape-audit.json`](shape-audit.json)) | Exit `0`, strict `ConstantInfo` equality (`shape_matches: true`), `solution_axioms: ["propext", "Classical.choice", "Quot.sound"]` |
| `ReleaseAudit.lean` ([`release-audit.json`](release-audit.json)) | `20,247` modules (`.private`), `1,170,210` constants, `231,520` project theorem roots (`project_theorems_three_axioms_only: true`, `0` violations), `apache_arcs_only: true`, strictly `["propext", "Classical.choice", "Quot.sound"]` |
| Palomar source preflight (`cm-palomar` + `grh-compact-436`) | `2,800 / 2,800` `.lean` files have `module` headers, max `5,823` lines ($\le 10{,}000$), `0` symlinks, `0` `sorry` outside `Challenge.lean` |

## Rebuilding Locally via Lake

```bash
lake exe cache get
lake build Solution
```

## Dependencies

Pinned in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json):
1. **Mathlib 4** (`v4.36.0`, `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
2. **GRH** ([`sulmone/grh-compact-436-module@f2e4f0a9`](https://github.com/sulmone/grh-compact-436-module/tree/f2e4f0a928bc50ead54baa654fef4b4626cc5ecd), Lean `4.36.0` `module` port, Apache-2.0)
3. **OneNormFactorisation** ([`sulmone/one-norm-factorisation-lib@ff84faef`](https://github.com/sulmone/one-norm-factorisation-lib/tree/ff84faef37d977f91f8245581d280a3f6c7d134e), library-only Apache-2.0 + MIT base derived from Adam Brown's `CompleteFactorisation20261216@1579061e78f399910ec944f75ad725a1e97ef60c`, incorporating MIT kernel-replay fixes in `DZ436/P0127.lean` & `DZ436/P0379.lean` from `a8955ed640`, a private-proof kernel-replay fix in `DZ436/P0305.lean`, and Apache-2.0 `arcs-apache/ArcsBoundApache.lean` replacing AGPL `ArcsBound.lean`)

Note: `src/ArcsBoundApache.lean` is archived verbatim for provenance alongside `OneNormFactorisation`'s `ProofArcsBoundApache` and is omitted from `CmSrc.roots` in `lakefile.toml` to avoid duplicate module ownership.

## License

Dual-licensed `Apache-2.0 AND MIT`:
- [Challenge.lean](Challenge.lean) and adapted interface declarations in [Solution.lean](Solution.lean): MIT (Copyright (c) 2026 Adam Brown; see [LICENSE-MIT](LICENSE-MIT) and [NOTICE](NOTICE)).
- All unconditional closure proofs and supporting modules: Apache-2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)).
