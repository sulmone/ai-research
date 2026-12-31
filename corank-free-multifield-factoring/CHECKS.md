# Verification Ledger & Two-Pass Offline Kernel Replays (`corank-free-multifield-factoring`, Release `6.0.0`)

## 1. End-to-End Unconditional Lean 4.36.0 3-Kernel Palomar Verification (`palomar/`)

`OneNorm.completeFactorisation` in `palomar/Solution.lean` is proved unconditionally against the standalone Mathlib-only specification `palomar/Challenge.lean` (`202` lines, `7,426` bytes) under Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), composing `Wave3GConditionalClosureCm.completeFactorisation_coppersmith_conditional` (`palomar/src/`) with [`sulmone/grh-compact-436-module@f2e4f0a9`](https://github.com/sulmone/grh-compact-436-module/tree/f2e4f0a928bc50ead54baa654fef4b4626cc5ecd) (`Main.riemannHypothesis`, `GrhBridge436.primitiveDirichletGRH`) and [`sulmone/one-norm-factorisation-lib@ff84faef`](https://github.com/sulmone/one-norm-factorisation-lib/tree/ff84faef37d977f91f8245581d280a3f6c7d134e) via `palomar/UnconditionalBridgeAdapter.lean` and `palomar/FinalComposition.lean`.

`palomar/` is an exact standalone Lake `module`-system mirror of [`sulmone/unconditional-factorisation-cm@cd8ef6bc`](https://github.com/sulmone/unconditional-factorisation-cm/tree/cd8ef6bc5a29e7eb3c49e9a2952375e798899d2e) (`1,999` `src/` + `7` top-level = `2,006` Lean `v4.36.0` `module` files).

- **Official Palomar 3-kernel mechanical verification ([`PalomarRegistry/PalomarSubmission` Run `52564874238`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/52564874238), `palomar-namespace-16x32-v1`, archived in `palomar/palomar-mechanical-report.json`):** `status: "pass"`, `stage: "complete"`, `challenge.trust_level: "high"` (`untrusted_sources: []`), `4h57m49s` total, `0` errors, `0` OOM kills (awaiting Palomar editorial review):
  - `solution-build` (`35,662` jobs, cold build from source): `10,326.2 s`, peak `21.49 GB`
  - `solution-export` (`leanexport`, `379,464` decls, `9.44 GB`): `402.0 s`, peak `19.29 GB`
  - `comparator` (`lake comparator` + Lean default kernel): `5,605.0 s`, peak `25.93 GB`
  - `second-kernel` (`con-ron v4.37.0-rc2 --jobs=2 --verified`, SHA-256 `ef724495…`): `332.9 s`, peak `7.77 GB`
  - `nanoda` (`nanoda_bin`, third independent kernel): `1,011.0 s`, peak `13.45 GB`
- **Local cold-read 32 GB cgroup v2 & clean-cone confirmation:** rebuilding the full `125`-module transitive downstream cone of post-`6.0.0` kernel-replay fixes under `LEAN_ABORT_ON_PANIC=1` (`-o` + `-c`) produced a bit-for-bit identical `solution.export` (`9,438,927,112` bytes, SHA-256 `74fc58e1b9684b565eb1ada423dd6850bf2e2d04558e627a58d5f3bb59f4040d`), passing `leanchecker Solution` (`3.3 s`), `con-ron --verified` (`182 s`, `7.20 GiB`), and cold-read (`FADV_DONTNEED`) 32 GB cgroup v2 `lake comparator` (`max anon = 21.60 GB`, `oom = 0`).
- **Dual-environment strict shape audit (`palomar/PalomarShapeAudit.lean` → `palomar/shape-audit.json`):** `shape_matches: true` (exact `ConstantInfo` equality between `Challenge` and `Solution` with no compiler-helper exemptions needed), `solution_axioms: ["propext", "Classical.choice", "Quot.sound"]`.
- **Full transitive private-import environment & axiom audit (`palomar/ReleaseAudit.lean` → `palomar/release-audit.json`):**
  - `imported_modules`: `20247`
  - `environment_constants`: `1170210` (including `268544` private declarations)
  - `project_theorem_count`: `231520` (`project_theorems_three_axioms_only: true`, `project_theorem_violations: []`, `0` `sorryAx`, `0` `Lean.ofReduceBool` / `native_decide`)
  - `target_axioms`: `["propext", "Classical.choice", "Quot.sound"]` *(note: `environment_axioms` in `palomar/release-audit.json` lists Lean 4.36 toolchain/compiler axioms declared anywhere in ambient `Init`/`Mathlib` imports such as `sorryAx`, `lc*`, `Quot.lcInv`, and `isScalarObj`; `target_axioms` and every single one of the `231520` project theorem roots depend strictly on `["propext", "Classical.choice", "Quot.sound"]`)*
  - `apache_arcs_only: true` (`ArcsBoundApache` imported, `retired_arcs_modules: []`, `0` `AGPL-3.0`)

---

## 2. Standalone Two-Pass Offline Lean 4.35.0 Algebraic/Variational Replay (`code/lean/`, 9 Modules, 54 Axiom Checks)

All 9 standalone Lean 4.35.0 modules (`leanprover/lean4:v4.35.0`, Lean binary SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) were compiled from scratch in two independent isolated offline runs (`code/lean/replay-pass1.log`, `code/lean/replay-pass2.log`) inside an air-gapped Bubblewrap container (`bwrap --unshare-all --clearenv`, `swap=0`, `LEAN_NUM_THREADS=1`).

| Module | `.lean` Source SHA-256 | Pass 1 `.olean` SHA-256 | Pass 2 `.olean` SHA-256 | Match? | `#print axioms` Checks |
| :--- | :--- | :--- | :--- | :---: | :---: |
| `CoppersmithConstants.lean` | `90c147fd568e8e66a1dec15a85106c2a201177eb4f055642f4f4de1986516797` | `6ce1c16a333e36afbb54d6c9e042a2a260cd7ae7b7e8536e73d0c3a64a1e55fd` | `6ce1c16a333e36afbb54d6c9e042a2a260cd7ae7b7e8536e73d0c3a64a1e55fd` | **Yes** | `7/7` standard |
| `TenScreenSchedule.lean` | `1024d6d7397a2f6a281ad1b8ffa0a35deff5a4a9ae87f06cacf56915c4e479b7` | `83dfa25ede89a657e421dae488b003559c5e35405ee778e99770c14cbc9cd57e` | `83dfa25ede89a657e421dae488b003559c5e35405ee778e99770c14cbc9cd57e` | **Yes** | `4/4` standard |
| `NonMaximalSwitch.lean` | `09153066a9c2a7958e35890ed8df1b5e899f06be49380a6bb80e2401605f33f9` | `df550a973d1a9672657b4f38a51988a585b89b1e3d7a9e2d212b019dd2a9209e` | `df550a973d1a9672657b4f38a51988a585b89b1e3d7a9e2d212b019dd2a9209e` | **Yes** | `5/5` standard |
| `CorankFreeConstant.lean` | `275db525ceece6a7a4559fb9c2c74f6a0830e2fb2d57c5b5a1360a36235bac45` | `5923fa7b72a343b23bf4e6a0f1fd0d3e09c1bad18e8125096d548505b5b28eb3` | `5923fa7b72a343b23bf4e6a0f1fd0d3e09c1bad18e8125096d548505b5b28eb3` | **Yes** | `6/6` standard |
| `RelaxedAuxiliaryTree.lean` | `97001c7bfc42c47dd6e27c792f8131a459caac5825c99594454761b71505073a` | `2d75f7aff6a0ccbbdb2e7975303dbcb03f902fa5040a1971b342c44ba323abc5` | `2d75f7aff6a0ccbbdb2e7975303dbcb03f902fa5040a1971b342c44ba323abc5` | **Yes** | `7/7` standard |
| `MultiFieldRationalLadder.lean` | `2971ceedbb8e88ad6e54df086824edffde5104edda62c3b4ba72f0a733651dc9` | `0f9ef6ace22d1dc94f80377047a166a3ec16924299716ce0ffe2552d8ef26a9d` | `0f9ef6ace22d1dc94f80377047a166a3ec16924299716ce0ffe2552d8ef26a9d` | **Yes** | `3/3` standard |
| `CorankFreeOptimalityAudit.lean` | `ad8ce3b6a4fed38aaa622688c1165ac1eb36667b7fbb5e6404334e1b2687cf82` | `95c8f1e78a8978095582c896040537901a4d430fd5089cb0d422b1eda3063607` | `95c8f1e78a8978095582c896040537901a4d430fd5089cb0d422b1eda3063607` | **Yes** | `7/7` standard |
| `UpperTriangularPigeonhole.lean` | `b5ec8cb5e2d06ec364a2a73e84486442c4948dc20c187b94f69fe38837d67b56` | `fffd441e434fc01f1b49a86b1fbf6d489aec7da3559d585e49f639f598a29e08` | `fffd441e434fc01f1b49a86b1fbf6d489aec7da3559d585e49f639f598a29e08` | **Yes** | `6/6` standard |
| `CoppersmithUnaryPeeling.lean` | `596cb1e5edf4340764c22d07cc9c1c419b57b20ce97521eb6f5ee60eb5b3c494` | `22c56f1834cc6748ef2b75fe1aeb0bbe997662c188cd640aacd72c9f0c11ed51` | `22c56f1834cc6748ef2b75fe1aeb0bbe997662c188cd640aacd72c9f0c11ed51` | **Yes** | `9/9` standard |

- **Total `#print axioms` checks:** `54/54` per pass (`108/108` across both passes), every theorem depending strictly on `[propext, Classical.choice, Quot.sound]`, `0` `sorryAx`, `0` compiler warnings.

---

## 3. Revised `v2` Manuscript Compilation (`paper/`, 31 Pages)

- `paper/paper.tex` (`147,918` bytes, SHA-256 `9c5e67eee698679648f8ada522329abdafa9964c45359fa3735172ecdbbe62fd`): Expanded 31-page self-contained `v2` LaTeX manuscript (sole author `Diana Sulmone`, with `Jarvis` system coordination and AI provenance disclosed in Section 8) proving $L_N[1/3, C_m + o(1)] = L_N[1/3, 1.901883612\dots]$ with complete self-contained proofs in Section 6.2 and Appendix A (`Lemmas A.1–A.4`: $Q$-conditioned prime-GRH Parseval strip variance + joint modulus-$Q q'$ determinant-pair slope coupling, homogeneous $q'$-divisibility and modulus-$q' Q_z$ sublattice equidistribution, and 2-point Bézout second moment for $W_{\mathrm{raw},1}$), alongside the unconditional Lean 4.36.0 closure accounting in Section 7.2 and Section 8.
- `paper/paper.pdf` (`599,930` bytes, `31` pages, SHA-256 `3312989fc96498b8174c508959e0889ea104984fe4e12404ecf35f5f8934165c`): Compiled cleanly via two-pass `pdflatex` with `0` undefined references or citations.

---

## 4. Finite Verification & Reproducibility Checks (`code/scripts/`)

- `python3 -I code/scripts/run_corank_free_experiments.py` (`exit 0`, deterministic with zero PRNG imports, 65-digit decimal working precision, 50-decimal-place serialization, and enforced runtime `require(...)` assertions) reproducing `code/results/corank_free_experiments.json` identically.
