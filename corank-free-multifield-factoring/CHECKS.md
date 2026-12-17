# Verification Ledger & Two-Pass Offline Kernel Replay (`corank-free-multifield-factoring`)

## 1. Two-Pass Offline Lean 4.35.0 Kernel Replay (9 Modules, 54 Axiom Checks)

All 9 Lean 4.35.0 modules (`leanprover/lean4:v4.35.0`, Lean binary SHA-256 `bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) were compiled from scratch in two independent isolated offline runs (`code/lean/replay-pass1.log`, `code/lean/replay-pass2.log`) inside an air-gapped Bubblewrap container (`bwrap --unshare-all --clearenv`, isolated network namespace, `swap=0`, `LEAN_NUM_THREADS=1`).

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

- **Total `#print axioms` checks:** `54/54` per pass (`108/108` across both passes), every single theorem depending **only** on `[propext, Classical.choice, Quot.sound]`.
- **`sorryAx` occurrences:** `0`.
- **`native_decide` / `Lean.ofReduceBool` occurrences:** `0`.
- **Compiler warnings:** `0`.
- **Peak cgroup memory (`memory.peak`):** `1,205,018,624` bytes (`~1.12 GiB`) on Pass 1, `1,212,678,144` bytes (`~1.13 GiB`) on Pass 2.

---

## 2. Manuscript Compilation (`paper/`)

- `paper/paper.tex` (`121,233` bytes, SHA-256 `083c37168ae9987329e4e3cd4d75a2ff948ed35c4d6293fd4e03d04a2359f049`): Self-contained LaTeX manuscript (sole author `Diana Sulmone`, with `Jarvis` coordination and AI provenance disclosed in Section 8) proving $L_N[1/3, C_m + o(1)] = L_N[1/3, 1.901883612\dots]$ assuming `RH + primitive Dirichlet GRH` and taking as given the cited results of Cureton–Thorner (`hexagon:2610.00200v2`), Brown (`hexagon:2612.02791v1`), and Sulmone (`hexagon:2611.01427v1`), via one-pass ($M = 1$) bulk unary anchor peeling with lazy minimum-$\operatorname{gpf}$ instantiation, alongside the matching polynomial-sieve lower bound $C_m \le \max(2B_{\mathrm{col}}, 2e_{\mathrm{bulk}})$ with 4-coordinate uniqueness, the exact unpeeled ($M = 0$) baseline $C_{\triangle} = 1.903812586\dots$, and complete Appendix A analytic derivations.
- `paper/paper.pdf` (`530,365` bytes, `25` pages, SHA-256 `66e0277b2548e39702773bc7c91019bfbf9376cb874ef4bd4011d6f06e0ba797`): Compiled cleanly via 2-pass `pdflatex` with **`0` LaTeX/hyperref/citation warnings, `0` overfull boxes, and `0` underfull boxes**.

---

## 3. Finite Verification & Reproducibility Checks (`code/scripts/`)

- `python3 -I code/scripts/run_corank_free_experiments.py` (`exit 0`, deterministic with zero PRNG imports, 65-digit decimal working precision, 50-decimal-place serialization, and unconditionally enforced runtime `require(...)` assertions):
  - **50-digit Coppersmith & 12-step `1.9019` one-pass rational peeling certificate (`code/results/corank_free_experiments.json`):** verified $C_m = 1.90188361186483941621\dots$, universal $M = 1$ slope excess $\frac{12 a_{\mathrm{copp}}\eta_{\mathrm{copp}}}{1.03} - \frac{\kappa_u}{2} \approx 0.5022 > 0.50$, all 12 exact rational steps (`min bulk slack = 1.034e-6`, `min source slack = 2.989e-6`), and a finite two-tier lazy anchor trial on $N = 10403$ (`16/61` pass-1 anchors lazily instantiated + `18` rational pivots $\to$ $34 \times 34$ strictly upper-triangular pivot matrix of exact $\mathbb{F}_2$-rank `34/34`).
  - **50-digit unpeeled baseline $C_{\triangle}$ & 25-step `1.9040` rational ladder:** verified $z_*^3 - 36 z_* + 27 = 0$ to `< 10^{-54}`, $C_{\triangle} = 1.903812586242358172\dots$, and all 25 exact rational ladder steps (`min hit_margin >= 2e-5`).
  - **End-to-end upper-triangular + non-maximal $U$-switch trials (`4/4` composites):** passed across squarefree semiprimes (`10403`, `11663`) and non-squarefree odd composites (`5491 = 17^2 * 19`, `15341 = 23^2 * 29`) with `50.0%` exhaustive coin split rate and `100.0% >= 87.5%` feasible Wiedemann marks.
  - **Two-panel shared-root dense corank diagnostic ($K = 1 \dots 12$):** contrasted supercritical full-rank convergence (`covered_corank = 0` at $K = 4$) against per-field algebraic subcriticality (`exp_ker = 0` on six of the nine under-determined fields while small-prime collisions close pooled rank at $K = 8$).

---

## 4. What Was Re-Run vs. Not Re-Run

- **Re-run from scratch:** Both isolated air-gapped Lean 4.35.0 kernel passes across all 9 modules, the deterministic Python experiment script (`code/scripts/run_corank_free_experiments.py`), and 2-pass `pdflatex` compilation of `paper/paper.tex`.
- **Not re-run here:** The upstream `lsernau/grh-lean` Dirichlet GRH formalization (`72fead10`) and Cureton–Thorner zero-free region formalization (`hexagon:2610.00200v2`), which have their own replay records in `independent-replays`.
