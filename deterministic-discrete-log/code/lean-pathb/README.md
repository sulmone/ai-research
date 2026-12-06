# Path B Lean 4 Proof of `DLP.unconditional_theorem_1_1_time_space`

This package contains the standalone Apache-2.0 Lean 4.33.1 formalization of the unconditional Path B theorem for the deterministic discrete logarithm problem (`bilinear.pdf` v3, Theorem 1.1).

The main theorem is `DLP.unconditional_theorem_1_1_time_space` in `DLP/FullPathB.lean`.
It proves that one fixed, finite-alphabet deterministic Turing machine (`TM2ComputableAux Bool Bool`) solves the discrete logarithm problem over every finite field $\mathbb{F}_{p^n}$ in deterministic time $2^{C \cdot b / \sqrt{\log_2 b}}$ (for $b = \lceil \log_2(p^n) \rceil \ge 2$) and total stack space $c \cdot b^d$ across every reachable configuration.

The proof uses zero `sorry`, zero custom axioms, and only the three standard Lean 4 axioms: `propext`, `Classical.choice`, and `Quot.sound`.

## Pinned Dependencies

This package depends on three external Lean 4 components, pinned by exact commit:

| Component | Repository | Pin | License |
| --- | --- | --- | --- |
| Lean 4 | `https://github.com/leanprover/lean4` | `v4.33.1` (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) | Apache-2.0 |
| Mathlib4 | `https://github.com/leanprover-community/mathlib4` | `0df444a360eaa60ab8c11dca51a86af692955474` | Apache-2.0 |
| `eth` (`subDir = "eth"`) | `https://github.com/anthropics/formal-math` | `6bb031d7ecd6f25331359cd20e5d4333f389da9b` | Apache-2.0 |

`DLP/FullPathB.lean` imports 96 Path B modules (plus `DLP/FullPathB.lean` itself = 97 proof modules, 22,132 physical lines), 597 modules from `eth`, 8,690 modules from Mathlib4 and its packages, and 1,808 modules from the Lean 4.33.1 toolchain.

## Module Inventory

| Layer | Modules | Physical LOC |
| --- | ---: | ---: |
| Field & filter (`DLP.Field`, `DLP.Filter`) | 2 | 565 |
| Doubling ladder (`DLP.Doubling`) | 1 | 633 |
| Bit packing (`DLP.Pack`) | 1 | 640 |
| Network graph primitives (`DLP.Net.Core`, `Wiring`, `Borrow`) | 3 | 507 |
| Parsimonious multiplier & graph assembly (`ParsimoniousMultiplier`, `DLP.Net.*`) | 29 | 6,418 |
| Greedy binning (`DLP.Net.Greedy`, `Bins`) | 2 | 705 |
| Network procedures (`DLP.Net.Procs.*`) | 5 | 1,203 |
| Engine bridge & space contract (`DLP.Engine.*`) | 3 | 1,473 |
| Outer DLP algorithm & time-space driver (`DLP.Algorithm.*`, `DLP.MainStatement`) | 14 | 2,441 |
| Binary frontend & conditional main (`DLP.Frontend.*`, `DLP.UnconditionalMain`) | 6 | 1,847 |
| Host stack-space transfer (`DLP.Space.FragSpace`, `HostTrace`, `HostSpace`) | 3 | 497 |
| Clique-room recursion space (`DLP.Space.CliqueRoom` & support) | 8 | 1,682 |
| Polynomial-space half-piece oracle (`DLP.Space.PolyHalfPieces` & support) | 19 | 3,494 |
| **Expanded Tier 2 import closure (Path B)** | **96** | **22,105** |
| Unconditional capstone (`DLP.FullPathB`) | 1 | 27 |
| **Total Path B proof modules** | **97** | **22,132** |
| Axiom verification driver (`Check.lean`) | 1 | 4 |

Note: `ParsimoniousMultiplier.lean` sits at the package root rather than under `DLP/`.
Every file hash is recorded in `SHA256SUMS`. Verify file integrity before building:

```bash
sha256sum -c SHA256SUMS
```

## How to Build and Verify

### Option A: Offline cold verification with `verify.sh` (recommended for prebuilt Mathlib + `eth`)

Use `verify.sh` when you already have prebuilt Lean 4.33.1 `.olean` trees for Mathlib4 (`0df444a3`) and `eth` (`6bb031d7`).
`verify.sh` builds all 97 Path B modules from scratch in topological order into a clean temporary directory, rejects any prebuilt Path B `.olean` on `LEAN_PATH`, compiles `Check.lean` with `-DwarningAsError=true`, and checks the exact axiom output.

```bash
./verify.sh \
  --eth-build /path/to/eth/proof \
  --mathlib-store /path/to/mathlib-0df444a3-v4.33.1 \
  --jobs 4 \
  --axioms-out AXIOMS.log
```

`--eth-build` accepts either:
- a Lake build of `anthropics/formal-math/eth` (containing `.lake/build/lib/lean`), or
- a flat `eth/proof` directory containing `statements/`, `machines/`, `networks/`, `threesat/`, `consequences/`, `sparsification/`, `rates/`, `variables/`, and `maintheorem/`.

If `GivenStatement.olean` is absent from `--eth-build`, `verify.sh` compiles `statements/GivenStatement.lean` from `--eth-build` into the temporary build directory.

### Option B: Standard Lake build (`lakefile.toml`)

`lakefile.toml` pins Lean 4.33.1 (`lean-toolchain`), Mathlib4 (`0df444a3`), and `eth` (`6bb031d7`, `subDir = "eth"`).
With network access and `elan` installed:

```bash
lake exe cache get
lake build DLP.FullPathB Check
```

Build caveats for Option B:
- `eth` does not publish a prebuilt `.olean` cache. Lake compiles the 597 required `eth` modules on first build (~7 minutes on 4 workers) before compiling the 97 Path B modules (~3.5 minutes on 4 workers).
- If you run bare `lake build` instead of `lake build DLP.FullPathB Check`, Lake only builds this package's `defaultTargets` (`ParsimoniousMultiplier`, `DLP`, `Check`) and their transitive `eth` imports (597 modules, not all 1,047 files in `eth`).
- Note that `lakefile.toml` was verified for syntax and dependency pins against Lean 4.33.1, while the clean-room build receipt (`BUILD-RECEIPT.md`) used the offline `verify.sh` path with zero network access.

## Audited Axiom Output

Compiling `Check.lean` prints:

```text
'DLP.unconditional_theorem_1_1_time_space' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This matches `AXIOMS.log` verbatim.

## Audit Notes and Caveats

- **Standard axioms only:** `DLP.unconditional_theorem_1_1_time_space` depends solely on `propext`, `Classical.choice`, and `Quot.sound`. There are zero `sorryAx`, zero `Lean.ofReduceBool`, and zero custom axioms.
- **Compiler options:** Two frontend modules (`DLP/Frontend.lean` and `DLP/Frontend/Graph.lean`) set `set_option allowUnsafeReducibility true` to attach local reducibility attributes to imported definitions. This option affects elaboration attribute checks only and does not bypass the Lean kernel typechecker.
- **Nonmonic modulus normalization:** The binary encoder `DLP.Frontend.encode` normalizes any irreducible polynomial modulus `f` over `ZMod p` to its monic associate. Two scalar-associate moduli define isomorphic quotient rings with identical discrete logarithms, and `Frontend.encode` is injective on canonical monic presentations.

## License

Original files in this package are licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
