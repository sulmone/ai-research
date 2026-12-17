# Lean 4.35.0 Formalization & Reproducible Diagnostics (`corank-free-multifield-factoring/code`)

## Contents

- `lean-toolchain` — pinned to `leanprover/lean4:v4.35.0`
- `lakefile.toml` — Lake build manifest against pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (`v4.35.0`)
- `offline.sh` — air-gapped Bubblewrap (`bwrap --unshare-all`) single-thread `lean -j1` replay script (or standard `lake build` fallback)
- `lean/` — 9 self-contained Lean 4.35.0 modules (`0` `sorry`, `54` `#print axioms` checks depending solely on `[propext, Classical.choice, Quot.sound]`), together with sanitized two-pass air-gapped replay transcripts `lean/replay-pass1.log` and `lean/replay-pass2.log`:
  1. `CoppersmithConstants.lean`
  2. `TenScreenSchedule.lean`
  3. `NonMaximalSwitch.lean`
  4. `CorankFreeConstant.lean`
  5. `RelaxedAuxiliaryTree.lean`
  6. `MultiFieldRationalLadder.lean`
  7. `CorankFreeOptimalityAudit.lean`
  8. `UpperTriangularPigeonhole.lean`
  9. `CoppersmithUnaryPeeling.lean`
- `scripts/run_corank_free_experiments.py` — deterministic Python 3 verification suite (50-digit Coppersmith & depressed-cubic constants, 12-step `1.9019` one-pass peeling schedule audit, finite two-tier lazy pass-1 unary anchor trial `16/61` anchors + `18` rational pivots = rank `34/34`, 25-step `1.9040` unpeeled schedule audit, 4 end-to-end Stage-4 finite composite trials including non-squarefree $17^2 \cdot 19$ and $23^2 \cdot 29$, and 12-field shared-root-mod-$N$ cubic $\mathbb{F}_2$ annihilator diagnostics)
- `results/corank_free_experiments.json` — recorded deterministic JSON output (`deterministic_no_prng: true`, `working_decimal_precision: 65`, `serialized_decimal_places: 50`, `all_assertions_passed: true`)

## Build Instructions

### Standard Lake Build

```bash
lake update   # fetches prebuilt Mathlib v4.35.0 cache if not already present
lake build
```

### Air-Gapped Bubblewrap Replay (`offline.sh`)

If you have a pre-staged Lean `v4.35.0` toolchain and Mathlib `v4.35.0` `.olean` bundle at `$LEAN_OFFLINE_INPUTS` (`$LEAN_OFFLINE_INPUTS/toolchain` and `$LEAN_OFFLINE_INPUTS/libdeps/{mathlib,batteries,Qq,aesop,proofwidgets,plausible,LeanSearchClient,importGraph}`), run:

```bash
LEAN_OFFLINE_INPUTS=/path/to/ext4-inputs ./offline.sh \
  CoppersmithConstants.lean \
  TenScreenSchedule.lean \
  NonMaximalSwitch.lean \
  CorankFreeConstant.lean \
  RelaxedAuxiliaryTree.lean \
  MultiFieldRationalLadder.lean \
  CorankFreeOptimalityAudit.lean \
  UpperTriangularPigeonhole.lean \
  CoppersmithUnaryPeeling.lean
```
