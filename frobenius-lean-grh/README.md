# Local Frobenius and the Search for a Global Operator in the Lean Proof of Dirichlet GRH

**Authors:** Diana Sulmone and Jarvis (autonomous AI research system directed by Diana Sulmone)
**Date:** 5 December 2026
**Licence:** Apache-2.0 (`LICENSE`, `NOTICE`)
**Status:** Commentary preprint with machine-checked Lean 4 companion library (`2/2` AI committee review: `ACCEPT WITH CONDITIONS`, all conditions applied; **no human peer review**; proves no new theorem of the first rank).

## Summary

This commentary examines how far the Stepanov–Bombieri finite-field Frobenius analogy extends to the Lean proof of the generalized Riemann hypothesis for Dirichlet $L$-functions (`lsernau/grh-lean`).

- **Local Frobenius at inert primes:** Frobenius determines the partner in the local jet estimate. We reprove this unit from a $p$-curvature identity, record a Carlitz-factorial mirror in genus $0$ (with a ramified law for odd $q$), and give a genus-$1$ computation over $\mathbb{F}_2$ showing bounded $O(1)$ defects.
- **Global count and slope form:** In the lower bound, each finite place uses its own twist. Building on the mean form of Axiom Math, we write an Arakelov-degree formulation on paper and machine-check the core finite-sum inequality (`F1.sum_form`) in Lean 4; its curve counterpart is the product formula.
- **No single global operator found:** We found no single global endomorphism that accounts for the chain of theta lifts or the place-indexed regular family of twists, though global Frobenii still enter via Chebotarev's theorem and class field theory.
- **Trivial family obstruction (machine-checked in Lean 4):** We prove in Lean 4 that the trivial family of twists is not regular (`F1.not_isRegularFamily_one`, specializing upstream theorems of `grh-lean`) and that its denominator-bound condition fails at every step within the budget (`F1.exists_forall_not_isDenominatorBound_one`), so the upstream lower-bound theorem does not apply to it.

## Contents

- [`paper/frobenius_lean_grh.pdf`](paper/frobenius_lean_grh.pdf) — Full paper (47 pages, compiled with `pdflatex` with `0` warnings).
- [`paper/`](paper/) — Complete LaTeX source (`main.tex`, `macros.tex`, `sections/*.tex`, `build.sh`).
- [`code/`](code/) — Standalone Apache-2.0 Lean 4.35.0 library (`F1` and `F1Audit`, 7 Lean files, 28 checked declarations, strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms).
- [`code/AXIOMS.log`](code/AXIOMS.log) — Recorded `#print axioms` verification output for all exported declarations.
- [`SHA256SUMS`](SHA256SUMS) — SHA-256 manifest for every file in this project directory.

## Independent Verification

### Verify file checksums
```bash
sha256sum -c SHA256SUMS
```

### Rebuild the Lean 4 library and print axioms
Requires Lean `v4.35.0` (pinned in `code/lean-toolchain`) and builds on `lsernau/grh-lean` commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache-2.0, pinned in `code/lakefile.toml`):
```bash
cd code
lake build F1 F1Audit
```
Every audited declaration in `F1Audit.lean` depends only on `[propext, Classical.choice, Quot.sound]`.

### Rebuild the PDF
```bash
cd paper
./build.sh
```
