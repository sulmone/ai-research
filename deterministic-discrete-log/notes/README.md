# Restricted results for prime-field discrete logarithms

These four notes examine the label equations in Stage II of Liu, Zhang and Ren. A cut adds a true equation that excludes some possible labels. Several tests find such a cut on specified families. A uniform finder for all inputs remains open. Three AI committee members reviewed the run, projection and barrier notes. All four note title pages credit Diana Sulmone and Astra (GPT-6.2 Astra). Diana directed the AI systems. The notes identify additional contributions where they enter. No human referee has reviewed the notes. [Source algorithm](https://eprint.iacr.org/2026/3020) · [Contributors](../AUTHORS.md)

| Note | What the argument establishes | Exact or formal check |
|---|---|---|
| [Runs in hash-address order](runs/note.pdf) · [TeX](runs/note.tex) | Under the counting premise, one search finds a direction with few jumps or certifies its absence. A separate test on the initial coset bounds every later cut when it passes. A verified cut at 101 destroys the sole one-jump position while leaving all 100 target labels possible. | [Exact checker](runs/check.py) · [Fifth-power checker](runs/power_fixture.py) · [Finite log](runs/checks.log) · [Lean run-count bound and inheritance](runs/RunBounds.lean) |
| [Prime-torsion projections](projection/interface.pdf) · [TeX](projection/interface.tex) | A singleton projection on order-two directions can coexist with 6,144 possible target labels. A public root reduces the remaining prime-power problem by one digit. The conditional time bound requires an affordable finder on the resulting auxiliary targets, as well as the counting premise. | [Exact checker](projection/check.py) · [Finite log](projection/checks.log) · [Lean integer identity](projection/RootCertificate.lean) |
| [Three limits on Stage II shortcuts](barriers/barriers.pdf) · [TeX](barriers/barriers.tex) | Swapping two dense blocks can change uniqueness while preserving every product count. Block order changes the selected rows. Permuting fixed pins preserves their intersection. Separate bounds cover standalone lookup tensors over the specified truncated ring and searches restricted to few changed slots. An integer moment filter gives a conditional escape when a suitable direction and narrow lifts are available. The swap for the source's sparse schedule remains open. | [Swap checker](barriers/checks.py) · [Moment checker](barriers/moments.py) · [Fixture log](barriers/exact-checks.txt) · [Moment checks](barriers/moment-checks.txt) · [Lean cycle lemma](barriers/TwoHoles.lean) |
| [Isolation at known-exponent targets](isolation/note.pdf) · [TeX](isolation/note.tex) | A nonzero Boolean evaluation yields a true row by pinned counts. Small-bias isolation **failed** for the tested weights. The packed-index rule gave zero unique minima in 8,000 cases at 101. At 12,289, two explicit directions had at least 522 tied minima at every anchor. Constructing an affordable hitting family remains open. | [Exact checker](isolation/check.py) · [Finite log](isolation/check.log) · [Direction table](isolation/directions-101.tsv) · [Whole-slot pin-depth check](isolation/pin-depth.log) |

The isolation note also gives the reviewer system's separate sharp pin-depth example. Two fixed slots leave a cancellation modulo two for every target. Three slots expose the direction. This applies to one admissible seed and one aggregation rule. [Proof](isolation/note.tex) · [Independent fixture calculation](isolation/pin_depth.py)

## Reproduce the notes

From this folder, run the following. The driver uses a fresh temporary directory for each mode and compares the results with the files in each note. [Driver](replay.sh)

```sh
./replay.sh finite
./replay.sh papers
./replay.sh lean
```

The finite checks need Python 3.10 or later. The run-bound check calls the PARI/GP executable `gp` through its text interface. Install it separately. The paper checks need pdfLaTeX with the listed TeX packages and Poppler's `pdftotext`. Each PDF is built in two passes and compared by extracted text. [Run-bound checker](runs/check.py) · [Driver](replay.sh)

For the Lean check use Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Use Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679` and its pinned dependencies. Put this toolchain's `lean` and `leanchecker` on PATH. Set LEAN_PATH to the colon-separated prebuilt library directories for Mathlib and its dependencies. Use absolute paths, since the driver changes directory. Every module is compiled from source and then checked individually with `leanchecker -v ModuleName`. The three formal proofs cover the lemmas named in the table. The algorithmic results and their complexity bounds are paper arguments. [Mathlib revision and dependency lock](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) · [Run bounds](runs/lean.log) · [Root identity](projection/lean.log) · [Cycle lemma](barriers/lean.log)
