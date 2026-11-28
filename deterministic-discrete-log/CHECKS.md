# Release checks

The package has two Lean environments. The counting project uses Lean 4.33.1. The restricted notes use Lean 4.35.0. The six PDFs are paper proofs. Their clean text rebuilds check the documents, while the Lean checks apply to the declarations listed below. [Counting modules](code/counting/modules.txt) · [Restricted notes](notes/README.md) · [Conditional proof](review/conditional-replay.md)

## Reproduce

Run the following from the project root on x86-64 Linux. The driver starts fresh temporary or user-named output directories. It uses Bubblewrap inside an empty network namespace. Set the paths in the table to absolute paths before running the relevant mode. The root driver requires x86-64 Linux, Bash, GNU coreutils, diffutils, Bubblewrap, and util-linux with unprivileged user and network namespaces. The paper and note fixtures require Python 3.10 or later, PARI/GP, pdfLaTeX, latexmk and Poppler in the stated Debian layout. The Lean modes also need Git and the specified toolchains and caches. [Verification driver](code/verify.sh) · [Counting build](code/counting/) · [Note driver](notes/replay.sh)

| Environment variable | Value |
|---|---|
| `NOTES_TOOLCHAIN` | Lean 4.35.0 installation, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. |
| `NOTES_PACKAGES` | Directory of prebuilt package checkouts containing `mathlib` at `56a005855ea17e0b0958f73ec801ae140b0a1679`, with its pinned dependencies. |
| `LEAN_TOOLCHAIN_DIR` | Lean 4.33.1 installation, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. |
| `MATHLIB_PACKAGES` | Prebuilt package checkouts for the [counting manifest](code/counting/pins/lake-manifest.json). Mathlib is at `0df444a360eaa60ab8c11dca51a86af692955474`. |
| `FORMALPEDIA_OBJECTS` | Reconstructed dependency objects for the pinned Formalpedia export. The driver checks all 785 hashes. The [bootstrap](code/counting/dependencies.sh) can build this cache from the public checkout. |
| `REPLAY_OUTPUT` | New output directory for the counting replay. Use a new name on each run. |

```sh
sha256sum --quiet --check SHA256SUMS
./code/verify.sh all
```

The `papers` mode runs the bundled finite checks and rebuilds all six PDFs. The `notes` mode runs the three Lean proofs for the restricted notes. The `counting` mode rebuilds the counting modules and runs their named kernel checks. For a first counting run without a Formalpedia object cache, follow the [counting project's bootstrap instructions](code/counting/README.md). It checks public source hashes before applying the pinned edits. It uses the prebuilt Mathlib libraries. [Reconstruction files](code/counting/pins/) · [Public Formalpedia revision](https://github.com/prove2me/formalpedia/tree/627eb1723e317cb70e78faccd41396ac0f5287d4)

## What was checked

| Material | Check and evidence |
|---|---|
| One-sixth paper | One independent AI source audit and all three AI committee seats accepted the conditional deduction. A separate release-text round requested clearer hypotheses, initialization and source attribution. The integrated explanations of factor coverage and the grouped prefix separator were added after the original audit. The paper identifies the application of LZR Lemma 5.2 to the enlarged bipartite graph. Lean coverage ends at existence of a short factor tuple. No end-to-end Lean theorem or human peer review covers the one-sixth bound. [Paper](paper/one-sixth.pdf) · [Source](paper/one-sixth.tex) · [Roles](AUTHORS.md) |
| One-sixth finite controls | All three Python outputs matched their reference logs byte for byte in an offline Bubblewrap run. The controls cover 64 endpoint sums, 276 admissible vectors and 33 rejected codes. The literal packet test covers 256 port assignments and 74 valid codes. The padding test covers eight incidence cases and 4,096 ceiling cases. The edited PDF rebuilt with matching extracted text. [Programs and reference logs](code/one-sixth/) · [Paper driver](paper/verify.sh) |
| Revision 3 | All three Python outputs matched their reference bytes. They cover three small prime fields, 343 digit tuples, four symbolic schedules and 12,336 interpolation cases. The released TeX rebuilt with matching PDF text. The release preparers also report matching the extracted text of an earlier manuscript and its PDF before editing the credits and review summary. [Controls and logs](paper/checks/) · [Paper driver](paper/verify.sh) |
| Polynomial-space refinement | The independent finite control compares 57,337 prefix–residue counts and reconstructs an 80-bit jet from 14-bit scalar calls. One AI audit checked the time and space argument on paper. [Audit](review/polynomial-space.md) · [Control](paper/checks/polyspace.py) · [Output](paper/checks/polyspace.log) |
| Four related notes | Six finite-check logs and one table of directions matched byte for byte. All four PDFs rebuilt in two passes with matching extracted text. The isolation checks include the negative 8,000-case result and a separate three-pin certificate. [Outputs, per-note sources and commands](notes/README.md) |
| Lean components | All 30 staged Lean modules compiled from fresh copies, 27 in the counting project and three in the notes. Each compiled module received an individual named `leanchecker` run. The axiom sweeps cover 234 theorem declarations in five kernel and packet modules and 289 in seven one-step modules. These and the individually printed results report subsets of `propext`, `Classical.choice` and `Quot.sound`. The release records compiler and checker outputs. [Counting modules](code/counting/modules.txt) · [Counting logs](code/counting/logs/) · [Run bounds](notes/runs/lean.log) · [Projection](notes/projection/lean.log) · [Cycle lemma](notes/barriers/lean.log) |
| Conditional root | A new release check applies the reconstructed root to the public theorem type while retaining the Appendix D argument. The shipped ledger records an earlier build of 786 project modules and 30 comparison fixtures, with 816 successful compiler exits and one successful named root check. The current replay checks the published root type against 785 hash-pinned dependencies. The packaged pilot log records six matching object builds. [Source and object ledger](review/conditional-replay.tsv) · [Scope](review/conditional-replay.md) |
| CRT notes under comparison | The release preparers report matching both external manifests, 672 image checks and four symbolic lengths for the first note, and 36 configurations with 19,956 rejected mixed tuples for the second. This package gives the model comparison and two text digests. The second note remains under review. [Source fingerprints and model comparison](review/crt-models.md) |
| GPL coverage client | The authors report an earlier Lean 4.34.1 replay of five GPL-dependent coverage modules. This package states its endpoint and gives the paper’s cutoff comparison. The client sources and logs are outside this release. [Precise endpoint and review](review/prime-field.md) |

The release preparers report using four CPUs for the earlier snapshot, a 24 GiB limit, zero swap and serial Lean invocations. The previous full Lean run used two CPUs, a 16 GiB limit, zero swap and serial Lean invocations. Set resource limits outside the driver. Use prebuilt packages for the specified revisions. The counting run reuses 785 hash-checked Formalpedia objects and rebuilds the release modules. The one-sixth release ran the papers driver on two CPUs under an 8 GiB memory cap with zero swap. It rebuilt all six PDFs with matching extracted text. SHA256SUMS covers every other file in the release. [Digests](SHA256SUMS)
