# ecdlp-barriers

**Model-relative barriers to a better subexponential ECDLP exponent from Boolean tensor contraction: mode weights and partial sums, with a reproduced parity obstruction.**

Author: Diana Sulmone. Produced by AI systems under her direction, coordinated by her self-hosted home AI system. GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2 reviewed the v3.3 additions in a separate round after their reviews of earlier versions. See "Provenance and AI disclosure" below.

**Version 3.3, 2026-11-28.** The proposed all-length endpoint and mixture ceilings fail. At length 32 the maximum endpoint sum over fully pinned states (identical row and column pins) is 383. A separate certificate places all five one-packet tapered witnesses in the $\mathbb Z_{(2)}$-span of zero-row columns.

**Changelog.** Version 3.1 passed three publication review rounds. Version 3.2 adds the packet length L = 16 to the parity section and corrects the attribution of prior work (see below); the additions passed one further committee round (READY AFTER MINOR FIXES from all three seats; fixes applied, answers in [`review/DEFENSE-ADD.md`](review/DEFENSE-ADD.md)). A later correction round, from an audit by an independent reviewer and amended by the same committee (27 November 2026), is recorded in [review/DEFENSE-HANDOFF.md](review/DEFENSE-HANDOFF.md).

The paper is [`paper/paper.pdf`](paper/paper.pdf) (PDF built from [`paper/paper.tex`](paper/paper.tex) with `sh paper/build.sh`; needs `latexmk` and a TeX distribution). The LaTeX is a faithful conversion of the Markdown note that the committee reviewed (version 3.1), with the subsequent revisions described below. That note is kept as [`review/note.md`](review/note.md), and [`paper/FIDELITY.md`](paper/FIDELITY.md) records the word-by-word comparison and lists every addition. The figure `paper/figures/barriers.pdf` is generated from `paper/figures/barriers.d2` with `d2 barriers.d2 barriers.pdf` (or from `barriers.svg` with `rsvg-convert -f pdf`).

## What this is

On the counting engines claimed by OpenAI and Anthropic in October 2026 (both unrefereed), index calculus solves ECDLP on prime-order curves over $b$-bit fields in expected time $2^{O(b/(\log b)^{1/4})}$. There are three natural routes to a better exponent. For two of them the note proves an obstruction inside a precisely stated model and lists the exits. The third route's obstruction (parity) was largely found earlier by others. The note reproduces it and adds a few extensions.

| Result | Route it addresses | Statement, in its model | Status |
|---|---|---|---|
| Barrier 1: mode weights | raise the engine rate $\alpha_E=1/2$ of OpenAI's Theorem D.1 | in a full packet, weight prefix sums (through the rank) of any integral linear mode scheme are capped by a linear list; every scheme enumerates $\ge2^{1.8M/\sqrt u}$ tuples per active node, even on $1/8$-dense packets (constant for D.1's own schedule only) | proved (paper); exact computations at $a=6,7$; the single-block Smith profile is prior work |
| Parity (Section 3; **mostly prior work**) | a cheaper mod-2 contraction | mod-2 aggregates never fix parity; any recovery on D.1's polynomial lattice needs a lift of order $MD_t/u'$; any aggregate recovery map on networks of fixed packet length $L\in\{4,8\}$ needs it too, and (by computation, version 3.2) at $L=16$ (full packets, $M=16P$, at a read node with $q_t\ge1$); additive recovery at $L\in\{4,8,16,32\}$ (at $L=16,32$: at a node of level $<u'$ on the certified schedule) | the lattice witness, the $L=8$ certificate, the exact content behind the fixed-$L$ pair and its fixed-$L$ conclusion are prior work; **$L=16$ computed** (v3.2), **$L=32$ additive bound from a computed certificate and Corollary 3.5** (v3.3); growing packet length in general is **open** |
| Barrier 3: partial sums | decomposition networks with $O(b)$ edges | seed-uniform, seed-local, support-exact networks need $\ge\frac12\sum_i\log_2\lvert Q_i\rvert$ wires under (H-loc) ((a) with covering, or (b)). Under (H-loc)(b), independent seeds and no genericity filter give $\lvert Q_i\rvert=r-1$ when $m\ge3$ and $r>2$, so the bound is $(m/2)\log_2(r-1)$ (the ePrint 2026/3020 address fails (b), so this gives no bound there); under (a) it is heuristically about $(m-1)b/2$ (unproved); R-oblivious chains need $\sum_j\log_2\lvert I_j\rvert$; with open-edge inputs, cut ranks cannot prove more than linear; for an explicit predicate on $O(b)$ input bits, $\omega(b)$ would be a new circuit lower bound | proved (paper); applies to ePrint 2026/3020's address only under a local-attachment hypothesis; a general lower bound for the counting task is open |

[![Routes, barriers and exits](paper/figures/barriers.svg)](paper/figures/barriers.svg)

*Figure 1 of the paper: the three routes, the result recorded for each, and the exits each model leaves open. Source: [paper/figures/barriers.d2](paper/figures/barriers.d2).*

None of these is a lower bound for ECDLP. The results are lower bounds only inside the stated models. The engine algorithms they analyze have asymptotic running-time bounds, with enormous and inexplicit constants, and demonstrate no concrete speed-up at any specified key size. Their application to D.1 depends on the unrefereed construction as printed.

Related packages in this repository:

- [`../ecdlp-every-curve/`](../ecdlp-every-curve/): the positive results. Discrete logarithms on every curve and cofactor at the same rate, and the parity-oracle reduction that motivates Section 3 of the paper.
- [`../grh-lean-consequences/`](../grh-lean-consequences/): the Lean development.

## Related work and what is new here

This section summarizes [`NOVELTY.md`](NOVELTY.md) (search of 2026-11-27, revised after publication review round 1) and Section 7 of the paper. Confidence is high for the overlaps found and medium for "appears new". For version 3.2 all 1230 notes of the main prior repository were screened (mostly by a locally hosted open-weight model, often from excerpts, with statement-level checks of every overlap and a committee review of the verdict; see NOVELTY.md); the literature on the October 2026 engines is weeks old.

**Closest prior work.**

- **`1337isnot1337/integer-factoring`** ([github.com/1337isnot1337/integer-factoring](https://github.com/1337isnot1337/integer-factoring), Apache-2.0, AI-assisted notes read at head `1b331929bb774ae8dcb8f50cdd10a3243b7c649f`, notes dated 2026-10-30 and 2026-10-31). It has the tapered Hermite witness [INT-H], parity-versus-count thresholds [INT-D], single-packet vanishing results [INT-A], [INT-T], an $L=8$ network certificate for the tapered witnesses [INT-8], and the 2-adic Smith exponents of one same-tile Cauchy block with a mode-count theorem [INT-S]. Cited from version 3.2: the exact content of the diagonal entry $W_{xx}$ (our Lemma 3.1) and its packet powers, with a precision witness for every $L$ for the *exterior* lift (not D.1's Boolean lift) [INT-E]; the exhaustive $L=4$ bound 11 for all binary tensor pairs with odd contraction and the $O(L\log L)$ question [INT-U]; the sharp $L=8$ visibility for a point row and a normalized signed affine-code column [INT-V]; and the one-class Smith profile for all sizes, all primes and entrywise Cauchy powers [INT-CP], [INT-CF].
- **Tulsyan** (Hexagon 2611.00149v1): cut-rank barriers for local networks of the counting engines, and the meta-point that no unconditional shared-bit bound is possible without separating P from P^#P. It does not treat elliptic curves, expanders or partial sums.
- **Majdoddin** (arXiv:2610.41622v1, Remark 2.9) and **Dias–Lima** (arXiv:2611.00517v1): a similar meta-barrier for signed network sums; a lower bound on the running time certified by D.1's own proof, and the zero-data argument for the clause-product scheme.
- **Vandebroek**: explicit constants for the engines; he changes the constant by $\sqrt2$, not the exponent.
- **Kaarelson v2**, **Bochum v0.2** and **ePrint 2026/3020** build $O(mb)$-edge networks and state no lower bound.

**What is not new (negative findings).**

- **The parity part (Section 3) is mostly prior work.** The polynomial-lattice witness, parity versus count, and network membership at $L=8$ are in the notes above. Our Lemma 3.1 is weaker than [INT-A] and [INT-T] inside one packet, and it is exactly the case $I=\{x\}$ of [INT-E]'s content formula (attribution corrected in version 3.2). Proposition 3.6's fixed-$L$ conclusion also follows from [INT-T]. We missed [INT-8] in version 1; the reviewer Astra found it.
- **Barrier 1's single-block Smith profile is prior work** [INT-S], [INT-CP], [INT-CF], and the single-class closed form is a classical Cauchy-determinant computation.
- Lemma 4.1 (the flattening bound) is standard; the meta-point of Proposition 4.5 also appears in Majdoddin and Tulsyan.

**The gap it fills, and what appears new.**

- **Barrier 1:** scheme-independent statements. Cauchy–Binet majorization over every integral linear mode scheme of D.1 (Cauchy–Binet prefix bounds as a tool also appear in the repository's factoring notes, for other objects, e.g. `multichannel-rectangular-cofactors.md` line 35), the whole-block cap through the union formula (which [INT-S] explicitly leaves out), and the $2^{1.8M/\sqrt u}$ bound for every scheme with per-row pruning on $1/8$-dense packets.
- **Parity, the next length $L=16$ (version 3.2; we compute):** on networks with full packets of length 16 ($M=16P$), (i) any aggregate recovery map, additive or not, needs $p_t>35MD_t/256$ at some node that it reads, with $q_t\ge1$ (a pinned pair found by an exhaustive search over all $2^{16}$ packet states; $p_t>79MD_t/256$ for $u'=1$ if the map reads only odd nodes), and (ii) the tapered witnesses for $u'=1,\dots,4$ lie in the span of all $2^{16}$ real one-packet column polynomials (an exact 2-adic Hermite-form certificate), so additive D.1-shaped recovery needs $p_t\ge MD_t/(4u')$ at some node of level below $u'$, on that schedule, for every $M=16P$. The value 79 already follows from the prior alternating packet [INT-A]; the exhaustive optimality, the all-level value 35 and the mixture certificate are new. The method of (ii) is the fixed-row jet-module method of the prior $L=8$ certificate [INT-8], implemented here as a two-modulus Hermite form. The growing-length problem remains open.
- **Fully pinned endpoint contents (v3.3).** At $L=4096$ the two contents are 54,881 and 54,882, totaling 109,763 against a proposed bound of 106,495. At $L=8192$ they are 118,077 and 118,080, totaling 236,157 against 229,375. At each length, repeating the same state exceeds the proposed per-packet ceiling at both endpoints. At $L=32$, only the two alternating states reach the maximum pair sum of 383. Their equal mixture attains the sharp ceiling of 191.5 for complete local polynomials. [States and verification](code/v33/README.md)
- **Zero-row membership at $L=32$ (v3.3).** A basis of 2,017 genuine columns from 4,096 sampled states spans all integral monomials through degree 2,016 and all five tapered witnesses over $\mathbb Z_{(2)}$. The sampled jet lattice has index $2^{63580}$ and largest Smith exponent 201. Positive membership transfers to all column states. The full-family index remains open. Corollary 3.5 propagates the witnesses to $M=32P$ on the certified additive schedules. [Certificate and replay](code/v33/README.md)
- **Parity (small additions):** the equal-aggregate pair inside any packing (Corollary 3.2); additive recovery needs only the span of real networks (Proposition 3.4); Corollary 3.5 carries a one-packet certificate to any number of packets, so the lift holds for every $M$ at packet lengths 4 and 8; Proposition 3.6 (supplied by the reviewer Astra; its conclusion also follows from [INT-T] and its exponent is in [INT-E], so what is ours is the Boolean pin realization on real networks); the $L=4$ multi-packet computations. **The lift for packet length growing as in D.1 stays open** for D.1's Boolean lift, in the prior notes and here ([INT-E] settles it for the exterior lift).
- **Barrier 3 appears new as stated:** Theorems 4.2 and 4.3 (seed-local and R-oblivious-chain bounds for elliptic-curve decomposition networks), Theorem 4.4 (the expander ceiling for open-edge inputs), and the corrected Proposition 4.6. We found none of these elsewhere.

## Contents

| Path | What it is |
|---|---|
| `paper/paper.tex`, `paper/refs.bib`, `paper/paper.pdf` | the paper: models, theorems, proofs, computations, exits, prior work, disclosure, references |
| `paper/figures/barriers.d2`, `paper/figures/barriers.svg`, `paper/figures/barriers.pdf` | overview figure (D2 source and renderings) |
| `paper/FIDELITY.md`, `paper/fidelity_check.py` | check that the LaTeX text equals the reviewed note |
| `code/` | all computations, with `run_all.sh` (runs and compares) and `compare.py`; `code/README.md` maps script comments to theorem numbers |
| `code/L16/` | the $L=16$ computations of version 3.2, with `run.sh` (about 4 minutes on 8 cores, PARI/GP 2.15 needed) and `README.md` |
| `code/v33/` | reproducible endpoint witnesses, exhaustive length-32 pair scan, and length-32 membership certificate |
| `code/*/recorded/` | outputs of the original runs |
| `code/*/out/` | outputs of the fresh re-run recorded in `CHECKS.md` |
| `CHECKS.md` | commands, versions, timings and the comparison of fresh and recorded outputs (all match after the documented normalization; one recorded file lacks a later-added column) |
| `review/DEFENSE-R1.md`, `review/DEFENSE-R2.md`, `review/DEFENSE-R3.md`, `review/DEFENSE-ADD.md`, `review/DEFENSE-HANDOFF.md`, `review/DEFENSE-RELEASE.md` | objections of the publication review rounds, of the round on the version 3.2 additions, of the correction round and of the final release review, with our answers |
| `review/note.md` | the Markdown note as the committee reviewed it (version 3.1); the paper is its LaTeX form |
| `NOVELTY.md` | prior-art search: what is known, what appears new |
| `LICENSE`, `NOTICE`, `AUTHORS.md` | Apache License 2.0; notices; author |

## Reproduce

```sh
bash code/run_all.sh      # about 9 minutes, 3 cores; exits nonzero on any failure or mismatch
```

The $L=16$ computations of version 3.2 run separately (they need PARI/GP 2.15 as `gp` and a few GB of memory per process):

```sh
bash code/L16/run.sh      # about 4 minutes with 8 cores (L16_JOBS); exits nonzero on any failure or mismatch
```

This needs Python 3 and [uv](https://github.com/astral-sh/uv). uv fetches the pinned versions cypari2 2.2.9, python-flint 0.9.0 and numpy 2.5.5 for the scripts that need them. Every script is deterministic (fixed seeds). The discrete results are exact: counts, Smith exponents, ranks over $\mathbb Q$ and $\mathbb F_2$, lattices and the recorded witnesses use integer, rational, PARI/GP or FLINT arithmetic. Some reported values are floating-point summaries, not exact results: the eigenvalue estimate in `code/partial_sums/expander.py`; logarithms and rounded parameters in `code/partial_sums/` (for example, `scaling.py` rounds block sizes such as $r^{1/m}$ and reports rounded $\log_2$ sizes); the sampled means of `code/modes/subset_bound_check.py`; and the ratios $\ln N(p)/\sqrt{Vp}$ of `code/modes/tuple_counts.py`.

The three v3.3 commands run separately. Use Python with NumPy and python-flint for the witnesses and membership checks. The exhaustive scanner requires little-endian x86-64 with AVX-512F and AVX-512CD, and GCC with OpenMP. It has no portable scalar implementation. A binary compiled on a supporting CPU can raise an illegal-instruction error on another CPU. [Commands and exact dependencies](code/v33/README.md)

```sh
bash code/v33/run.sh witnesses
bash code/v33/run.sh endpoints
bash code/v33/run.sh membership
```

## Provenance and AI disclosure

- **Author and responsibility.** Diana Sulmone directed the work and chose the questions. She makes the publication decision and takes responsibility for each version she releases. She did not check every paper-only step line by line; those steps were checked by the process below, not by a human referee.
- **Coordination.** The author's self-hosted home AI system coordinated the work. It assigned research jobs, ran the checks, kept the logs, and ran the review committee.
- **Who did what.** Through version 3.2 the mathematics, code and text were produced by Claude models by Anthropic. Claude Opus 5.5 was the research lead. Claude Sonnet 5.5 and Claude Haiku 5.5 worked as readers, referees and sub-agents. A locally hosted open-weight model (GLM-5.3-Flash) gave drafts and second opinions. For version 3.3, OpenAI's GPT-6.2 Astra, through Codex, found the counterexamples, wrote the exhaustive scan and the membership certificate, and prepared the revised text and replay scripts. A separate project agent wrote the direct row-polynomial check.
- **Machine checks.** No proof here is machine-checked; this package has no Lean. The discrete counts, ranks, lattices and witnesses are exact; the eigenvalue estimate, the rounded logarithms and parameters, the sampled means and the ratios listed under "Reproduce" are floating-point summaries. They were re-run from a clean state with automatic comparison ([`CHECKS.md`](CHECKS.md)), including the $L=16$ computations of version 3.2.
- **Review committee.** Independent AI reviewers examined the work like a thesis defense. The author's side answered each objection in a defense table (accepted, accepted in part, or refuted with evidence) and revised. Through version 3.2 the authoring and reviewing models were distinct. Reviewers also originated some content (Astra's counterexamples to Proposition 4.6, its pinned pair behind Proposition 3.6 and the additivity example of §3.1); that content had reduced independent review, and the other seats checked it.
  - *Working results.* GPT-6.2 Astra (OpenAI, through Codex, with read-only file access) and Gemini 4 Carbon (Google, text only) reviewed them in two rounds on 2026-11-27. Their verdict was "holds with named gaps": the Barrier 1 constant holds for D.1's schedule only; the parity lift on growing-length networks is open; Barrier 3 reaches the 2026/3020 address only under the local-attachment hypothesis, and a general counting-task bound is open.
  - *Publication round 1.* Astra, Carbon and Claude Fable 5.2 (Anthropic) reviewed this package. Publication rounds 2 and 3: the same three seats. In round 3 Carbon ruled the package ready, and Astra and Fable ruled it ready after minor fixes, which version 3.1 applies.
  - *Version 3.2 addition ($L=16$).* It comes from a further internal research job, whose result Astra and Fable reviewed (no blocking error; Astra re-ran the final merge of the certificate). The version 3.2 additions (the $L=16$ results and the attribution corrections) then went through one further round with Astra, Carbon and Fable: all three ruled READY AFTER MINOR FIXES, and the fixes are applied ([`review/DEFENSE-ADD.md`](review/DEFENSE-ADD.md)). Every objection is answered in [`review/DEFENSE-R1.md`](review/DEFENSE-R1.md), [`review/DEFENSE-R2.md`](review/DEFENSE-R2.md) and [`review/DEFENSE-R3.md`](review/DEFENSE-R3.md).
  - *Correction round (27 November 2026).* An independent AI reviewer's audit, checked and amended by the same three seats: [`review/DEFENSE-HANDOFF.md`](review/DEFENSE-HANDOFF.md). Final release review of the repository: [`review/DEFENSE-RELEASE.md`](review/DEFENSE-RELEASE.md).
  - *Version 3.3.* At length 32 the pathway pilot computed the positive-endpoint first-coefficient bound. The successor review derived the negative-endpoint bound and established the sharp pair maximum. The independent `s33-pairsum` scan recovered the maximum, found the next score (255 on 32 masks) and produced the full pair-sum histogram. On 28 November 2026, Astra, Carbon and Fable reviewed the v3.3 additions in a separate pre-release round. All three requested minor fixes. The Astra seat used the same model as the Codex authors. The scope corrections in the earlier audit came from an unnamed independent AI reviewer, run under a person's direction; not a human referee report. [Contributions and reproduction](code/v33/README.md)
- **What is not established.** No human referee has checked the paper-only arguments. Every statement about D.1's interior is conditional on OpenAI's unrefereed Appendix D as printed.
- **Prior art.** See [`NOVELTY.md`](NOVELTY.md). Most of the parity section was found earlier by others, including an $L=8$ network certificate. Barrier 1's single-block Smith profile was also found earlier.

## License

Apache License 2.0. See `LICENSE` and `NOTICE`.
