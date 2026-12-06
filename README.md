# ai-research

Public research notes, code and Lean formalizations, produced with AI systems and checked before release.

Each project lives in its own folder with its own README, status and checks. Nothing here is peer-reviewed unless a project says so.

## Synopsis

**What we investigated.** The work began as a review of two public claims from late 2026.

- **IACR ePrint 2026/3020** (Liu, Zhang, Ren): a *deterministic* subexponential algorithm for discrete logarithms on prime-order elliptic curves, in time 2^{O(b/√log log b)} for b-bit fields. It rests on an unrefereed "counting engine": OpenAI's Theorem D.1 (Appendix D of "The Exponential Time Hypothesis is False"). Anthropic's engine statements (E) are a second such engine, also unrefereed. Two randomized algorithms use these engines: Bochum (Akshima et al., v0.2) and Kaarelson (v2).
- **grh-lean** (`lsernau/grh-lean`): a public Lean 4 proof of GRH for Dirichlet L-functions.

We asked two questions. How far do the engine-based algorithms reach, and where do they stop? And what does a machine-checked GRH buy for classical algorithms that assume it?

[![How the projects relate](docs/figures/projects.svg)](docs/figures/projects.svg)

*How the projects relate. The five green projects received committee review. Blue: `rigorous-factoring`, audited by a separate AI agent system. White: `independent-replays`, which has no separate committee verdict. The dashed box shows the separate GPL-3.0 bridge, published in `ai-research-gpl`. It supplies the subgroup bound at C = 21/5 and keeps the C = 1100 theorems. Source: [docs/figures/projects.d2](docs/figures/projects.d2) (render with `d2 --theme 0 --pad 20 projects.d2 projects.svg`).*

**What each project contributes.**

- [`ecdlp-every-curve/`](ecdlp-every-curve/) extends the D.1-based randomized and deterministic results to every elliptic curve over a prime field of characteristic greater than three. It also gives a different randomized proof on Anthropic's engine, where Kaarelson v2 already covered every curve.
- [`ecdlp-barriers/`](ecdlp-barriers/) shows, inside stated models, why three natural routes to a *better* exponent stall.
- [`grh-lean-consequences/`](grh-lean-consequences/) gives Lean conditional reductions, with explicit analytic hypotheses, from grh-lean toward primitive roots and Miller witnesses, and formalizes standalone steps of ePrint 2026/3020.
- [`rigorous-factoring/`](rigorous-factoring/) applies machine-checked RH and Dirichlet GRH to classical integer factoring. With the corrected KeyBreak estimates, its paper proofs give a fixed-input expected bit bound of $L_N[1/3,2.495]$ (two-width supplement, AI-audited and not peer reviewed; the main paper's more-reviewed Theorem 1 gives $L_N[1/3,2.510]$).
- [`deterministic-discrete-log/`](deterministic-discrete-log/) gives an **unconditional** uniform deterministic algorithm for least discrete logarithms in every explicitly presented finite field in time 2^{O(b/√log b)} and polynomial space, with an end-to-end Lean 4.33.1 proof (`97` Apache-2.0 Path B modules above Anthropic's `597`-module Apache-2.0 ETH formalization; strictly standard axioms, zero GPL).
- [`elliptic-interval-sums/`](elliptic-interval-sums/) proves unconditional size, additive-energy, inverse-polylogarithmic sumset-coverage, and exact factorial leading-term estimates on a natural density-one set of reduction primes for short elliptic-curve intervals on a fixed integral Weierstrass model, accompanied by a 100% unconditional end-to-end 67-file Apache-2.0 Lean 4.35.0 formalization of Theorems 1–3 and critical corollaries (31 checked top-level theorems including 5 unconditional end-to-end paper theorems strictly under `[propext, Classical.choice, Quot.sound]`, `0` sorry, `0` custom axioms, `0` GPL).
- [`frobenius-lean-grh/`](frobenius-lean-grh/) is a commentary preprint (*Local Frobenius and the Search for a Global Operator in the Lean Proof of Dirichlet GRH*) examining how far the Stepanov–Bombieri finite-field Frobenius analogy extends to `lsernau/grh-lean`, with a companion Apache-2.0 Lean 4.35.0 library (`F1`, 28 checked declarations under standard axioms) proving that the trivial twist family is not regular and verifying the core finite-sum slope inequality.
- [`independent-replays/`](independent-replays/) reports independent Lean replays of four existing proofs, including the GPL bridge at constant 21/5.
- [`lean4lean-tilttheory/`](lean4lean-tilttheory/) is a tooling fix that lets an independent Lean kernel checker check one large definition.

**Implications, stated with their limits.**

- **The ECDLP running-time bounds are conditional.** They assume unrefereed counting-engine results, and Part II of `ecdlp-every-curve` also relies on the proofs in ePrint 2026/3020. The bounds are asymptotic, with enormous and inexplicit constants, and demonstrate no concrete speed-up at any specified key size.
- **The conditional time bounds accommodate arbitrary cofactors.** Both algorithms find logarithms for targets in the subgroup generated by the base point. The deterministic algorithm also decides subgroup membership. Parity counts suffice for the randomized algorithm. On Anthropic's engine the randomized every-curve result was already known (Kaarelson v2); on OpenAI's D.1 and in the deterministic setting, our search found no earlier treatment.
- **The barriers concern specific models.** `ecdlp-barriers` proves model-relative barriers for raising the engine rate and for decomposition networks with O(b) edges, and reproduces a parity obstruction that others found first. None of these is a lower bound for ECDLP; each model lists its exits.
- **The Lean core records the analytic inputs needed for primitive roots and Miller witnesses.** Package A (`grh-lean-consequences`) still takes explicit analytic hypotheses. The separate GPL-3.0 bridge [grh-lean-bach-bridge](https://github.com/sulmone/ai-research-gpl/tree/main/grh-lean-bach-bridge) uses grh-lean and ankeny-grh to prove the subgroup bound at C = 21/5. Lean’s kernel checks certificates for the small moduli. The proof uses only the standard Lean axioms. The bridge gives primitive roots for primes, Miller witnesses for odd composites, and a deterministic primality test proved correct for odd n > 1. It keeps the C = 1100 theorems. Package A’s own subgroup-based Miller declaration still requires C = 2. On a second route, DirichletSmoothing extends estimates from ankeny-grh and erdos-985 to all characters and real cutoffs. So the bridge supplies three things: the subgroup bound at C = 21/5, its Miller-witness consequence, and the all-character smoothed estimate. It does not discharge package A’s other stated hypotheses: Bach's 1997 Lemma 2.1 (`PrimRoot.BachLemma21`) and the two logarithmic-derivative steps of the skeleton route stay open, as package A's theorem-by-theorem table shows. Package A keeps its original code and Apache-2.0 license. See [the Lean project’s evidence and scope](grh-lean-consequences/README.md).
- **A small source change can make independent kernel checking feasible where it ran out of memory.** `lean4lean-tilttheory` documents one such change, for one definition.

## Projects

### [`ecdlp-every-curve/`](ecdlp-every-curve/): discrete logarithms on every elliptic curve and cofactor

The paper shows that, given a counting engine, discrete logarithms on *every* elliptic curve over F_p with p > 3, for every base point and every cofactor, take subexponential time. Part I is a Las Vegas algorithm at Bochum's rate 2^{O(b/(log b)^{1/4})} that needs only the parity of the counts. Part II extends the deterministic algorithm of ePrint 2026/3020 to every curve, with a membership decision. It also proves, with no engine, that with dense factor bases (|F_1 + ⋯ + F_m| ≥ 7|G|/8) the paper's unmodified congruences are feasible exactly when ⟨P⟩ is a direct summand. Selected finite steps are proved in Lean (Section 7 in `ecdlp-every-curve/code/lean/`, and other standalone steps in `grh-lean-consequences/`), and the finite checks are re-run scripts; every other step is a paper proof. The running-time results are conditional on unrefereed engine statements (OpenAI's D.1, a parity form of it, or Anthropic's (E)), and Part II also on ePrint 2026/3020. **Status: reviewed; the committee converged after two pre-publication rounds (ready after minor fixes, applied), reviewed the version 1.3 additions in a further round, and checked the correction round of 27 November 2026 (see its README).**

[README](ecdlp-every-curve/README.md) · [paper (PDF)](ecdlp-every-curve/paper/paper.pdf) (PDF built from [`paper/paper.tex`](ecdlp-every-curve/paper/paper.tex)) · [code](ecdlp-every-curve/code/)

### [`ecdlp-barriers/`](ecdlp-barriers/): barriers to a better subexponential ECDLP exponent

The paper examines three natural routes to a better exponent than 2^{O(b/(log b)^{1/4})} on the same engines. For raising the engine rate of D.1 (Barrier 1, mode weights) and for decomposition networks with O(b) edges (Barrier 3, partial sums), it proves an obstruction inside a precisely stated model and lists the exits. For the parity route it reproduces an obstruction that was mostly found earlier by others, and adds a few extensions; the case of growing packet length is open. All proofs are paper-only. The computations are re-run by script. The discrete counts, ranks and witnesses are exact; an eigenvalue estimate and some rounded logarithms, means and ratios are floating-point summaries. Every statement about D.1's interior is conditional on OpenAI's unrefereed Appendix D as printed, and none of the results is a lower bound for ECDLP. Version 3.3 (28 November 2026) shows that the proposed all-length endpoint and mixture ceilings fail. At length 32 the maximum endpoint sum over fully pinned states is 383, and a separate certificate places all five one-packet tapered witnesses in the $\mathbb Z_{(2)}$-span of zero-row columns. **Status: AI committee reviewed, including separate rounds for the version 3.2 and version 3.3 additions and a check of the correction round of 27 November 2026 (see its README).**

[README](ecdlp-barriers/README.md) · [paper (PDF)](ecdlp-barriers/paper/paper.pdf) (PDF built from [`paper/paper.tex`](ecdlp-barriers/paper/paper.tex)) · [code](ecdlp-barriers/code/)

### [`grh-lean-consequences/`](grh-lean-consequences/): conditional reductions toward consequences of GRH, in Lean 4

Lean 4 proofs of conditional reductions toward classical consequences of GRH for Dirichlet L-functions (deterministic primitive roots mod p, small Miller witnesses), connected to grh-lean and to Rudich–Rousseau's Lean factoring machine, and Lean proofs of standalone algebraic and combinatorial steps of ePrint 2026/3020. The released primitive-root and Miller declarations still require explicit analytic hypotheses. Its README explains how the separate GPL bridge supplies the subgroup and smoothed bounds. The Miller part is not new and is weaker than parallel work. **Status: reviewed; the committee converged at publication round 3. The short technical report was reviewed in one further round (all three reviewers: ready after minor fixes; fixes applied). The committee then checked the correction round of 27 November 2026.**

[README](grh-lean-consequences/README.md) · [report (PDF)](grh-lean-consequences/paper/paper.pdf) (built from [`paper/paper.tex`](grh-lean-consequences/paper/paper.tex)) · [code](grh-lean-consequences/code/)

### [`rigorous-factoring/`](rigorous-factoring/): staged screening for fixed-input randomized integer factorization

The paper screens two coordinates through 128 prime bands before launching a descent. Using RH, Dirichlet GRH and the corrected KeyBreak estimates, it gives an expected bit bound of $L_N[1/3,2.510]$ for complete factorization of every fixed input, and a supplement with two top search widths lowers this to $L_N[1/3,2.495]$ (exact fixed-slack coefficient $1972088177/790447500\approx2.49490$). The main paper's Theorem 1 has had more review rounds than the supplement; neither is peer reviewed. Lean proves a finite counting step. The deduction of the factoring bound is a paper proof. **Status: the paper was audited by a separate AI agent system; the supplement was accepted by all three AI committee seats after one revision; neither is peer reviewed.**

[README](rigorous-factoring/README.md) · [paper (PDF)](rigorous-factoring/paper/paper.pdf) · [checks](rigorous-factoring/CHECKS.md)

### [`deterministic-discrete-log/`](deterministic-discrete-log/): unconditional deterministic discrete logarithms in every finite field (Lean 4 verified)

For any explicitly presented finite field $\mathbb F = \mathbb F_p[T]/(f)$ of $q = p^n$ elements ($b = \lceil\log_2 q\rceil$) and $a, h \in \mathbb F$ with $a \ne 0$, Version 3 proves **unconditionally** that a single uniform deterministic multitape Turing machine decides whether $h \in \langle a \rangle$ (rejecting $h=0$ immediately) and returns the least nonnegative $x$ with $a^x = h$, in time $2^{O(b/\sqrt{\log b})}$ (for $b \ge 2$, constant time at $q=2$) and $\operatorname{poly}(b)$ space, with no factorization of $q-1$. Building above Anthropic's 597-module Apache-2.0 Lean 4 ETH formalization, the main theorem (`DLP.unconditional_theorem_1_1_time_space`) is **formally verified end-to-end in Lean 4.33.1** across `97` Apache-2.0 Path B modules (`22,132` LOC; `11,192`-module closure; strictly `[propext, Classical.choice, Quot.sound]`, `0` sorry, `0` GPL, standalone cold build in `202.5 s` under `-DwarningAsError=true`). Secondary prime-field routes (Mazor–Pass and OpenAI Appendix D) remain conditional, and the earlier one-sixth and one-eighth papers remain archived in the folder. **Status: independent offline clean-room Lean audit + standalone cold build + Version 3 AI committee sign-off complete. No human peer review yet.**

[README](deterministic-discrete-log/README.md) · [bilinear paper v3 (PDF)](deterministic-discrete-log/paper/bilinear.pdf) ([TeX](deterministic-discrete-log/paper/bilinear.tex)) · [Hexagon: hexagon:2612.00587](https://hexagonmath.org/2612.00587) · [Path B Lean 4 proof](deterministic-discrete-log/code/lean-pathb/README.md) · [checks](deterministic-discrete-log/CHECKS.md)

### [`elliptic-interval-sums/`](elliptic-interval-sums/): unconditional factorial coverage and additive energy of short elliptic-curve intervals

Fix a nonsingular integral short Weierstrass model $E : y^2 = x^3 + Ax + B$. For good reduction primes $p > 3$ and $F = F_{p,1}(\lfloor p^{1/m}\rfloor)$, this paper proves unconditional size, additive-energy, inverse-polylogarithmic sumset-coverage ($|mF|/|E(\mathbb F_p)| \gg (\log p)^{-b}$, exact limiting exponent $-c$ on the fixed model $u=1$), exact factorial leading-term ($|mF| = (1+o(1))p/m!$ with almost all unordered $m$-multisets unique), one-extra-summand, and random-list covering estimates on a natural density-one set of reduction primes. These results address Kaarelson's fixed-model ($u=1$) plain-box problem across density-one reduction primes; they do **not** yield an ECDLP algorithm or runtime improvement, nor a guarantee for a single prescribed prime. Accompanied by a **67-file Apache-2.0 Lean 4.35.0 unconditional end-to-end formalization** (`44,947` LOC, `31` checked top-level theorems including `5` zero-hypothesis end-to-end paper theorems strictly under `[propext, Classical.choice, Quot.sound]`, `0` sorry, `0` GPL) closing Theorems 1, 2, 3, Corollary 11, and the $c > 1$ factorial corollary completely unconditionally via an elementary Mazur-free good-reduction 2-primary torsion proof; Section 6 random-list applications remain proved in the manuscript only. **Status: AI committee audited the manuscript, all 15 references, and the Lean verification boundary (two rounds, fixes applied). No human peer review yet.**

[README](elliptic-interval-sums/README.md) · [paper (PDF)](elliptic-interval-sums/paper/elliptic_interval_sums.pdf) ([TeX](elliptic-interval-sums/paper/elliptic_interval_sums.tex)) · [Lean 4.35.0 code](elliptic-interval-sums/code/README.md)

### [`frobenius-lean-grh/`](frobenius-lean-grh/): local Frobenius and the search for a global operator in the Lean proof of Dirichlet GRH

A 47-page commentary preprint asking how far the Stepanov–Bombieri finite-field Frobenius analogy reaches in `lsernau/grh-lean`. At inert primes, Frobenius determines the partner in the local jet estimate; we reprove this unit from a $p$-curvature identity, record a Carlitz-factorial mirror in genus $0$ (with a ramified law for odd $q$), and give a genus-$1$ computation over $\mathbb F_2$ showing bounded $O(1)$ defects. Globally, we found no single global endomorphism accounting for the chain of theta lifts or the place-indexed regular family of twists (though global Frobenii enter via Chebotarev's theorem and class field theory). Accompanied by an Apache-2.0 Lean 4.35.0 library (`F1`, 7 files, `28` checked declarations strictly under `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero GPL) verifying the core finite-sum slope inequality (`F1.sum_form`) and proving that the trivial family of twists is not regular (`F1.not_isRegularFamily_one`) and fails the denominator bound within the budget (`F1.exists_forall_not_isDenominatorBound_one`). Proves no new theorem of the first rank. **Status: 2/2 AI committee review (`ACCEPT WITH CONDITIONS`, all conditions applied). No human peer review yet.**

[README](frobenius-lean-grh/README.md) · [paper (PDF)](frobenius-lean-grh/paper/frobenius_lean_grh.pdf) ([TeX](frobenius-lean-grh/paper/main.tex)) · [Lean 4.35.0 code](frobenius-lean-grh/code/README.md)

### [`independent-replays/`](independent-replays/): independent Lean replays of four existing proofs

Four reports describe checks of existing Lean proofs. Each identifies its targets, inputs, checker and coverage. The targets are the Cureton–Thorner zero-free region (all 5,510 modules compiled; stock checks cover 5,509), Xu's Artin primitive-root theorem (a second machine compiled all 3,214 modules), the conditional deterministic discrete-logarithm theorem at Formalpedia's published type, and the GPL bridge at constant 21/5 (a second machine stock-checked all 270 bridge modules). This Apache-2.0 package distributes reports, measurement records and audit tools; the proof sources stay with their owners. **Status: AI systems prepared and checked the evidence. The authors report no human peer review. This snapshot includes no separate committee verdict.**

[README](independent-replays/README.md) · [checks](independent-replays/CHECKS.md) · [audit reports](independent-replays/AUDIT.md)

### [`lean4lean-tilttheory/`](lean4lean-tilttheory/): one `have` that pushes lean4lean past a 32 GiB cap

A one-file change to one Lean definition (`tiltTheory`, in `leanprover-community/riemann-hypothesis`) lets lean4lean, an independent checker for Lean proofs, check that definition with all its dependencies in 3 min 39 s at 1.85 GB, where the unchanged definition is killed at a 32 GiB memory cap. The change removes one `have` and applies the bound lemma in place; the type of `tiltTheory` and every theorem statement stay the same, and the new definition is definitionally equal to the old one. The idea is not new: the repository's PR #5996 (closed without merge) proposed the same removal inside a larger change. The package contributes measurements: that the merged PR #5666 alone does not fix it, the effect of the removal on two toolchains, a controlled bisection that points to the `have` together with the flat structure instance, a localization to the one definition, and a 30-line Mathlib-only file on which lean4lean runs out of memory, which we think, without demonstration, is related. Sutherland's verification page documented the problem earlier. End-to-end lean4lean verification of `main` remains open, because lean4lean stops at a different declaration, with or without the change. Lean's own replay checker rejects that declaration too; the repository's issue #7560 reports this and its cause, and a second small file here shows the same build-versus-replay behaviour. **Status: reviewed (3 rounds); report pending review; 2026-11-28 addendum (reproducers, upstream credit) checked by the committee; every reported number checked mechanically against the run records.**

[README](lean4lean-tilttheory/README.md) · [report (PDF)](lean4lean-tilttheory/paper/paper.pdf) (built from [`paper/paper.tex`](lean4lean-tilttheory/paper/paper.tex)) · [code](lean4lean-tilttheory/code/)

## Layout of each project

```
<project>/
  README.md            summary, results, related work, status, how to reproduce, AI disclosure
  paper/paper.tex      the paper (paper.pdf is built from it; refs.bib, figures/, build.sh)
  code/                scripts, recorded outputs, run_all.sh
  CHECKS.md            commands and results of the clean re-run
  NOVELTY.md           prior-art search (lean4lean-tilttheory: in its README instead)
  review/              the committee rounds (DEFENSE-*.md) and, for the two papers, the reviewed Markdown text
  LICENSE, NOTICE, AUTHORS.md
```

## How each project is checked

See [`docs/REVIEW-PROCESS.md`](docs/REVIEW-PROCESS.md). In short:

1. The scripts and Lean builds are re-run from a clean state inside the project folder. Each project's `CHECKS.md` gives the commands and results, and says what was not re-run.
2. Lean results are kernel-checked, and `#print axioms` must show only `propext`, `Classical.choice` and `Quot.sound`.
3. A prior-art search is recorded in `NOVELTY.md` (for `lean4lean-tilttheory`, in its README).
4. For most projects, a review committee of AI models (not human referees) examines the mathematics, with a written defense and revision for every objection. Not every project went through it: the review matrix below gives each project's own record. One seat, Claude Fable, is an Anthropic model like some of the authoring models, and another, GPT-6.2 Astra, is the model behind several authoring systems. Remaining gaps are stated in the project, not hidden.

## Author and AI disclosure

Author: Diana Sulmone.

The work here was produced by AI systems under her direction and coordinated by her self-hosted home AI system, which assigns research jobs, runs the checks, keeps the logs and runs the review committee. The authoring systems and the review differ by project. The committee seats are GPT-6.2 Astra, Gemini 4 Carbon and, where it accepts the subject, Claude Fable 5.2. Each row below summarizes the project's own `AUTHORS.md`, README and review records, which are the source of truth.

| Project | Mathematics, code and text | Review record |
|---|---|---|
| `ecdlp-every-curve` | Claude models (Claude Opus 5.5 as research lead); GPT-6.2 Astra proposed several arguments as a reviewer | AI committee, pre-publication rounds, version 1.3 round and the 27 November correction check |
| `ecdlp-barriers` | Claude models through version 3.2; for version 3.3, GPT-6.2 Astra through Codex | AI committee, including separate rounds for versions 3.2 and 3.3; in the 3.3 round the Astra seat used the same model as the Codex authors |
| `grh-lean-consequences` | Claude models (Claude Opus 5.5 as research lead) | AI committee, publication rounds 1–3, a report round and the 27 November correction check |
| `lean4lean-tilttheory` | Claude, in Claude Code | AI committee, rounds 1–3; report pending review; the 28 November addendum checked by the committee |
| `rigorous-factoring` | Main paper: a first agent system using GPT-6.2 Astra. Appendix A derivations and the two-width supplement: a second agent system, GPT-6.2 Astra through Codex | Main paper: audited by the second agent system, not by the committee. Supplement: accepted by all three committee seats after one revision |
| `deterministic-discrete-log` | Prime-field manuscript: Diana Sulmone and GPT-6.2 Astra (reviewer system); audit, Lean replays and follow-up results: a second system, GPT-6.2 Astra through Codex; Version 3 Path B Lean closure across AI builder systems | Version 3 final 3-seat AI committee review + independent offline clean-room Lean audit and standalone cold build |
| `elliptic-interval-sums` | Manuscript and 67-file unconditional Lean 4.35.0 formalization produced by AI systems under Diana Sulmone's direction | Two rounds of AI committee review + independent offline Lean audit (all 4 main paper theorems unconditionally closed) |
| `frobenius-lean-grh` | Commentary manuscript and Lean 4.35.0 `F1` library produced by AI systems under Diana Sulmone's direction | Two rounds of AI committee review (final round 2/2 Astra + Carbon `ACCEPT WITH CONDITIONS`, all conditions applied) |
| `independent-replays` | GPT-6.2 Astra (reviewer system) for the DetDLP reconstruction; GPT-6.2 Astra workers through Codex for the checks and records, in a separate setup | No separate committee verdict; audit reports in `AUDIT.md` |
| `grh-lean-bach-bridge` (GPL) | Claude Opus 5.5; GPT-6.2 Astra proposed the route as a reviewer | AI committee, round 1 and round 2 (round 2.2: all three ready after revisions) |
| `sharp-miller-cutoff` (GPL) | GPT-6.2 Astra through Codex | AI committee; the proof, the conductor correction and one review share the same model family |

A locally hosted open-weight model helps with drafts. Claude Fable is an Anthropic model, as are the Claude authoring models, and GPT-6.2 Astra both authored and reviewed some projects, so the committee is only partly independent of the authors.

We thank the independent reviewer whose audit of `grh-lean-consequences`, `ecdlp-every-curve`, `ecdlp-barriers` and this README supplied the correction round of 27 November 2026. The committee checked those corrections before they were applied; each project records them in `review/DEFENSE-HANDOFF.md`. The reviewer is unnamed: the audit was an independent AI technical audit, run under a person's direction and separately from the authoring team. It is not a human referee report on the proofs.

Each project states exactly which systems did what, what is machine-checked, and what is paper-only. Paper-only arguments have not been checked by a human referee. Where a reviewer seat uses the same model as an author, or a reviewer proposed an idea it later reviewed, the project says so. Reviewers did originate some arguments, which therefore had reduced independent review; each project lists them and who else checked them.

## License

Apache License 2.0; see [`LICENSE`](LICENSE). Projects that reuse statements from other Apache-2.0 work say so in their own `NOTICE` files.

## How to cite

Cite the repository with its Zenodo concept DOI, [10.5281/zenodo.24670213](https://doi.org/10.5281/zenodo.24670213), which resolves to the latest release. Each release also has its own version DOI on Zenodo. The factoring paper is on Hexagon as [hexagon:2611.01427](https://hexagonmath.org/2611.01427) and the deterministic discrete-log paper as [hexagon:2612.00587](https://hexagonmath.org/2612.00587). GitHub's "Cite this repository" box reads [CITATION.cff](CITATION.cff).
