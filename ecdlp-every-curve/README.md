# Discrete logarithms on every elliptic curve over F_p (p > 3), conditional on counting-engine hypotheses

> Author: Diana Sulmone. Produced by AI systems under her direction, coordinated by her self-hosted home AI system, and reviewed by an AI committee (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2). See "Provenance and AI disclosure" below.

A self-contained mathematical note, with the finite checks behind it. **The main running-time results (Theorems 3.1 and 7.1) are conditional** on unrefereed counting-engine statements from October 2026; neither is unconditional. The finite group-theoretic results need no engine.

- **The paper:** [paper/paper.pdf](paper/paper.pdf) (PDF built from [paper/paper.tex](paper/paper.tex); version 1.3. Version 1.2 was revised after two pre-publication review rounds, with answers in [review/DEFENSE-R1.md](review/DEFENSE-R1.md) and [review/DEFENSE-R2.md](review/DEFENSE-R2.md). Version 1.3 adds a wire-level test of Lemma 4.3 and Lean proofs of selected group-theoretic statements of Section 7; these additions passed one further committee round, with minor fixes applied, see [review/DEFENSE-ADD.md](review/DEFENSE-ADD.md). A later correction round, from an audit by an independent reviewer and amended by the same committee (27 November 2026), is recorded in [review/DEFENSE-HANDOFF.md](review/DEFENSE-HANDOFF.md).) The LaTeX is a faithful conversion of the Markdown note that the committee reviewed (version 1.2), plus the version 1.3 additions. That note is kept as [review/note.md](review/note.md), and [paper/FIDELITY.md](paper/FIDELITY.md) records the word-by-word comparison and lists every addition. Rebuild the PDF with `sh paper/build.sh` (needs `latexmk` and a TeX distribution).
- **Code:** [code/](code/) holds the scripts and [code/recorded/](code/recorded/) the archived outputs of earlier runs. [code/wire_test/](code/wire_test/) (new in 1.3) builds the gadget network of Lemma 4.3 bit by bit and contracts it exactly. [code/lean/](code/lean/) (new in 1.3) holds the Lean proofs of Section 7. `code/out/` is **generated** by `code/run_all.sh` (it is deleted and recreated on every run; a copy from the release run may be shipped for convenience). [CHECKS.md](CHECKS.md) gives the commands and the comparison.
- **Prior art:** [NOVELTY.md](NOVELTY.md).
- **Lean proofs.** The engine-free group theory of Section 7 (Propositions 7.2–7.3, Theorem 7.5 both directions, Corollary 7.6's implication and examples) is proved in this folder, in [code/lean/](code/lean/), with a table from Lean names to the paper's statements in [code/lean/README.md](code/lean/README.md). The other finite algebraic steps are in the companion Lean repository, the sibling folder [../grh-lean-consequences/](../grh-lean-consequences/) of the same monorepo (modules `GrhConsequences/Eprint3020/`). This folder is meant to be read inside that monorepo: the relative Lean link resolves only there, and the scripts and the paths in CHECKS.md refer to this folder within it.

## What the paper shows

The algorithmic results are conditional and asymptotic, with enormous, inexplicit constants. They demonstrate no concrete speed-up at any specified key size.

1. **Part I (randomized; conditional).** For every prime p > 3, every curve E/F_p, every P and every Q ∈ ⟨P⟩, a Las Vegas algorithm finds log_P Q in expected time 2^{O(b/(log b)^{1/4})}, b = ⌈log₂ p⌉. It needs only the **parity** of tensor-network counts. Each of these is enough on its own: OpenAI's Theorem D.1 (which implies the parity form), Anthropic's engine (E) with its Theorem B, or one exact D.1 count per attempted target. It needs no factorization of |E(F_p)|.
2. **Part II (deterministic; conditional on OpenAI's Appendix D and on ePrint 2026/3020).** An "anchored" change to Stage II of ePrint 2026/3020 extends that deterministic 2^{O(b/√log log b)} algorithm from prime-order curves to every curve, every P and every Q, and adds the membership decision.
3. **A finite group fact (no engine needed).** With the dense factor bases of Theorem 7.5 (|F_1 + ⋯ + F_m| ≥ 7|G|/8), the unmodified Stage II congruences (modulus ord(P), right-hand side 1) are feasible **exactly when ⟨P⟩ is a direct summand** of E(F_p). The anchor makes the congruences feasible in all cases. The original termination test can still require a change when the congruences are feasible. A prime shared by ord(P) and the cofactor is not the criterion (C₂ × C₂).


[![Chain of reductions and premises](paper/figures/reductions.svg)](paper/figures/reductions.svg)

*The chain of reductions and its premises. Amber: Lemma 4.3, tested at wire level only on small curves and with a schoolbook multiplier in place of Bochum's (version 1.3). Green: the two running-time theorems, both conditional. Source: [paper/figures/reductions.d2](paper/figures/reductions.d2) (render with `d2 reductions.d2 reductions.svg`).*

**Not new:** Kaarelson's Theorem 1 already covers every curve for each fixed m (time p^{2/m+o(1)}), and his Theorem 7 covers every curve and every group order at our rate on Anthropic's engine, assuming his network proposition (N). Our route on (E) is a different proof, not a gain in formal status. See NOVELTY.md.

## Related work and what is new here

This section summarizes [NOVELTY.md](NOVELTY.md) (search of 27 November 2026) and Section 0 of the paper. All the prior work below is itself recent and unrefereed.

**Closest prior work.**

- **Kaarelson, v2** ([github.com/kaarelkaarelson/fast-ecdlp, commit d1deb5a](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf), 1 November 2026). Theorem 1: for every fixed m, a Las Vegas algorithm for every curve, of any group order, in time p^{2/m+o(1)}, without Anthropic's (E). Theorem 7: on (E) and his network proposition (N), every curve, every group order and structure, every P and Q ∈ ⟨P⟩, at our rate.
- **Bochum (Akshima et al.), v0.2** ([github.com/bochum-crypto/subexponential-ecdl, commit 1ee44e5](https://github.com/bochum-crypto/subexponential-ecdl/blob/1ee44e562b1b9a50ea339f3b8f81112b5a24b96f/subexponential-ecdl.pdf), 29 October 2026). Prime order on OpenAI's D.1, at 2^{O(b/(log b)^{1/4})}. A sketch for a **fixed** cofactor, with ⟨P⟩ the prime-order subgroup.
- **Liu–Zhang–Ren, ePrint 2026/3020** ([eprint.iacr.org/2026/3020](https://eprint.iacr.org/2026/3020), version of 23 November 2026). Deterministic, 2^{O(b/√log log b)}, conditional on OpenAI's Appendix D. **Prime-order** curves (with a generator) and F_p^* only.
- **Standard techniques:** Valiant–Vazirani isolation, search from parity, integer relations and Bézout in rigorous index calculus, Pohlig–Hellman. None is claimed as new.

**What this project reproduces or does not improve.**

- The exponents. Part I equals Bochum's and Kaarelson's rate; Part II equals ePrint 2026/3020's.
- **On Anthropic's engine, the randomized every-curve, every-cofactor result is already in Kaarelson v2** (Theorem 7; and Theorem 1 for fixed m without (E)). Our case (b) is a different proof of the same statement, not a new result and not a gain in formal status.
- The fixed-cofactor randomized statement on D.1 (Bochum's sketch).
- The GRH remarks (paper, §8) apply known theorems (Lamzouri–Li–Soundararajan, Bach, Tonelli–Shanks, Adleman–Manders–Miller, Shoup, Rudich–Rousseau).

**The gap it fills, and what appears new (to the best of our search).**

- **Part I on OpenAI's D.1:** every curve, every P (any order), every Q ∈ ⟨P⟩, with an **unbounded** cofactor and a possibly non-cyclic group, at Bochum's rate, with no factorization of |E| and no subgroup-membership gadget.
- **Parity suffices:** the reduction needs only Contract mod 2 (H-par), through pointwise isolation and an odd-count descent. We claim no faster parity engine and no separation from D.1.
- **One exact count per attempted target**, with counts modulo 2^k. This lowers the number of engine calls only.
- **Part II:** a deterministic extension of ePrint 2026/3020 to every curve, every P and every Q ∈ E(F_p), with the membership decision, at the paper's time bound. We found no other treatment of composite-order curves in the deterministic setting.
- **A finite group fact (no engine):** with the dense factor bases of Theorem 7.5 (|F_1 + ⋯ + F_m| ≥ 7|G|/8), the paper's unmodified Stage II congruences are feasible **exactly when ⟨P⟩ is a direct summand**; the termination test is a separate change. A prime shared by ord(P) and the cofactor is not the criterion.

## Status of each part

| Part | Status |
|---|---|
| Engine statements (OpenAI App. D, Anthropic (E)) | assumed; unrefereed |
| ePrint 2026/3020 (premise of Part II) | cited; unrefereed |
| Proofs in the note | paper proofs; no human referee |
| Finite algebraic cores (second moment in a slightly weaker form, parity descent, cancellation, Bézout, coset update, the paper's Prop. 4.1, coverage) | also proved in Lean (companion repository) |
| Section 7 group theory: Props 7.2–7.3, Thm 7.5 (both directions), Cor 7.6 (the implication gcd(c, r) = 1 ⇒ summand in general; its examples as instances) | also proved in Lean, in [code/lean/](code/lean/) (version 1.3); one different proof (Cor 7.6) and one stronger statement (the label identity of Prop 7.2), listed in the paper |
| Finite checks | re-run from a clean state with pinned versions; all PASS; tables of pre-existing checks byte-identical to the earlier record |
| Wire-level test of the gadget network (Lemma 4.3) | done at small sizes (version 1.3): Contract(N(S, R)) = X_R on 132 of 132 configurations, 38 curves with p ≤ 31 (20 non-cyclic), m = 2..5, every target; all seeds on 94 configurations, a sample on 38. A schoolbook multiplier stands in for Bochum's Theorem 3 multiplier, so Theorem 3 and the O(mb) edge and O(b^{3/4}) degree bounds are not tested. See [code/wire_test/README.md](code/wire_test/README.md). |

## Re-running the checks

From this folder (the project root), with `uv` installed:

```sh
bash code/run_all.sh
```

This removes `code/out/`, re-runs every script with `uv run --no-project --python 3.14.0 --with numpy==2.5.5 --with cypari2==2.2.9 python3 -I`, runs the wire-level test (`code/wire_test/run.sh`), and compares the outputs with `code/recorded/` and `code/wire_test/recorded/`. It exits nonzero if any check fails or any comparison differs. The finite checks take about two minutes with 14 worker processes (set `NPROC` to use fewer); the wire-level test takes about 1.5 minutes with 8 worker processes (set `WIRE_WORKERS`). Results do not depend on either. See CHECKS.md.

The Lean proofs of Section 7 are built separately, because the first build downloads Mathlib (several GB):

```sh
bash code/lean/build.sh    # needs elan; clean .lake, lake exe cache get, lake build, #print axioms
```

## Provenance and AI disclosure

- **Author and responsibility.** Diana Sulmone directed this work, chose the questions, and decided to publish it. She takes responsibility for its release. She did not check every paper-only step line by line; those steps were checked by the process below, not by a human referee.
- **Coordination.** The author's self-hosted home AI system coordinated the work: it assigned research jobs, ran the checks, kept the logs, and ran the review committee.
- **Who did what.**
    - Mathematics, code and text: Claude models by Anthropic (Claude Opus 5.5 as research lead; Claude Sonnet 5.5 and Claude Haiku 5.5 as readers and sub-agents), with a locally hosted open-weight model (GLM-5.3-Flash) for drafts and second opinions.
    - Some arguments were originated by models that also served as reviewers, so they had **reduced independent review**. Section 13 of the paper lists, for each one, who else re-derived or checked it.
        - GPT-6.2 Astra proposed the parity reduction, the integer-dependency and Bézout route, the one-call decoder, and the density argument for the "only if" direction of the direct-summand theorem. Carbon, Fable and Lean checked the first two. Two implementations computed the decoder, one of them Astra's own. Fable independently re-derived the "only if" proof, and since version 1.3 it is also proved in Lean.
        - Gemini 4 Carbon proposed the Anthropic-engine route. Astra checked and repaired it.
        - Claude agents wrote out the arguments, proofs, scripts and text.
    - The Lean files of the companion repository and of `code/lean/` were written by Claude agents and checked by the Lean kernel. The wire-level test was written by Claude agents; Astra read it for faithfulness and found no blocking objection.
- **Machine checks.** Lean v4.35.0 kernel, Mathlib commit 56a00585; `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`, both for the companion repository and for `code/lean/` (Section 7). The scripts, including the wire-level test, were re-run from a clean state ([CHECKS.md](CHECKS.md)). Everything else is a paper proof.
- **Review committee.** Independent AI reviewers examined the work like a thesis defense: GPT-6.2 Astra (OpenAI, through Codex, with read-only access to the files), Gemini 4 Carbon (Google, text only) and Claude Fable 5.2 (Anthropic, text only). Each raised objections and additions. The author's side answered each in a defense table (accepted, accepted in part, or refuted with evidence) and revised. The Claude model that wrote the text never reviewed it.
    - Research rounds: Part I had one round, and no reviewer found a mathematical error in its main theorem. Part II had two rounds and was ruled "holds with named gaps".
    - Pre-publication rounds on this package:
        - Round 1: Astra ruled NOT READY, and Carbon and Fable ruled READY AFTER REVISIONS. Astra found, among other points, a missing precision argument in Part II and a wrong experimental report for the decoder check. Both are fixed ([review/DEFENSE-R1.md](review/DEFENSE-R1.md)).
        - Round 2: all three ruled READY AFTER MINOR FIXES, with no new blocking or major issue. The minor fixes are applied ([review/DEFENSE-R2.md](review/DEFENSE-R2.md)).
        - Version 1.3 additions (wire-level test, Lean proofs of Section 7): one further round with the same three seats; all ruled READY AFTER MINOR FIXES, and the fixes are applied ([review/DEFENSE-ADD.md](review/DEFENSE-ADD.md)).
        - Correction round (27 November 2026): an independent AI reviewer's audit, checked and amended by the same three seats ([review/DEFENSE-HANDOFF.md](review/DEFENSE-HANDOFF.md)). Final release review of the repository: [review/DEFENSE-RELEASE.md](review/DEFENSE-RELEASE.md).

- **What is not established.** No human referee has checked the paper-only arguments. All running-time results are conditional on the unrefereed engine statements, and Part II also on ePrint 2026/3020. The named gaps are in Section 12 of the paper:
    - the wire-level test covers only small curves (p ≤ 31, m ≤ 5) and uses a schoolbook multiplier in place of Bochum's Theorem 3 multiplier; Theorem 3 and the size and degree bounds are proved on paper and untested here;
    - no gain in formal status for the (E) route;
    - Part II inherits the soundness of ePrint 2026/3020;
    - no value is known for the size threshold b₀.
- **Prior art.** See NOVELTY.md.

## License

Apache License 2.0 (see LICENSE and NOTICE).
