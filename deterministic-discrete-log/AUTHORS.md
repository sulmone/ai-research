# Authors and credits

## Bilinear paper

**Manuscript authors.** Diana Sulmone and Astra (GPT-6.2 Astra). [Title page](paper/bilinear.pdf)

Diana Sulmone directed two separately configured AI agent systems. The reviewer system used GPT-6.2 Astra to develop the bilinear-filter reduction, the packed first moment and the D.1 extension-field follow-up. The audit system used GPT-6.2 Astra through Codex to check the argument and to develop the follow-up results: the D.1-free transfers through Anthropic's and Mazor and Pass's engines, the polynomial-space chunked construction, the elliptic-curve limitation, the priority search and, building on the reviewer system's D.1 follow-up, the extension to every finite field with doubling isolation and carry-safe packing. A separate audit by the audit system checked the extension and its wire tests. No human referee has reviewed the work. [Review record](review/bilinear/README.md)

- **System coordination.** Jarvis, Diana Sulmone’s self-hosted home AI system.
- **AI coordination.** Claude Opus 5.5, which also drafted the manuscript, version 1 and version 2, from the reviewed sources.
- **AI committee.** GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2, in two review rounds, one release round one round on the extension to every finite field and one round on the version 2 draft. [Round 1](review/bilinear/committee/bilinear-dlp-1129/) · [Round 2](review/bilinear/committee/eth-dlp-rebuild-1129/) · [Release round](review/bilinear/committee/committee-release-1129/) · [Extension round](review/bilinear/committee/fpn-dlp-1129/) · [Version 2 round](review/bilinear/committee/dlp-v2-1129/)
- **Extension-field question.** Gemini 4 Carbon raised the extension-field question in an earlier committee round. The reviewer system's D.1 follow-up answered it under D.1. Carbon also proposed the factoring alternative recorded in §1.6 of the paper. In the extension round, all three seats advised folding the result into a new version of this paper. [Follow-up note](code/bilinear/reviewer/follow-up/EXTENSION-NOTE.md)

A. L. Wells (1984) and G. C. Meletiou (1993) supplied the bilinear identity; Meletiou's formulas already cover $\mathrm{GF}(p,k)$. Liu, Zhang and Ren supplied the reduction framework and the multiplier of their Lemma 2.3. Christopher D. Long supplied the first transfer to fixed-degree extension fields, under OpenAI's construction. Anthropic supplied Theorems A and B. Noam Mazor and Rafael Pass supplied geographic information retrieval and the rate of their Remark 9. OpenAI supplied Appendix D and Theorem D.1, used in the D.1 route. [Prior work](NOVELTY.md)

## Earlier papers

**Prime-field manuscript authors (both editions).** Diana Sulmone and Astra (GPT-6.2 Astra). [One-sixth title page](paper/one-sixth.pdf) · [One-eighth title page](paper/paper.pdf)

Diana Sulmone directed two separately configured AI agent systems. The reviewer system used GPT-6.2 Astra to develop the prime-field manuscript and reconstruct the conditional proof. The reviewer system also developed the one-eighth polynomial-space refinement and the one-sixth pairwise encoding. A separate GPT-6.2 Astra audit and the three AI committee seats below accepted the one-sixth result under its stated hypotheses. The integrated edition adds expositions of short coverage and the grouped prefix separator. These passages received a separate release-text review. The audit system used GPT-6.2 Astra through Codex to check the argument, replay the Lean proofs and develop the follow-up results. No human referee has reviewed the work. [Manuscript](paper/paper.pdf) · [Manuscript review](review/prime-field.md) · [Conditional proof replay](review/conditional-replay.md)

- **System coordination.** Jarvis, Diana Sulmone’s self-hosted home AI system.
- **AI coordination.** Claude Opus 5.5.
- **AI committee.** GPT-6.2 Astra, Gemini 4 Carbon and Claude Fable 5.2.
- **Product-tree idea.** Gemini 4 Carbon proposed multiplying the short integer factors before the final modular reduction in the 28 November 2026 design round. This reviewer shares credit for the construction it later reviewed. [Review record](review/prime-field.md)
- **Further ideas.** GPT-6.2 Astra proposed the run search and the moment filter. Gemini 4 Carbon proposed the infinite swap and prime-torsion formulation. Claude Fable 5.2 proposed the lookup-arity question. The reviewer system supplied the initial coset and anchor examples, projection and sparse expansion ideas, and aligned-slot obstruction. [Notes](notes/) · [Proof sources](code/counting/src/)

Liu, Zhang and Ren supplied the original discrete-logarithm reduction. Christopher D. Long developed the variable-group construction used in the paper. Formalpedia contributors supplied the conditional theorem and its component proofs. OpenAI supplied the Appendix D paper construction and Lean results on exact counting for bounded-width CNF. Samuel Schlesinger supplied the Cslib Frontier kernel, mode and contraction results adapted here. The general DetDLP contraction premise remains an argument of the replayed theorem. [Prior work](NOVELTY.md) · [Licenses and notices](NOTICE)
