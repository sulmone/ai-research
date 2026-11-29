# Review record for the bilinear paper

This folder holds the AI audits, the AI committee rounds and the reviewer system's notes for the bilinear paper, versions 1 and 2. No human referee has reviewed the work. [Paper (PDF)](../../paper/bilinear.pdf) · [Checks](../../CHECKS.md) · [Authors](../../AUTHORS.md)

## Order of events, 29 November 2026

| Step | Record | Outcome |
|---|---|---|
| 1 | [Reviewer's first manuscript](reviewer/first-paper.tex) and [notes](reviewer/first-REVIEW.md) | The reviewer system proposed the bilinear filter under OpenAI's Theorem D.1. |
| 2 | [Filter audit](audits/filter/RESULT.md) | HOLDS-CONDITIONAL under D.1. It found the bilinear kernel in Meletiou (1993), who credits Wells (1984). |
| 3 | [Committee round 1](committee/bilinear-dlp-1129/) | All three seats (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) voted HOLDS-CONDITIONAL under D.1. |
| 4 | [Reviewed manuscript](reviewer/reviewed-paper.tex), [notes](reviewer/README.md), [follow-up audit](audits/followup/RESULT.md) | Attribution updated. The packed first moment and the extension-field variant were checked under D.1. |
| 5 | [D.1 source audit](audits/d1-verification/RESULT.md) | D1-OPENAI-ONLY: only OpenAI proves D.1. It sketched transfers to Anthropic's and Mazor and Pass's engines. |
| 6 | [Transfer audit](audits/gir/RESULT.md), [proof](audits/gir/PROOF.md), [workspace](audits/gir/SPACE.md) | REBUILT: the time bound follows from Anthropic's Theorems A and B; Mazor–Pass gives a weaker rate. |
| 7 | [Elliptic-curve audit](audits/ecdlp/RESULT.md) | PARTIAL: only through pairings of small embedding degree, and only under D.1. |
| 8 | [Committee round 2](committee/eth-dlp-rebuild-1129/) | All three seats voted that the time bound is conditional only on Anthropic's Theorems A and B. Fable marked polynomial space a GAP; Carbon marked uniformity MINOR. |
| 9 | [Space and uniformity audit](audits/space-uniform/RESULT.md) | BOTH-CLOSED (the audit's own verdict): the chunked schedule with x0 = 18 gives a uniform algorithm in polynomial space. A fresh replay later confirmed it (step 12). |
| 10 | [Priority audit](audits/priority/RESULT.md), [ledger](audits/priority/SEARCH.md) | PARTLY-KNOWN: the identity is classical and membership alone follows from factoring; no public paper gives the least logarithm at this time without D.1, or with polynomial space. |
| 11 | [Release committee](committee/committee-release-1129/) | Carbon READY; Astra and Fable FIX FIRST. Astra rated the space audit MINOR, Fable a GAP until replayed. The requested edits are applied. |
| 12 | [Space replay](audits/space-replay/RESULT.md), [Lean module](../../code/bilinear/space-replay/Replay.lean) | SPACE-CONFIRMED: a fresh audit, written without the earlier audits' code, confirms polynomial space and uniformity. Lean checks the key inequalities. |
| 13 | [Outside read by Gemini 4 Carbon](carbon-outside-read/) | No FATAL error. Carbon is also a committee seat, so the read is not independent. Points G1–G3 and M2 were applied; M1 was not an error. |
| 14 | [Committee round on Carbon's points](committee/dlp-carbon-points-1129/) | The three seats judged each of Carbon's points. Diana then approved fixes G1–G3 and M2. |
| 15 | [Outside read by Claude Fable 5.2](fable-outside-read/) | Verified the bilinear core (Lemmas 2.1, 2.2, 3.2); no error or overclaim. It rates the counting-engine premise and the §6–§7 compositions as gaps it cannot check from the paper alone. Fable is also a committee seat. |
| 16 | [Extension proof](audits/extension-proof/PROOF.md), [wire tests](audits/extension-proof/WIRE-TEST.md), [result](audits/extension-proof/RESULT.md) | PROVED (the audit system's own verdict): least logarithms in every explicitly presented finite field, by doubling isolation and carry-safe packing, under the same Anthropic premises. Scripts in [code/extension/](../../code/extension/). |
| 17 | [Extension audit](audits/extension/RESULT.md) | AUDIT-PASS: all six requested checks rated proved, the finite runs for the recorded cases. |
| 18 | [Committee round on the extension](committee/fpn-dlp-1129/) | Carbon ESTABLISHED; Astra and Fable ESTABLISHED-BUT-MINOR. All three advised a new version of this paper rather than a separate note. |
| 19 | [Version 2 audit](audits/v2/RESULT.md) | AUDIT-PASS-WITH-GAPS: the finite-field theorem holds; the §8 pairing paragraph needed explicit conditions. Those conditions are now in the paper. |
| 20 | [Committee round on the version 2 draft](committee/dlp-v2-1129/), with independent reads by [Fable](committee/dlp-v2-1129/fable-read.md) and [Carbon](committee/dlp-v2-1129/carbon-read.md) | All three seats and both reads: READY-WITH-EDITS. Diana approved fifteen edits from this round and the version 2 audit, and they are applied. |

The second committee round preceded the space and uniformity audit. The release round read that audit but did not replay it; the separate replay audit did. No committee round has reviewed the elliptic-curve audit in its own right.

## Notes on the copies

- The audit and committee texts are copies with links rewritten. Links to files in this release are relative. Links to local text extractions of public papers point to the public papers. Line numbers in the audits refer to those extractions, which are not published. The audits' source ledgers give their SHA-256 values.
- Links to records outside this release read `unpublished:NAME`. Home paths and host names are replaced by placeholders such as `<workspace>`.
- Each audit folder has the job brief (`BRIEF.md`), the verdict (`CODEX-FINAL.md`), the report (`RESULT.md`) and the search ledger (`SEARCH.md`). The scripts and their recorded outputs are in [code/bilinear/](../../code/bilinear/).
- Each committee folder has the question (`BRIEF.md`), the three seat answers in `r1/` and the run record.
