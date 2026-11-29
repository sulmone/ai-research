# Draft corrections for the 2026/3020 proof record

The release needs one factual correction in three forms. The short notice fits the README introduction, the report introduction, and the project page. The evidence paragraph fits the prior-work section of the README or report. The historical note fits NOVELTY. All three can cite the same public source pin.

**Short notice**

> Formalpedia publishes an accepted Lean proof of Theorem 1.1 under the explicit hypothesis `OpenAIAppendixDPremise`. [Proof source](https://github.com/prove2me/formalpedia/blob/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a/Solutions/Sol_DetDLP_theorem_1_1_from_appendix_d.lean)

**Evidence paragraph**

> Formalpedia publishes the proofs of conditional Theorems 1.1 and 2.2. An independent reconstruction of Theorem 1.1 passed Lean 4.33.1 and a separate default-kernel check with `leanchecker`. The reconstructed proof has the published conditional type. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The theorem assumes a closed-schedule contraction algorithm and a one-step packet-Hermite construction. Deriving both from the published OpenAI counting theorem remains open in this comparison. [Conditional Theorem 1.1](https://github.com/prove2me/formalpedia/blob/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a/Solutions/Sol_DetDLP_theorem_1_1_from_appendix_d.lean) · [Conditional Theorem 2.2](https://github.com/prove2me/formalpedia/blob/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a/Solutions/Sol_DetDLP_theorem_2_2_from_appendix_d.lean) · [Premise definition](https://github.com/prove2me/formalpedia/blob/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a/Definitions/Def_DetDLP_OpenAIAppendixD.lean)

**Historical note**

> On 27 November 2026 the anonymous Prove2Me cards showed conditional Theorem 1.1 and Proposition 3.3 as proved. The standalone `theorem_2_2_btn_contraction` card showed Open. A subsequent inspection found the accepted conditional proof sources and their imports in the public Formalpedia export, commit `627eb1723e317cb70e78faccd41396ac0f5287d4`. The reconstructed Theorem 1.1 passed a separate kernel check with its Appendix D assumption in place. [Standalone card](https://prove2.me/theorems/3af04e0c-8054-4476-8975-3179520d57bd) · [Public proof source](https://github.com/prove2me/formalpedia/blob/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a/Solutions/Sol_DetDLP_theorem_1_1_from_appendix_d.lean)

**Proposition 3.3 scope sentence**

> Our package treats a different primitive-root construction. Formalpedia gives a conditional proof of the paper’s Proposition 3.3. [Proposition 3.3 source](https://github.com/prove2me/formalpedia/blob/627eb1723e317cb70e78faccd41396ac0f5287d4/envs/0df444a/Solutions/Sol_DetDLP_proposition_3_3_from_appendix_d.lean)

## Where the wording occurs

Paths prefixed by `research/` below refer to `unpublished:grh-lean-2026-11-27`. In the first two rows, the package directory is `grh-lean-consequences/`. [Full path and line/page inventory](locations.tsv)

| Location | Sites in the inspected version | Draft disposition |
|---|---|---|
| `~/github/ai-research/` package | README 81–83, 134–139 and 452–453. NOVELTY 42–48. Report TeX 109–111 and 377–380. PDF pp. 2, 6. | Short notice, evidence paragraph and 3.3 scope sentence in README. Historical note in NOVELTY. Short notice and evidence in the report, then regenerate its PDF. The root README has no proof-access assertion. |
| `research/publish/release-candidate/`, `publish/d-addendum/tree/`, `publish/gpl-release/rehearsal/ai-research/` under the research root | Same package filenames and line/page numbers. | Propagate the source correction to whichever release copies will be used. These are three physical package copies. |
| `research/publish/A/` | README 57–59, 110–115, 414–415. NOVELTY 42–48. | Use the same README and NOVELTY changes. This directory holds the proof package. Report source and PDF are present in the assembled release tree. |
| `research/publish/site-full/` | projects.html 237 and SOURCES.md 88. Backup at lines 232 and 81. | The site infers that overlap cannot be compared. Substitute the short notice and point the source index to the accepted proof. The extent of overlap requires comparing individual statements. |
| `research/next/night-1127/ar-readme/` | Staged package README 81, 136–137, 457. Staged site projects.html 237 and SOURCES.md 87. PATCH.diff 382 contains site context. | Carry the same edits into the proposed release to prevent staging from restoring the older wording. Regenerate the diff from the chosen release inputs. |
| Dated internal records | `followups/G5/RESULT.md` 14, 95–97, 127 and unsent author note 10. STATUS 6, 32. `next/committee/BRIEF-NEXT.md` 152. `wiki-draft/sub/followups.md` 48, 75. `PROCESS-LOG.md` 361 and its index copy. | Attribute the anonymous-card observation to the original date. Add the historical note if these entries serve as current evidence. The process log already records the public export at line 365. The earlier author request is superseded. |
| Review records, maps and assembled evidence | Package `review/DEFENSE-R1.md` 38, `publish/A/DEFENSE-R1.md` 38, the prior ePrint review in `committee/pack/sources/`, old site inputs, review copies, map quotes, patches, and transcripts. | Preserve the dated record. A present-tense summary can point to the correction. Exact copies and line numbers appear in the inventory, including older claims of finding no formalization at all. |

The inventory lists **221 matching paths** at the scan time. Of these, five are in the monorepo. They comprise three editable publication sources, one rendered PDF and one review minute. Some research-tree matches quote historical wording or describe the package’s own coverage. The site’s overlap sentence and the unqualified Proposition 3.3 sentence are related scope issues. The anonymous-card observation itself remains a valid statement about what the earlier reader saw.

## Comparison with both patch pairs

Both pairs cover the first two README passages and NOVELTY in each target tree. The first pair reports source access. The revised pair adds the successful default-kernel replay, the type comparison and the three axioms. I checked the three revised logs, the release-note manifest and the revision 2 archive digest. All four patches pass a read-only application check. No patch addresses the later 3.3 sentence, report TeX/PDF, project page, site source index or staging copies.

The separate kernel-audit job regenerated the proof inputs. It records a fresh-extraction launcher defect and five machine definitions with different compiled body fingerprints across the copies being merged. The precise public claim concerns the reconstructed root in its chosen environment. An untouched upstream build or independent-kernel replay would be a different claim. [Kernel audit](unpublished:RESULT.md) · [Cycle audit](unpublished:RESULT.md) · [Release-note evidence](unpublished:>)
