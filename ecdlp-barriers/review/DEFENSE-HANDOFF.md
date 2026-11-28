# Correction round after an independent review (27 November 2026)

**Credit.** An independent reviewer audited this release and sent a correction patch. The reviewer works separately from the authoring team. We thank the reviewer. Their findings are the source of every change in this round, including the new bound under (H-loc)(b). (Added in the release review.) The reviewer is unnamed: the audit was an independent AI technical audit, run under a person's direction and separately from the authoring team. Their audit corrected wording and citations and proposed one new bound, which the committee checked; it is not a human referee report on the proofs, so the statement that no human has refereed this work stands.

**Process.**
1. The coordinating agent ruled each hunk against the current text.
2. The AI committee (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) reviewed the amended patch. Verdicts: Fable "apply as proposed"; Astra and Carbon "apply with these changes".
3. Every committee change is applied. Where seats differ, the stricter wording is used.

## Reviewer's patch: one row per hunk

| Hunk | Place | Ruling | Change made |
|---|---|---|---|
| H01 (C part) | root README | accepted | the computations are exact apart from the floating-point eigenvalue estimate in `expander.py`; status names the version 3.2 round |
| H02 | README, Barrier 3 row and the closing paragraph | accepted, amended | the (b) bound added; the (a) heuristic kept; "None of these is a lower bound for ECDLP" kept, which the patch had deleted |
| H03 | paper/FIDELITY.md | declined as written | it recorded the reviewer's own render counts. The section for this round comes from our own run. |
| H04 | paper, abstract | accepted | "The section presents six points"; L = 16 narrowed to M = 16P, q_t ≥ 1 and level < u′ on the schedule, as in §3.3 (i)/(ii); Barrier 3 under (H-loc) |
| H05 | paper, §1.2 key-size sentence | accepted, amended (committee) | see Carbon's and Astra's items below |
| H06 | paper, scope table | accepted | "(q_t ≥ 1)", "M = 16P" |
| H07 | paper, after Theorem 4.2 | accepted; **new mathematics** | under (b), with independent seeds, no genericity filter, m ≥ 3 and r > 2: |Q_i| = r − 1, so |E_int| ≥ (m/2) log₂(r − 1). Verified by the coordinating agent, Astra, Carbon and Fable. The (a) estimate stays heuristic. |

## Committee items (round r1)

| Seat | Item | Ruling | Change made |
|---|---|---|---|
| Carbon | "demonstrate no concrete speed-up" is a category error for barriers | accepted | README: "The engine algorithms they analyze have asymptotic running-time bounds, with enormous and inexplicit constants, and demonstrate no concrete speed-up …". Paper §1.2: "The engine algorithms analyzed here have asymptotic running-time bounds and demonstrate no concrete speed-up …". |
| Astra | Scope "asymptotic" to running-time implications (H07 and the packet certificates are finite) | accepted | as above |
| Astra | Keep "None of these is a lower bound for ECDLP" and "enormous and inexplicit constants" | accepted | README closing paragraph |
| Astra | Carry H04/H06 into the README parity row and the detailed L = 16 bullet | accepted | both state M = 16P, q_t ≥ 1 at the read node, and level < u′ on the certified additive schedule |
| Astra | Barrier 3: name seed-uniformity and support-exactness; (a) needs covering; the 2026/3020 address fails (b) | accepted | README row and abstract |
| Carbon | H07: does (b) make every nonzero point appear in each block? | verified; made explicit | Theorem 4.2's (H-loc)(b) already says "every P ≠ O is P_j(seed_j, h_0) for some seed". The size remark now cites this covering clause and adds "(possible since r > 2) … both are nonzero, also when S = O". |
| Fable | Keep "no deployed system is affected" (optional) | not applied | Astra judged the removal justified; the replacement wording is the measured form |

## Checks for this round (run by the coordinating agent)

- `paper/paper.pdf` rebuilt: 27 pages, no overfull boxes, no undefined references or citations.
- `python3 paper/fidelity_check.py` and `bash code/run_all.sh`: see the round section in `paper/FIDELITY.md`.
