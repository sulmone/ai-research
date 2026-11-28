# Correction round after an independent review (27 November 2026)

**Credit.** An independent reviewer audited this release and sent a correction patch and two Lean candidates. One candidate is the adapter discussed below. The reviewer works separately from the authoring team; the team received the material as an unsigned handoff authorized by Diana Sulmone. We thank the reviewer. Their findings are the source of every change in this round. (Added in the release review.) The reviewer is unnamed: the audit was an independent AI technical audit, run under a person's direction and separately from the authoring team. Their audit corrected wording and citations and supplied Lean candidates; it is not a human referee report on the proofs, so the statement that no human has refereed this work stands.

**Process.**
1. The coordinating agent ruled each hunk of the reviewer's patch against the current text. It verified the external citations against primary sources and amended the patch.
2. The AI committee (GPT-6.2 Astra, Gemini 4 Carbon, Claude Fable 5.2) reviewed the amended patch. Verdicts for this package: Carbon "apply as proposed"; Astra and Fable "apply with these changes".
3. Every committee change is applied. Where two seats differ, the stricter wording is used.
4. Per the release decision of 27 November 2026, the GPL bridge is described as "in preparation (not yet published)". No bridge link is given.

**No Lean file changed.** The SHA-256 of every `.lean` file in `code/` equals the pre-round value (see "Checks" below).

## Reviewer's patch: one row per hunk (numbering of the reviewer's patch)

| Hunk | Place | Ruling | Change made |
|---|---|---|---|
| H01 (A part) | root README, package A paragraph and the GRH implication | accepted in part | Kept the Miller disclaimer ("not new and weaker than parallel work"), which the patch deleted. Credited ankeny-grh/erdos-985 for the substantive smoothed estimates. |
| H15 | NOVELTY.md, search method | accepted | "The original survey did not build these works", plus the local replay |
| H16 | NOVELTY.md, "Separate bridges" | accepted, amended | names `Ankeny.norm_bachSum_le` and `Erdos985.Analytic.bach_principal_of_GRH` as prior work; describes what the adapter adds |
| H17 | README, page count | accepted (optional) | "(8 pages)" dropped; the PDF is still 8 pages |
| H18 | README, figure caption | accepted | "open in this package"; bridge "in preparation (not yet published)" |
| H19 | README, Status | accepted, amended | names the prior estimates; keeps "we found no Lean proof" for `BachLemma21` and Step A / Steps B/C |
| H20 | README, assumption table | accepted, amended | keeps "not found in Lean"; credits the prior estimates for the smoothed row |
| H21 | README, prior work | accepted, amended | keeps "Read these first." |
| H22 | README, analytic hypothesis section | accepted | new paragraph "Separate local checks on 27 November 2026" |
| H23–H25 | paper/FIDELITY.md | accepted | review-history sentence; row 8 (the report's review round) |
| H26–H27 | chain.d2 | accepted | "open in this package"; bridge box re-labelled; figure re-rendered |
| H28–H32 | paper.tex | accepted (H28 and H30 amended, as H19/H20) | mirrors the README |
| H33 | refs.bib | accepted | `erdos-985` added to CONJ |

## Committee items (round r1)

| Seat | Item | Ruling | Change made |
|---|---|---|---|
| Astra | H01: "discharges it" can be read as covering `miller_witness_grhLean` at C = 2 | accepted | root README: "discharges the subgroup hypothesis at C = 1100" |
| Astra | Update the README sentence that says the predicates are not connected in Lean | accepted | README and paper: the separate bridge proves the implication (`GrhBachBridge.ours_of_ankeny`); nothing in this package checks it |
| Astra | Root README: replace "no theorem here is yet a consequence of GRH alone" | accepted | "The released primitive-root and Miller declarations still require explicit analytic hypotheses." |
| Astra | H24: the FIDELITY row pointed to the old "next step" sentence | accepted | it now points to "Separate local checks on 27 November 2026" |
| Astra, Fable | Soften NOVELTY's "adds only …"; say the replay is not refereed | accepted | "In our reading … The replay is local and has not been independently refereed." Also added in the README, the paper and the root README. |
| Astra, Fable | Resolve the "unreleased" status line | accepted (release decision) | every mention now says "in preparation (not yet published)" |
| Fable | Keep the qualifiers next to "discharged" in chain.d2 | already satisfied | box label "in preparation, not yet published; outside this package" |
| Carbon | Keep "unreleased" unless the bridge is public | consistent | as above |

## Checks for this round (run by the coordinating agent)

- `paper/paper.pdf` rebuilt with `sh paper/build.sh`: 8 pages, no overfull boxes, no undefined references or citations.
- `paper/figures/chain.svg` and `chain.pdf` re-rendered with d2 v0.9.0.
- Lean hash check: the SHA-256 of all `.lean` files under `code/` equals the pre-round tree, so no Lean file changed. The GPL bridge's list of package A files is therefore unaffected.
- Repository scans (private terms, relative links): see the release record of this round.
