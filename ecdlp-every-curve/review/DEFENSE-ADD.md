# Defense: committee round on the version 1.3 additions (27 November 2026)

Seats: GPT-6.2 Astra (OpenAI, through Codex, read-only file access), Gemini 4 Carbon (Google, text only), Claude Fable 5.2 (Anthropic, text only). The round reviewed only the version 1.3 additions: the wire-level test of Lemma 4.3 (`code/wire_test/`), the Lean proofs of Section 7 (`code/lean/`), and their text in the paper. All three seats ruled **READY AFTER MINOR FIXES**. No fix changes a mathematical claim; all are wording, scope or status corrections.

Where the seats differed on a stale passage (edit in place, or leave it flagged), we followed the stricter ruling and edited it.

| # | Seat | Item | Ruling | Change |
|---|---|---|---|---|
| 1 | Astra | Version line: "Lean proofs of Section 7" can be read as covering the deterministic algorithm | accepted | `\date` now says "Lean proofs of selected group-theoretic statements of Section 7". |
| 2 | Astra | The wire-test README omits the 9 sampled m = 3 configurations (all first-slot seeds × sampled second/third-slot pairs) | accepted | `code/wire_test/README.md` now lists the 38 sampled configurations as 16 (m = 2), 9 (m = 3) and 13 (m = 4, 5). |
| 3 | Astra | "Parsimonious on these instances" justified; shared wires traced to the intended bits in all 132 graphs | noted | None. |
| 4 | Astra | Name the schoolbook multiplier when the network is first named, in both passages | accepted | §4.3 and §12 item 1 now say "with a schoolbook multiplier in place of Bochum's Theorem 3 multiplier" at first mention. |
| 5 | Astra | §12: "still open" for the size bounds suggests a mathematical gap; say "proved on paper and untested here" | accepted | §12 item 1: "Not tested here: ... the O(mb) edge and O(b^{3/4}) degree bounds, which are proved on paper and untested here." |
| 6 | Astra, Carbon | Qualify "contracted exactly": int64 counts, guard after each merge, exact replay on 3 of 132 configurations | accepted (Fable: may stay at code level) | §4.3 adds: "counts are kept in 64-bit integers with an overflow guard after each row merge, and an exact-integer replay on 3 of the configurations found no merges". |
| 7 | Astra | Earlier records (2680 whole networks, larger-prime gadgets) and the curve-specific controls are properly distinguished in CHECKS.md | noted | None. |
| 8 | Astra, Carbon | Machine-checked paragraph: mention that Prop 7.3 is formalized over an abstract surjective tuple type | accepted (Fable: no flag needed) | §7.2 paragraph adds "(Proposition 7.3 over an abstract tuple type with a surjective value map)". |
| 9 | Astra | Thm 7.5: say "the abstract necessity argument and both directions for the blocked system" | accepted | §7.2 paragraph reworded so. |
| 10 | Astra | Cor 7.6: replace "that corollary's listed examples" by the actual instances | accepted | §7.2 paragraph lists C₂×C₂ with P = (1,0), Z/4 with P = 2, Z/4×Z/2 with P = (2,0) and with P = (0,1). |
| 11 | Astra, Carbon | Abstract: name both Lean projects (Fable: may stay) | edit | Abstract adds: "and the group theory of Section 7 has Lean proofs in this package's code/lean/ (Section 7.2; added in version 1.3)". |
| 12 | Astra | §0 label key: [L] refers only to the companion repository | edit | [L] now also covers "[L, code/lean/]", this package's Lean project. |
| 13 | Astra, Carbon | §7.1 Lean note after Prop 7.3, "The anchored form ... is paper-only" (missed by the A5 list), and the statement labels | edit | The note now says the anchored form is proved in Lean in code/lean/; Props 7.2–7.3, Thm 7.5 and Cor 7.6 carry scoped "[L, code/lean/]" labels (Cor 7.6: the coprime implication and the listed instances). |
| 14 | Astra, Carbon, Fable | §9 status table, "Parsimonious decomposition network ... no wire-level test [O]" | edit | Now: "wire-level test at small sizes with a schoolbook multiplier [X] (version 1.3); Bochum's Theorem 3 multiplier and the size and degree bounds untested". |
| 15 | Astra, Carbon, Fable | §9 rows: anchored Stage II "anchored form paper-only"; Thm 7.5; Cor 7.6 | edit | Anchored existence and soundness [L, code/lean/], loop and cost paper-only; Thm 7.5 [L, code/lean/]; Cor 7.6 coprime implication and instances [L, code/lean/], Z/r² family and exponent-e repair paper-only. |
| 16 | Astra, Carbon | §10 introduction (Fable: may stay, still true of its referent) | edit | Adds that the wire-level test is separate (`code/wire_test/`, own records, also run by `code/run_all.sh`). The original sentence about the §10 scripts stays. |
| 17 | Astra; Carbon, Fable (may stay) | §11: scope "What is not in Lean" to the companion repository | edit | §11 introduction adds that the column refers to that repository only and points to code/lean/ for Props 7.2–7.3, Thm 7.5 and Cor 7.6. The table is unchanged. |
| 18 | Astra, Carbon, Fable | §12 item 4: "The anchored Propositions 7.2–7.3 are paper-only" | edit | Now: they have Lean proofs since version 1.3; Lemma 7.4(b)–(c), the loop and the cost are paper-only. The inherited-engine and filter qualifications stay. |
| 19 | Astra, Carbon, Fable | §13 density-argument item, "It is not in Lean" | edit | Now: "Since version 1.3 it is also proved in Lean (code/lean/, thm_7_5_core)". The reduced-independent-review disclosure stays. |
| 20 | Astra, Carbon (Fable: may stay) | §13 Machine-checks item, "Everything else in this note is a paper proof"; identify the second formalization project | edit | Machine checks now cover the Lean of §11 and of code/lean/, and "apart from the finite computations marked [X]"; the Lean-files item names code/lean/; the provenance appendix names the two further internal jobs. Dated review history kept. |
| 21 | Astra, Carbon, Fable | Replace "(to be run)" once the round closes, in §13 and README.md | accepted | §13 additions paragraph now records the round and its outcome and lists the in-place edits; README.md updated in two places. |
| 22 | Carbon | A2 writes "m ≥ 4 only for p ≤ 7" while m = 5 only at p = 5 | noted (Fable: a loose superset, not an overclaim) | None in the paper; the README states the exact limits. |
| 23 | Carbon, Fable | A3 claims and axiom report match; differences complete; no overclaim | noted | None. |
| 24 | Fable | Record the in-place edits as intended differences in FIDELITY.md and rerun fidelity_check.py | accepted | `paper/FIDELITY.md`, new section "After the committee round": 63 hunks, each mapped to an addition or fix. |

Also kept, as instructed by the coordinator: §11's path `code/GrhConsequences/Eprint3020/` (the companion repository's layout), changed before this round.

Checks after the fixes: PDF rebuilt (29 pages, no undefined references); `fidelity_check.py` (63 hunks, 0 reference hunks, 54 labels, 0 mismatches). No file under `code/` changed except `code/wire_test/README.md`, so `code/run_all.sh` and `code/lean/build.sh` were not re-run for this round; their results are those recorded in `CHECKS.md`.
