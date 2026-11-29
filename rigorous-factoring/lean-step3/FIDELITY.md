# Statement fidelity (phase A, 2026-11-29)

First pass: a locally hosted open-weight reasoning model (GLM), with the prompt of
the brief. Its raw outputs are not published.
Excerpts: `excerpt-program.tex` ([S] lines 4991–5060, 5527–5650, 11623–12125) and
`excerpt-main.tex` (paper §§2–3, Theorem 1; [S] lines 11560–11621). The first run
with `-t 6000` returned empty (all tokens spent on reasoning); the rerun used `-t 24000`.
Second pass: my own reading of each flag against the supplement.

## Summary

| File | MATCH | UNCLEAR | MISMATCH flagged | Real mismatches |
|---|---|---|---|---|
| Program.lean | most schedule, grid, group, cap, slice, draw, rectangle, side and epoch definitions | r09-verbatim parts (elliptic tree, Wiedemann), charge polynomials, internal types | 1 (`batchCut`) | 0 (known, documented) |
| Hypotheses.lean | H03′, H06′, H07′, H12, H13, H14, `rootModuli`, `Pattern`, `Reach` | H01, H02, H05, H08, H09 (not in excerpt), row-index coefficient maps | 1 (H04) | 0 |
| Main.lean | `correct`, halting, `epoch_cost`, `controller_cost`, `main_r44` | technical lemmas | 1 (`main_r44_multitape`) | 0 |

## Flags and resolutions

| Item | Flag | Resolution |
|---|---|---|
| `batchCut` | MISMATCH: (115) is `min(N−1, max(B(v), 2^{E_m}))`; Lean drops `B(v)`. | Known transcription choice (DESIGN T13). The supplement says the maximum equals `2^{E_m}` for large `N` (line 11669); every use is under `∀ᶠ`. No change. |
| H04 `GoodSupply` | MISMATCH: paper says "three quarters good"; Lean asks bad fraction `ε → 0`. | Not a mismatch. "Three quarters" is the *conclusion* after Markov at 1/4 and the union over cells (r09 lines 971–1003: expected bad fraction `D^{−Ω(A)} + e^{−Ω(Λ_d)}`). H04 is r09 verbatim; the Markov step is a phase-B proof. No change. |
| `main_r44_multitape` | MISMATCH: extra hypothesis `MultitapeRefinement`. | Not a mismatch. Theorem 1 assumes "the multitape refinement of Section 2" explicitly ([P] line 565). No change. |
| H03′ | caveat: "at most three distinct primes" is a special case. | Kept and documented (HYPOTHESES risk column): the paper allows a repeated parent of rank two at one prime. H03′ is the distinct-prime case; phase B must check whether the epoch proof needs the rank-two case. |
| `Pattern` | note: lower group products not bounded by `2^{L_{ji}}`. | Not needed: the rectangle recovery already bounds the coordinates; only the terminal gate is a test. No change. |
| H07′ docstring | "displayed entry minus the price" read as garbled. | Docstring of `arrivalCoef` rewritten ("`b + pending_t` without `ξ`", line 11789). Statement unchanged. |
| `bankCoef` | "39 boxes vs rows 20–97 (78)". | Docstring clarified: 39 boxes, one raw and one recognition row each. |
| `epoch_split` | caveat: "GAP at E" in the excerpt. | That GAP is r41's Variant B epoch ([S] §46). r44 uses the r42/r43 epoch, which has no Variant B step ([S] §§47–49). No change. |
| `cost_measurable` | no paper counterpart. | Deliberate (r09 trap T2: the lower integral of a non-measurable cost can undershoot). |

## Amendment (release 2.1.0)

The release review (Astra seat) found that H14 counted `.split 1` as success and that H12
permitted `some 1` on hard inputs, so `fastEpoch` could end without a proper divisor. This
was a real mismatch with the supplement, whose factor exits are proper divisors. Resolution: the
program filters every epoch exit (`properExit`); H03′(i), H05, H09 and H14 count a split only
with a proper divisor; `Main.fastEpoch_exit_proper` and `Main.fastEpoch_not_one` prove in Lean
that no trivial exit remains. See HYPOTHESES.md, "Amendment (release 2.1.0)". The caveats on
H03′ (distinct primes), H06′ (43/64), H13 (the r42 result) and H05 (the 1/(4K) reading) stay
open; HYPOTHESES.md, "Caveats for reviewers", lists them.

