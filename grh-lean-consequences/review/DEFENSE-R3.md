# Defense, publication review round 3

Verdicts: Gemini 4 Carbon READY; GPT-6.2 Astra and Claude Fable 5.2 READY AFTER MINOR FIXES; no
dissent. All minor fixes were applied. None changes a Lean statement or an exported claim.

| # | Seat | Item (short) | Ruling | Change |
|---|---|---|---|---|
| R3-1 | Astra 1, Fable 1 | Status: state the skeleton chain correctly; name `miller_witness_grhLean` in the prior-work sentence; qualify the opening of "Prior and parallel work" | Accepted | Status now says the skeleton route keeps the chain GRH ⇒ log-derivative bound (Step A) ⇒ weak smoothed bound (Steps B/C). The prior-work sentence names `primRoot_final_subgroup` and `miller_witness_grhLean` (not `miller_witness_grhLean_smoothed`). The opening of "Prior and parallel work" is restricted to the subgroup route. |
| R3-2 | Astra 2, Fable 5 | Negative tests must require the intended diagnostics; a failed `grep` or `cp` must fail them | Accepted | `scripts/bridge-negative-tests.sh` (`set -euo pipefail`) now requires: for the axiom fault, all eleven records in order followed by the named error `Unknown constant GrhBridge.noSuchDeclaration`, the `FAIL: axiom command` line, and a `check_axioms.py` rejection naming that line; for the checker fault, `FAIL: leanchecker GrhBridge.NoSuchModule` together with both named neighbour successes. It is now a step of `check-all.sh`. |
| R3-3 | Astra 3 | `check-all.sh` counts three success lines instead of checking each module by name | Accepted | It now requires `leanchecker <module> rc=0` for each of `GrhBridge.Statement`, `GrhBridge.PrimRoot` and `GrhBridge.Miller`. |
| R3-4 | Fable 2 | Run the revised `check-all.sh` once in full and replace the transcript | Accepted | Done under the host's no-transparent-huge-pages wrapper; CHECKS.md §1 has the new transcript. |
| R3-5 | Fable 3 | Test hooks: warn when non-default, or unset them in `check-all.sh` | Accepted (both) | `bridge-build.sh` prints a warning when either hook is non-default; `check-all.sh` unsets both at the start. |
| R3-6 | Fable 4 | Confirm that the pins in `bridge-build.sh` are full 40-hex | Confirmed | Lines 23–24 compare with `72fead102f663d5c7a407964a13dc0cf9d977207` and `c91cc3f4947caca8977e81a5d14244f73b5ae2b1`; the review copy abbreviated them. |
| R3-7 | Fable 5 | CHECKS §6: say the three-failed-builds exit is untested | Accepted | Added; notes that a reviewer exercised that path with a stand-in. |
| R3-8 | Fable 6 | Disclosure: one reviewer is an Anthropic model, as are the authoring models | Accepted | One sentence added to the disclosure. |

Also added at the author's request: README "next step" mentions a separate GPL-3.0 bridge, in
preparation, that discharges the subgroup hypothesis from grh-lean through ankeny-grh's
analytic branch (constant 1100, standard axioms); CHECKS.md §3 records that an independent
replay on the author's machine reproduced Sutherland's byte-identical grh-lean exports and
kernel verdicts.
