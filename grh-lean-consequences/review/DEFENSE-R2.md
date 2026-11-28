# Defense, publication review round 2

Verdicts: Gemini 4 Carbon READY; Claude Fable 5.2 READY AFTER MINOR FIXES; GPT-6.2 Astra NOT
READY (one MAJOR, four rows still open). One row per item.

| # | Seat | Severity | Item (short) | Ruling | Change |
|---|---|---|---|---|---|
| R2-1 | Astra | MAJOR | `scripts/bridge-build.sh`: the inner `bash -c` can fall through after an exhausted build retry or a failed axiom command to three background `leanchecker` jobs, and the bare `wait` returns 0 even if they fail; `check-all.sh` keeps only lines starting with a quote, so an axiom-command error after all records is lost | Accepted | The sandboxed steps now run in `scripts/bridge-inner.sh` (`set -euo pipefail`): it exits nonzero after three failed builds, exits nonzero if the axiom command fails, keeps the full axiom output in `bridge/.lake/bridge-axioms.txt`, and waits for each `leanchecker` PID separately, failing if any fails. `bwrap` returns that status, and `bridge-build.sh` (under `set -e`) returns it too. `check-all.sh` passes the full, unfiltered axiom output to `check_axioms.py`, which also fails on any `error` line. Negative tests (`scripts/bridge-negative-tests.sh`): a failing axiom command (an error after all eleven valid records) and a failing `leanchecker` job (a missing module between two good ones) each give a nonzero `bridge-build.sh` exit, and `check_axioms.py` rejects the broken output. Results in CHECKS.md §6. |
| R2-2 | Astra | OPEN (A2) | Docstring of `primRoot_final_subgroup` says the factoring of `p − 1` "runs on Rudich–Rousseau's machine" | Accepted | Now: "the last conjunct is the same oracle-call accounting as in `primRoot_final`: Rudich–Rousseau's time bound for `Nat.minFac` applied to the oracle queries used to factor `N` (not a run of `primRoot` on the machine)". Carbon made the same point. |
| R2-3 | Astra | note (A4) | `NOVELTY.md` should cite `PrimRoot.witness_le_of_subgroupBound` for the nonzero nonresidue; `Miller.exists_small_nonresidue` allows `a ≡ 0 mod p` | Accepted | NOVELTY now says `exists_small_nonresidue` allows `a ≡ 0 mod p` and cites `witness_le_of_subgroupBound` for the genuine nonzero nonresidue. |
| R2-4 | Astra | OPEN (A5) | Status block says every result keeps one implication; README says Steps A and B/C "amount to" the weak smoothed bound; the prior Lean proof should be restricted to the subgroup route | Accepted | Status: "one such implication for most results, two for the skeleton route". The prior-work bullet is restricted to the subgroup route ("a bound that implies X", and no Lean proof found for the other routes). "amount to" is now "imply both the log-derivative bound and `∃ C, SmoothedPsiBoundWeak C`". |
| R2-5 | Astra | OPEN (A6) | Bézout row: equal fibres need `gcd(w) = 1` and `M ≠ 0` (counterexample `M = 2`, `w = 0`) | Accepted | The README row now states both conditions and the counterexample. The Lean theorem `primitive_form_fiber_card` already has `[NeZero M]` and `hw : univ.gcd w = 1`; only the prose was loose. |
| R2-6 | Astra | OPEN (A7) | `check-all.sh` line 47 keeps only quote-led lines, so continuation lines and trailing diagnostics are lost | Accepted | As R2-1: the full axiom output is copied and checked. |
| R2-7 | Astra | note | The review copy abbreviates hashes, so SHA-256 verification cannot be checked from it | Refuted (review-copy artifact) | The package's `checks/SHA256SUMS-sources.txt` has full 64-hex SHA-256 sums and `sha256sum -c` passes (CHECKS.md); the abbreviation exists only in the copy sent for review. |
| R2-8 | Fable | minor | Recombination non-vacuity: give a `D12` instance with a nonzero mode, or say once that none is demonstrated | Accepted (sentence) | README §3 and NOVELTY now say: no instance of `D12` with a nonzero mode is demonstrated, so the recombination is shown only as a conditional identity, not as non-vacuous. No instance was added. |
| R2-9 | Fable | minor | In the "Machine checks" bullet, say that `leanchecker` is Lean's own kernel checker, not an independent implementation | Accepted | The bullet now says so, next to "No independent (external) kernel was run". |
| R2-10 | Carbon | optional | Record the round-2 outcome in the disclosure; restore the author's name if it was withheld only for review | Accepted / no change | The disclosure now records round 2 and points to this file. The author's name is in the package; it was withheld only in the review copy. |

## Change list

- Lean (docstring only): `bridge/GrhBridge/PrimRoot.lean` (`primRoot_final_subgroup`).
- Scripts: new `scripts/bridge-inner.sh` (strict sandbox steps, with two test hooks
  `BRIDGE_AXIOMS` and `BRIDGE_CHECK_MODULES`); `scripts/bridge-build.sh` calls it;
  `scripts/check-all.sh` checks the full bridge axiom output; new
  `scripts/bridge-negative-tests.sh` and `scripts/negative/AxiomsBroken.lean`.
- Docs: README (Status block, prior-work scope, skeleton wording, Bézout row, D12 sentence,
  machine-checks bullet, disclosure); NOVELTY (nonresidue citation, D12 sentence); CHECKS.md §6
  (the round-3 partial replay and the negative tests).
- Re-run: core and bridge rebuilt from clean `.lake` under the no-transparent-huge-pages
  wrapper, the bridge positive run, and the negative tests (CHECKS.md §6). The full
  `check-all.sh` replay was not re-run: no core Lean file changed, and the numerics did not
  change.
