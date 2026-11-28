# Numerical observations

Not part of the Lean proofs. `scripts/check-all.sh` re-runs both scripts and compares their
result lines with the `*.recorded.out` files.

- `check_bach_lemma21.py`: largest observed ratios for `BachLemma21` on the grids it prints.
  Recorded output: unchanged from the original research run (`*.recorded-original.out`).
- `check_miller_bach.py 2000000 30000`: least Miller witnesses for odd composites
  `n ≤ 2·10⁶`, and `BachSubgroupBound 2` for `n ≤ 30000`. Changed while packaging: the script
  now prints its domain and skips `n = 2`, whose unit group is trivial (so the hypothesis holds
  there vacuously). The original run listed `n = 2` as the one exception (`1 [2]`); the
  revised run reports `0 []`. All other result lines are identical
  (`check_miller_bach.recorded-original.out`).
