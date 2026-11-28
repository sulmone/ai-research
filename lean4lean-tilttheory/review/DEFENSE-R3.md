# Round 3: answers to the reviewers

All three: READY AFTER MINOR FIXES; no continuing technical dissent. One row per item. No new
checker runs in round 3; the declaration-set diffs were re-run from re-made exports (their hashes
match the recorded ones) so that their outputs could be shipped.

## Digests and pins (Carbon Major 1 / A-R2-6, Fable 2.1)

The 12-hex values the reviewers saw were made by the transport scrubber, not by the package. The
host verified the real files, and we re-ran the check on them (2026-11-27, round 3):

```
$ awk '{print length($1)}' results/exports-4.35.sha256 | sort | uniq -c
     24 64
$ awk '{print length($1)}' results/export-hashes.sha256 | sort | uniq -c
      7 64
$ grep -oE '\b[0-9a-f]{12,64}\b' README.md | awk '{print length($1)}' | sort | uniq -c
     15 40
     10 64
```

So every digest has 64 hex characters and every hex pin in the README has 40 (commits) or 64
(sha256); no 12-character pin is left. `sha256sum --check` on two v4.35.0 re-exports printed
"OK" in round 2. The same digest-length check is part of the mechanical check (README, "Mechanical check of the
numbers").

## Astra

| # | Item | Answer |
|---|---|---|
| A-R3-1 | "failed on the 137,296th declaration" | Accepted, in the README and the TSV. |
| A-R3-2 | `count-decls.py` total included expression records; F-R2-1 subtraction reversed | Accepted. The script now sums only the six declaration kinds and also prints lean4lean's count (quot counted once). On the re-made exports it gives 77,927 (unchanged), 77,923 (`m-before-aux`), 77,926 (`m-before-aux2`) and 77,924 (patched), exactly lean4lean's numbers. DEFENSE-R2 F-R2-1 now says "unpatched minus patched". |
| A-R3-3 | Evidence summaries | Accepted. `l4l-patched-full.log.meta` now has "checker: checked 216561 declarations" from its log. For `a-tiltTheoryC._proof_2` (and for `vU`, `orig`) the `.meta` now carries the systemd journal lines: "killed by the OOM killer", "Failed with result 'oom-kill'", and the memory peak (9.7G, 31.9G, 63.5G; GiB). DEFENSE-R2 F-R2-8 now says the axiom-substitution run was attempted and stopped during parsing. |
| A-R3-4 | Recipe checks | Accepted. The final full-manifest checks no longer use `--ignore-missing` (it is mentioned only for partial checks). The default-stack patched whole run is now written as `l4l-m-full-stack8m`, the row it reproduces. |
| A-R3-5 | Number check | Superseded after round 3: every reported number is checked mechanically against the run records by `code/scripts/verify-numbers.py` (README, "Mechanical check of the numbers"); no manual check is planned. |

## Fable

| # | Item | Answer |
|---|---|---|
| F-R2-2 residue | What the 4,885 counted | Accepted: the README says the compare API reports 4,885 commits on `main` not in the merge commit, and that we infer this from frequent batch merges (PR numbers 5666 to 9551 in 36 hours). |
| F-R2-8 | Experiment not done, in "The quotientPair stop" | Accepted: that section now says the axiomatization was not done, and that one attempt was stopped during parsing. |
| F-R3-1 | v4.35 digests are of re-exports | Accepted: the Files entry says only `patched-full` was hashed at measurement time, that the other 23 are tied to the measured exports by size only, and (implicitly) that "OK" checks the re-exports against their own digests. |
| F-R3-2 | `m-before-aux2` smaller than `m-before-aux` | Accepted: one line; not investigated, inferred to come from a different traversal order of the roots. |
| F-R3-3 | `decl-set-diff.py` limits; ship outputs | Accepted: the README states kind-and-name only, inductives listed by type/constructor/recursor names, and the same-build argument; the three outputs are in `results/decl-set-diff-*.txt`. |
| F-R3-4 | Round-2 time window | The window covers all round-2 work. The v4.35.0 build start/end times are now shipped (`results/logs/build-435-{orig,full,compact}.time`: 17:36 to 17:39, 17:45 to 17:55, 17:59 to 18:02); the 21 state-a exports ran 17:39 to 17:45 and the `m-before-aux2` run 17:33 to 17:36. |
| F-R3-5 | Header | Accepted: it now names all three review rounds. |
| F-R3-6 | Full pins in the recipe | Already so in the real file (`git checkout` uses the 40-character commits); see "Digests and pins". |
| F-R2-11 | Number check | As A-R3-5. |

## Carbon

| # | Item | Answer |
|---|---|---|
| C-R3-M1 | 12-hex digests and pins | See "Digests and pins": transport scrubber; real files verified by the host and by us. |
| C-R3-1 | Header | As F-R3-5. |
| C-R3-2 | `decl-set-diff.py` prints records/names, not lean4lean counts | Accepted: said in the README, next to the counts reconciliation. |
| C-R3-3 | Number check | As A-R3-5. |
