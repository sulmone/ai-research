# Checks

This project reports measurements, not new Lean theorems. Its checks, and where their records are:

| Check | Result | Record |
|---|---|---|
| Patch applies to `main` 8c828eda and gives the measured file | yes (`git apply`) | README, "The change" |
| v4.35.0 patches apply to grh-lean 72fead10 (`full`, `pr5666-only`, `compact-port`; `pr5666-only` + `plus-pr5666-followup` = `full`) | yes | README, recipe for v4.35.0 |
| Whole patched `main` builds (23,291 jobs) | yes | README, "Whole tree" |
| `#print axioms` of the five theorems, with and without the change | `[propext, Classical.choice, Quot.sound]` | `results/axioms-*.txt` |
| `tiltTheory = tiltTheoryOrig := rfl` on the patched build | accepted | `code/checks/Fidelity.lean`, `results/fidelity-main-8c828eda-patched.txt` |
| Revised docstring leaves kernel terms unchanged | whole export byte-identical | `results/export-hashes.sha256` |
| Re-made `main` exports match recorded digests | yes | `results/export-hashes.sha256` |
| v4.35.0 recipe re-run in fresh directories, per source state | sizes match all recorded sizes; `patched-full` sha256 matches | `results/exports-4.35.sha256`, `results/logs/build-435-*.time` |
| Publication renaming of the bisection files (internal label → `Tlt`) | 20 rows re-exported: 13 same size, 7 differ by 1–8 bytes; `dFac` compared line by line: only 8 numeric name components differ | `results/rename-check-dFac.txt`, `results/exports-4.35.sha256` |
| Declaration-set comparisons | `m-before` minus `m-before-aux2` = `def tiltTheory` | `results/decl-set-diff-*.txt` |
| Every run's record | `.meta` and `.mem` | `results/logs/` |
| Minimal reproducers (2026-11-28 addendum): every run in the tables of `code/repro/README.md` and README "Minimal reproducers" | one record per run (`.meta`, and `.mem`, `.log`, `.info` where made) | `results/repro/` |
| The three OOM kills of the reproducer records (`l4l-reproA`, `chk-ReproB-4G`, and the diagnostic `l4l-reproA-head`) | memory-cgroup kills: systemd "oom-kill" and kernel `constraint=CONSTRAINT_MEMCG` | journal and kernel lines quoted in their `.meta` |
| Re-run of 11 commands on the shipped files after packaging, outside the sandbox (all five `lean` files, `leanchecker` on `ReproA1` and `ReproB`, three exports, lean4lean on `ReproB`) | same outcomes; exports byte-identical | `results/repro/rerun-*`, `results/repro/rerun-exports-check.txt` |
| The two `ReproA` exports | declaration sets (kind, name) differ only by `thm reproA` / `thm reproA_same` | `results/repro/decl-set-diff-reproA-vs-reproA_same.txt` |
| Reproducer digests | 3 exports, 4 binaries, 5 source files, 64 hex each | `results/repro/exports.sha256`, `results/repro/tool-hashes.txt`, `results/repro/sources.sha256` |
| Shipped records free of host paths | the scan finds nothing in `results/repro/`; in `code/repro/scripts/` it finds only paths inside the sandbox (`/home/sbx`, `/tmp`). Host paths in the records are replaced by the placeholders listed in `code/repro/README.md`; the host name, user name and internal job labels were scanned for separately (no hits) | `grep -rnE '/home/\|/tmp/' results/repro code/repro` |
| Upstream items cited (#5996, #5666, #7560, #8358, lean4#15607) and searches for earlier reports of `ReproA` | read through the GitHub API on 2026-11-28; quoted sentences checked verbatim against the bodies | `results/external/upstream-items.txt` |
| Digest format | 31 lines of 64 hex | `awk '{print length($1)}' results/*.sha256 \| sort \| uniq -c` |

| Every reported number against the run records (`code/scripts/verify-numbers.py`) | 490 numbers OK, 10 exempt, 0 mismatches, 0 without a source | `results/verify-numbers.out`, `results/verify-selftest.out` |
