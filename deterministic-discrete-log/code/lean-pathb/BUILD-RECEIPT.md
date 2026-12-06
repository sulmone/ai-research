# Clean-Room Build Receipt — `lean-pathb`

- **Date:** 2026-12-05 (UTC)
- **Theorem verified:** `DLP.unconditional_theorem_1_1_time_space` (`DLP/FullPathB.lean`)
- **Lean toolchain:** `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- **Mathlib4 pin:** `0df444a360eaa60ab8c11dca51a86af692955474` (read-only prebuilt store)
- **Anthropic `eth` pin:** `6bb031d7ecd6f25331359cd20e5d4333f389da9b` (`anthropics/formal-math`, `eth/`, read-only prebuilt 596-module proof tree + `statements/GivenStatement.lean` compiled fresh into the isolated build dir)
- **Resource isolation:** Dedicated `systemd-run --user --scope` with `MemoryMax=16G`, `JOBS=4`, `LEAN_NUM_THREADS=1`, `OMP_NUM_THREADS=1`.
- **Clean-room guard:** `verify.sh` asserted zero prebuilt Path B `.olean` files on external `LEAN_PATH` before building, compiled all 97 Path B `.lean` files from scratch into a fresh temporary directory, verified `Check.lean` with `-DwarningAsError=true`, and removed the temporary build directory on exit.

## Results

| Metric | Value |
| --- | --- |
| Closure Path B modules (matching independent audit `tier2-closure-sources.tsv`) | 96 modules (22,105 LOC) |
| Capstone module (`DLP/FullPathB.lean`) | 1 module (27 LOC) |
| Total Path B proof modules compiled from scratch | 97 modules (22,132 LOC) |
| SHA-256 bit-for-bit matches vs independent audit manifest | 96 / 96 (0 mismatches) |
| `DLP/FullPathB.lean` SHA-256 | `8eee2bd4816cf6ca5d88a40bb4d9bfd523228a7014d5ca1a7bf2c5467a81e006` |
| Cold-build time (97 Path B modules, `-j4`) | 199.51 s |
| Total `verify.sh` time (97 modules + `Check.lean`) | 202.502 s (3m29s total wall time including `GivenStatement.lean`) |
| `Check.lean` warnings / errors (`-DwarningAsError=true`) | 0 |
| Temporary `.olean` / `.build` artifacts remaining in `lean-pathb/` | 0 |

## Exact Axiom Output (`AXIOMS.log`)

```text
'DLP.unconditional_theorem_1_1_time_space' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Source Hygiene Check

- Scanned all 97 Path B `.lean` files and all release scripts/docs for hardcoded absolute local paths, hostnames, usernames, and secrets: **0 hits**.
- Refusal tests on `verify.sh` confirmed fail-closed rejection of prebuilt Path B `.olean`s on external `LEAN_PATH` and missing `--eth-build`.
