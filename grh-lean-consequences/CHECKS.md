# Checks

> **In this monorepo folder, the Lake project is `code/`.** Every command and every path
> below (`scripts/…`, `checks/…`, `GrhConsequences/…`, `bridge/…`) is relative to `code/`; run
> them after `cd code`, or run the whole replay from the project root with
> `bash code/scripts/check-all.sh`. The hash check is `cd code && sha256sum -c
> checks/SHA256SUMS-sources.txt`. The runs below were made in the release package, whose root
> had the same layout as `code/`.

Everything below was re-run on 27 November 2026, after the round-3 fixes, from inside this
package directory and from a clean state: `scripts/check-all.sh` deletes `.lake` and
`bridge/.lake`, so Lake re-clones Mathlib, its dependencies, grh-lean and Rudich–Rousseau, and
`lake exe cache get` downloads Mathlib's prebuilt files (trusted, not rebuilt). grh-lean and
Rudich–Rousseau are built from source. Logs are in `checks/`; absolute paths in them are
shortened to `<pkg>` and `~`. Logs from before the revisions are in `checks/pre-revision/`.

Environment: Linux x86_64; Lean 4.35.0 (commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc);
Lake 5.0.0; Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679; bubblewrap 0.9.0; git 2.43.0;
Python 3.12.3; uv 0.9.5 (NumPy 2.5.5, SymPy 1.14.0). Up to 32 Lean threads. The host was shared
with other jobs.

Source file hashes (current sources, after the round-3 changes): `checks/SHA256SUMS-sources.txt`
(`sha256sum -c checks/SHA256SUMS-sources.txt`).

> **The clean replay after the round-3 fixes passed** (`ALL CHECKS PASSED`, `EXIT=0`, wall time
> 25 min), run under the host's no-transparent-huge-pages wrapper
> (`python3 -I nothp.py scripts/check-all.sh`, which disables transparent huge pages for the
> process and its children; earlier runs on this host stalled on huge-page compaction).
> `leanchecker` runs 4 at a time and the bridge uses `LEAN_NUM_THREADS=12` (Lake has no `-j`
> option).

## 1. One-command replay: `scripts/check-all.sh`

The script stops at the first failing step (`set -euo pipefail`, no masked commands) and prints
`ALL CHECKS PASSED` only at the end. Output (`checks/check-all.out`):

```
== forbidden-token scan: this package
none
== core: clean build
Build completed successfully (9070 jobs).
declarations listed: 93; records found: 93; failures: 0
== core: Lean kernel replay of every module (leanchecker, 4 in parallel)
modules replayed: 22 of 22
== bridge: fetch
fetch OK: grh-lean 72fead1, Rudich-Rousseau c91cc3f
== forbidden-token scan: third-party trees (report)
GRH/grh-compact: 9 matching lines (see checks/scan-GRH.txt)
SubexponentialDeterministicFactoring: 2 matching lines (see checks/scan-SubexponentialDeterministicFactoring.txt)
== bridge: sandboxed build
Build completed successfully (10003 jobs).
declarations listed: 11; records found: 11; failures: 0
bridge modules replayed by leanchecker: GrhBridge.Statement, GrhBridge.PrimRoot, GrhBridge.Miller
== numerics
bach21 matches recorded
miller matches recorded
== bridge: negative tests
axioms: bridge-build.sh exit 1 (nonzero, as required)
axioms: all 11 records, in order, then the named error (as required)
check_axioms.py: rejects the broken output, naming the error line (as required)
checker: bridge-build.sh exit 1 (nonzero, as required)
checker: the missing module fails and both named neighbours pass (as required)
NEGATIVE TESTS PASSED
ALL CHECKS PASSED

real	25m0.183s
user	10m43.771s
sys	7m59.466s
EXIT=0
```

### 1a. Forbidden tokens, this package

`grep` over every Lean file of the core library, the bridge and the scripts for `sorry`,
`admit`, `native_decide`, `skipKernelTC`, `set_option` with `kernel` or `debug`, `axiom`
declarations, `implemented_by`, `@[extern`, `ofReduceBool` and `unsafe`. Result: none (one
comment says "no `native_decide`" and is excluded).

### 1b. Core library, clean build and axioms

```
lake exe cache get && lake build                          # checks/core-build.log
lake env lean scripts/Axioms.lean                         # checks/core-axioms.txt
python3 -I scripts/check_axioms.py scripts/Axioms.lean checks/core-axioms.txt
```

- `Build completed successfully (9070 jobs).`
- `check_axioms.py`: 93 declarations listed, 93 records, 0 failures. Every declaration's axioms
  are a subset of `{propext, Classical.choice, Quot.sound}`.
- The build also runs the kernel `decide` checks (`Miller/Checks.lean`: all odd composites
  below 1000; `Eprint3020/CosetUpdateExample.lean`: the mod-12 example) and the `#eval`s in
  `PrimRoot/Algorithm.lean` (`primRoot Nat.minFac 103 103 = 43`,
  `primRoot Nat.minFac 1000003 1000003 = 32032`; compiled evaluation, not proofs).

### 1c. Core library, kernel replay

`lake env leanchecker <module>` for each of the 22 modules, 4 at a time (`checks/core-leanchecker.txt`):
all 22 pass. `leanchecker` re-checks every declaration of the module in the Lean kernel,
from the compiled files.

### 1d. Bridge: fetch, third-party scan, sandboxed build

- Fetch (network): Lake clones grh-lean through `subDir = "grh-compact"` and Rudich–Rousseau
  and reads their `lakefile.toml` files (data, no code); the script checks the two commits:
  `fetch OK: grh-lean 72fead1, Rudich-Rousseau c91cc3f`.
- Third-party scan (report only, `checks/scan-GRH.txt`, `checks/scan-SubexponentialDeterministicFactoring.txt`),
  same patterns as 1a, over all `.lean` sources of the two trees:
  grh-lean compact: 9 lines. Five are the `sorry`s of `Challenge.lean` (the statement file for
  `lake comparator`, not imported by `Main` or by the bridge); one is that file's comment; three
  are the English word "admit" in comments. Rudich–Rousseau: 2 lines, the `sorry` of their
  `Challenge.lean` (statement file, not imported by `Solution`) and a comment saying "no
  `native_decide`". No `native_decide`, `skipKernelTC`, kernel or debug `set_option`, `axiom`
  declaration, `implemented_by`, `extern`, `ofReduceBool` or `unsafe` in either tree.
- Build (`scripts/bridge-build.sh build`, bubblewrap with `--unshare-all`: no network; the whole
  package read-only except four build directories; `LEAN_NUM_THREADS=12`, since Lake has no `-j` option): `Build completed successfully (10003 jobs).` First attempt, no retry.
- `#print axioms` (`checks/bridge-axioms.txt`), checked by `check_axioms.py`: 11 declarations, 11 records, 0 failures:

```
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'Factoring.subexponentialRate' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.grh_statement_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.rrTheorem1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.deterministic_primRoot_bach_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.deterministic_primRoot_skeleton_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.primRoot_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.primRoot_final_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.miller_witness_grhLean' depends on axioms: [propext, Classical.choice, Quot.sound]
'GrhBridge.miller_witness_grhLean_smoothed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- `leanchecker` replays the three bridge modules inside the sandbox; `check-all.sh` requires a
  success line for each module by name: all three pass.
- `GrhBridge.grh_statement_agrees` is `Iff.rfl` between our copy of the GRH statement and
  grh-lean's: a convenience check that the copy is exact.

### 1e. Numerical observations (not part of the Lean proofs)

```
cd scripts/numerics
uv run --no-project --with numpy==2.5.5 --with sympy==1.14.0 python -I check_bach_lemma21.py
python3 -I check_miller_bach.py 2000000 30000
```

The result lines match `*.recorded.out`:

```
domain: p in primes 3..397 and p = 1009, 10007; real x on the grids 1 + 0.37 k < 200 and 200 + 7.3 k < 20000 (observations on these grids only)
max |S0 - x/2|/sqrt(x) = 0.8645940742967678 at (3, np.float64(5.070000000000001))
max |S_chi|/(sqrt(x) log p) = 0.4922982891179975 at (19, 5, np.float64(2244.000000000003))

part1 domain: odd composite n <= N1
part1 N1=2000000: odd composites with least witness > 2 ln^2 n: 0 []
part1 worst ratio a/ln^2 n: n=9 a=2 ratio=0.4143
part1 histogram of least witness: {2: 850994, 3: 70, 5: 3}
part2 domain: 2 <= n <= N2, skipping n whose unit group is trivial (n = 2)
part2 N2=30000: n with a proper subgroup containing all 1..floor(2 ln^2 n): 0 []
```

`check_bach_lemma21.py` output is identical to the original research run. In
`check_miller_bach.py`, one line changed on purpose while packaging: the script now skips
`n = 2` (trivial unit group, no proper subgroup), so part 2 reports `0 []` where the original
reported `1 [2]`; it also prints its domain. Both original outputs are kept as
`*.recorded-original.out`. These are observations on finite ranges and grids; they do not test
GRH.

### 1f. Bridge negative tests (`scripts/bridge-negative-tests.sh`)

Each injected failure must make `scripts/bridge-build.sh build` exit nonzero **and** produce
the intended diagnostics; a failed `grep`, `cp` or check fails the test (`set -euo pipefail`).
The test hooks are environment variables that `check-all.sh` unsets for the normal run;
`bridge-build.sh` prints a warning when either is set to a non-default value.

- Axiom fault (`BRIDGE_AXIOMS=../scripts/negative/AxiomsBroken.lean`): all eleven records, in
  order, then the error `Unknown constant GrhBridge.noSuchDeclaration`; exit 1; the
  `FAIL: axiom command` line; and `check_axioms.py` rejects that output, naming the error line.
- Checker fault (`BRIDGE_CHECK_MODULES="GrhBridge.Statement GrhBridge.NoSuchModule
  GrhBridge.Miller"`): exit 1; `FAIL: leanchecker GrhBridge.NoSuchModule`, with
  `leanchecker GrhBridge.Statement rc=0` and `leanchecker GrhBridge.Miller rc=0`.
- Result: `NEGATIVE TESTS PASSED` (`checks/negative-tests.out`, logs `checks/negative-*.log`).
- Not tested by us: the exit after three failed build attempts. One reviewer exercised that
  path with a failing `lake` stand-in and observed three attempts and exit 1.

## 2. Sandbox self-test

`checks/sandbox-selftest.txt`, with the same `bwrap` flags as `scripts/bridge-build.sh`:

```
NET: no network (connect failed)
interfaces: lo 
GrhConsequences/probe: read-only
.lake/packages/mathlib/probe: read-only
.lake/packages/GRH/grh-compact/probe: read-only
.lake/packages/SubexponentialDeterministicFactoring/probe: read-only
bridge/GrhBridge/probe: read-only
.lake/build: writable
bridge/.lake: writable
.lake/packages/GRH/grh-compact/.lake: writable
.lake/packages/SubexponentialDeterministicFactoring/.lake: writable
```

Residual exposure: code that runs while grh-lean or Rudich–Rousseau compile could write into
the core library's build directory `.lake/build`. The core results of 1b and 1c were checked
before any third-party code ran; rebuild the core library from a clean `.lake` to re-check it.

## 3. Third-party proofs: external-kernel records (not re-run here)

These runs were made on the author's machine, by a separate job, on the same commits; they are
not part of `check-all.sh`:

- grh-lean 72fead1, compact edition: build 9,843 jobs; `#print axioms` of the five main
  theorems gives the standard three; `leanchecker` accepts 794 of 794 modules;
  `lake comparator --paranoid`: nanoda, the Lean paranoid kernel, lean4lean (204,580
  declarations), nanoda again, con-leche (204,583), con-ron (204,583) and the Lean default
  kernel accept: "Your solution is okay!" (4 h 27 min wall). The comparator export (5,172,274,528 bytes) is byte-identical to the export reported on
  A. Sutherland's page (math.mit.edu/~drew/shortgrh/).
- Rudich–Rousseau c91cc3f: `lake comparator --paranoid` accepts with six kernels (Lean paranoid
  kernel, lean4lean, nanoda, con-leche, con-ron, Lean default kernel): "Your solution is okay!".
- An independent replay on the author's machine reproduced, for grh-lean 72fead1, the
  byte-identical comparator exports and the kernel verdicts reported on A. Sutherland's page
  (compact export 5,172,274,528 bytes; readable export 4,485,867,644 bytes; same SHA-256).
- No external kernel was run on our core library or bridge modules.

## 4. Development and earlier runs (for the record)

- The full clean replay after the round-1 revisions also passed (`ALL CHECKS PASSED`, 95 min,
  under memory pressure); its transcript is superseded by the replay in §1, which includes the
  round-3 script changes.

- `checks/pre-revision/`: the builds and replays of the package before the round-1 revisions
  (core 9069 jobs; bridge 10003 jobs, first attempt; a second bridge build under the tightened
  sandbox, which needed one retry after three transient Lean crashes, exit code 139, in
  grh-lean modules). The same transient crashes were seen in other builds of grh-lean on this
  host; `scripts/bridge-build.sh` retries `lake build` up to three times, rebuilding only the
  failed modules.
- `checks/aborted/`: a replay of the revised package that was stopped by hand during the
  sequential `leanchecker` step (about five minutes per module on the loaded host); the step
  now runs four modules in parallel.

## 5. Not checked here

- No external kernel (`lake comparator`, nanoda, lean4lean) on the core library or the bridge
  modules; only the Lean kernel, through the build and `leanchecker`.
- The prior-work repositories named in NOVELTY.md are not built or checked by
  `scripts/check-all.sh`. Separate local replays outside this package (27 November 2026) are
  described in README.md, "Separate local checks on 27 November 2026"; they are not
  independently refereed.

## 6. Round 3: bridge exit paths and negative tests (partial re-run, superseded by §1)

After publication review round 2 we changed the bridge scripts (`scripts/bridge-inner.sh`,
`scripts/bridge-build.sh`, the bridge part of `scripts/check-all.sh`) and one bridge docstring.
No core Lean file changed and the numerics did not change, so instead of the full replay we
re-ran what the change touches, from a clean `.lake`, with every Lean run under the host's
no-transparent-huge-pages wrapper:

```
lake exe cache get && LEAN_NUM_THREADS=12 lake build      # checks/round3-partial/r3-core-build.log
scripts/bridge-build.sh fetch                             # checks/round3-partial/r3-bridge-fetch.log
scripts/bridge-build.sh build                             # checks/round3-partial/r3-bridge-build.log
cp bridge/.lake/bridge-axioms.txt checks/bridge-axioms.txt
python3 -I scripts/check_axioms.py bridge/scripts/Axioms.lean checks/bridge-axioms.txt
scripts/bridge-negative-tests.sh                          # checks/round3-partial/negative-*.log
```

Output (`checks/round3-partial/r3-run.out`):

```
== core: cache + build (outside the sandbox, trusted)
Build completed successfully (9070 jobs).
== bridge: fetch
fetch OK: grh-lean 72fead1, Rudich-Rousseau c91cc3f
== bridge: positive run
bridge-build.sh exit 0
Build completed successfully (10003 jobs).
declarations listed: 11; records found: 11; failures: 0
leanchecker GrhBridge.Statement rc=0
leanchecker GrhBridge.PrimRoot rc=0
leanchecker GrhBridge.Miller rc=0
== bridge: negative tests
axioms: bridge-build.sh exit 1 (nonzero, as required)
'GrhBridge.miller_witness_grhLean_smoothed' depends on axioms: [propext, Classical.choice, Quot.sound]
../scripts/negative/AxiomsBroken.lean:19:14: error(lean.unknownIdentifier): Unknown constant `GrhBridge.noSuchDeclaration`
FAIL: axiom command (../scripts/negative/AxiomsBroken.lean)
checker: bridge-build.sh exit 1 (nonzero, as required)
leanchecker GrhBridge.Statement rc=0
FAIL: leanchecker GrhBridge.NoSuchModule
leanchecker GrhBridge.Miller rc=0
declarations listed: 11; records found: 11; failures: 1
  FAIL suspicious line: ../scripts/negative/AxiomsBroken.lean:19:14: error(lean.unknownIdentifier): Unknown constant `GrhBridge.noSuchDeclaratio
check_axioms.py: nonzero exit on broken output (as required)
R3 RUN PASSED
EXIT=0
```

- Positive run: core 9070 jobs; bridge 10003 jobs on the first attempt; the full, unfiltered
  axiom output passes `check_axioms.py` (11 of 11); each of the three `leanchecker` jobs is
  waited for separately and passes.
- Negative test 1 (`BRIDGE_AXIOMS=../scripts/negative/AxiomsBroken.lean`): the axiom script
  prints all eleven valid records and then fails on an unknown constant. `bridge-build.sh`
  exits 1, and `check_axioms.py` also rejects that output (the error line is kept).
- Negative test 2 (`BRIDGE_CHECK_MODULES="GrhBridge.Statement GrhBridge.NoSuchModule
  GrhBridge.Miller"`): the middle `leanchecker` job fails while the other two pass.
  `bridge-build.sh` exits 1.
- Not tested by us: the exit after three failed build attempts (no build failed). One reviewer
  exercised that path with a failing `lake` stand-in and observed three attempts and exit 1.
- After round 3 the negative tests were made stricter (they now require the intended
  diagnostics, and any failed `grep`, `cp` or check fails them) and became part of
  `check-all.sh`; their current output is in §1 and `checks/negative-tests.out`.
