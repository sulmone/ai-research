#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Cold clean-room verifier for the 96-module (+ DLP/FullPathB.lean capstone)
# Path B Lean 4.33.1 proof of DLP.unconditional_theorem_1_1_time_space.
#
# Builds all 97 Path B .lean modules from scratch into an isolated build
# directory against prebuilt read-only Mathlib4 (0df444a3) and eth (6bb031d7)
# .olean trees, then compiles Check.lean and asserts the exact standard axioms.

set -euo pipefail

PKG_ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"

LEAN="${LEAN:-lean}"
ETH_BUILD="${ETH_BUILD:-}"
MATHLIB_STORE="${MATHLIB_STORE:-}"
MATHLIB_LEAN_PATH="${MATHLIB_LEAN_PATH:-}"
JOBS="${JOBS:-4}"
AXIOMS_OUT="${AXIOMS_OUT:-}"
KEEP_BUILD="${KEEP_BUILD:-}"

usage() {
  cat <<'EOF'
Usage: ./verify.sh --eth-build <DIR> (--mathlib-store <DIR> | --mathlib-lean-path <PATH>) [options]

Required (via flags or environment variables):
  --eth-build DIR          Prebuilt eth olean directory (either eth/.lake/build/lib/lean
                           or a flat eth/proof directory with statements/, machines/, ...).
                           Env: ETH_BUILD
  --mathlib-store DIR      Directory containing prebuilt Mathlib4 packages
                           (mathlib, batteries, aesop, Qq, importGraph, proofwidgets,
                           LeanSearchClient, plausible) each with .lake/build/lib/lean.
                           Env: MATHLIB_STORE
  --mathlib-lean-path PATH Colon-separated LEAN_PATH entries for Mathlib4 and its packages
                           (alternative to --mathlib-store).
                           Env: MATHLIB_LEAN_PATH

Optional:
  --lean BIN               Path to Lean 4.33.1 binary (default: lean on PATH). Env: LEAN
  --jobs N                 Parallel module build workers (default: 4). Env: JOBS
  --axioms-out FILE        Write Check.lean axiom output to FILE. Env: AXIOMS_OUT
  --keep-build DIR         Build into DIR and keep compiled .olean artifacts (default: temp dir, removed on exit).
  -h, --help               Show this help.
EOF
}

while (($# > 0)); do
  case "$1" in
    --eth-build) ETH_BUILD="${2:?missing value for --eth-build}"; shift 2 ;;
    --mathlib-store) MATHLIB_STORE="${2:?missing value for --mathlib-store}"; shift 2 ;;
    --mathlib-lean-path) MATHLIB_LEAN_PATH="${2:?missing value for --mathlib-lean-path}"; shift 2 ;;
    --lean) LEAN="${2:?missing value for --lean}"; shift 2 ;;
    --jobs) JOBS="${2:?missing value for --jobs}"; shift 2 ;;
    --axioms-out) AXIOMS_OUT="${2:?missing value for --axioms-out}"; shift 2 ;;
    --keep-build) KEEP_BUILD="${2:?missing value for --keep-build}"; shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) printf 'Unknown argument: %s\n' "$1" >&2; usage >&2; exit 2 ;;
  esac
done

if [[ -z "$ETH_BUILD" ]]; then
  printf 'Error: --eth-build (or ETH_BUILD) is required.\n' >&2
  exit 2
fi
if [[ -z "$MATHLIB_STORE" && -z "$MATHLIB_LEAN_PATH" ]]; then
  printf 'Error: --mathlib-store (or MATHLIB_STORE / MATHLIB_LEAN_PATH) is required.\n' >&2
  exit 2
fi
if ! [[ "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  printf 'Error: --jobs must be a positive integer, got: %s\n' "$JOBS" >&2
  exit 2
fi

LEAN_BIN="$(command -v "$LEAN" || true)"
if [[ -z "$LEAN_BIN" || ! -x "$LEAN_BIN" ]]; then
  printf 'Error: Lean binary not executable: %s\n' "$LEAN" >&2
  exit 1
fi

LEAN_VER="$("$LEAN_BIN" --version)"
printf 'Lean: %s\n' "$LEAN_VER"
if [[ "$LEAN_VER" != *"4.33.1"* ]]; then
  printf 'Error: expected Lean 4.33.1, got: %s\n' "$LEAN_VER" >&2
  exit 1
fi

# Resolve ETH search paths (supports Lake build tree or flat proof/ subdir layout).
ETH_PATHS=()
GIVEN_STMT_SRC=""
if [[ -d "$ETH_BUILD/statements" && -d "$ETH_BUILD/machines" ]]; then
  for sub in proof statements machines networks threesat consequences sparsification rates variables maintheorem; do
    [[ -d "$ETH_BUILD/$sub" ]] && ETH_PATHS+=("$ETH_BUILD/$sub")
  done
  if [[ -f "$ETH_BUILD/statements/GivenStatement.lean" ]]; then
    GIVEN_STMT_SRC="$ETH_BUILD/statements/GivenStatement.lean"
  fi
elif [[ -d "$ETH_BUILD/.lake/build/lib/lean" ]]; then
  ETH_PATHS+=("$ETH_BUILD/.lake/build/lib/lean")
  if [[ -f "$ETH_BUILD/proof/statements/GivenStatement.lean" ]]; then
    GIVEN_STMT_SRC="$ETH_BUILD/proof/statements/GivenStatement.lean"
  fi
elif [[ -d "$ETH_BUILD" ]]; then
  ETH_PATHS+=("$ETH_BUILD")
else
  printf 'Error: ETH_BUILD directory not found: %s\n' "$ETH_BUILD" >&2
  exit 1
fi

if ((${#ETH_PATHS[@]} == 0)); then
  printf 'Error: no eth search directories resolved from: %s\n' "$ETH_BUILD" >&2
  exit 1
fi

# Resolve Mathlib search paths.
MATHLIB_PATHS=()
if [[ -n "$MATHLIB_LEAN_PATH" ]]; then
  IFS=: read -r -a MATHLIB_PATHS <<< "$MATHLIB_LEAN_PATH"
else
  for pkg in LeanSearchClient Qq aesop batteries importGraph mathlib plausible proofwidgets; do
    cand="$MATHLIB_STORE/$pkg/.lake/build/lib/lean"
    if [[ -d "$cand" ]]; then
      MATHLIB_PATHS+=("$cand")
    fi
  done
  if ((${#MATHLIB_PATHS[@]} == 0)) && [[ -d "$MATHLIB_STORE/.lake/build/lib/lean" ]]; then
    MATHLIB_PATHS+=("$MATHLIB_STORE/.lake/build/lib/lean")
  fi
fi

if ((${#MATHLIB_PATHS[@]} == 0)); then
  printf 'Error: no Mathlib4 .olean directories found.\n' >&2
  exit 1
fi

EXT_PATHS=("${ETH_PATHS[@]}" "${MATHLIB_PATHS[@]}")

# Fail closed if any prebuilt Path B .olean exists on external LEAN_PATH.
for d in "${EXT_PATHS[@]}"; do
  for probe in DLP/FullPathB.olean DLP/UnconditionalMain.olean DLP/Field.olean ParsimoniousMultiplier.olean; do
    if [[ -e "$d/$probe" ]]; then
      printf 'Error: prebuilt Path B artifact found in external LEAN_PATH: %s/%s\n' "$d" "$probe" >&2
      exit 1
    fi
  done
done

# Prepare isolated build directory.
TEMP_BUILD=0
if [[ -n "$KEEP_BUILD" ]]; then
  BUILD_DIR="$KEEP_BUILD"
  mkdir -p "$BUILD_DIR"
else
  BUILD_DIR="$(mktemp -d "${TMPDIR:-/tmp}/dlp-pathb-verify.XXXXXXXX")"
  TEMP_BUILD=1
fi

cleanup() {
  if [[ "$TEMP_BUILD" -eq 1 && -d "$BUILD_DIR" ]]; then
    rm -rf -- "$BUILD_DIR"
  fi
}
trap cleanup EXIT

export LEAN_PATH
LEAN_PATH="$BUILD_DIR:$(IFS=:; printf '%s' "${EXT_PATHS[*]}")"
export LEAN_NUM_THREADS=1
export OMP_NUM_THREADS=1
unset LEAN_SRC_PATH

FLAGS=(-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true -Dexponentiation.threshold=2048 -DmaxHeartbeats=2000000)

# Compile eth's GivenStatement.lean into BUILD_DIR if missing from ETH_BUILD.
have_given=0
for d in "${ETH_PATHS[@]}"; do
  if [[ -f "$d/GivenStatement.olean" ]]; then
    have_given=1
    break
  fi
done
if [[ "$have_given" -eq 0 ]]; then
  if [[ -z "$GIVEN_STMT_SRC" || ! -f "$GIVEN_STMT_SRC" ]]; then
    printf 'Error: GivenStatement.olean not found in ETH_BUILD and GivenStatement.lean source unavailable.\n' >&2
    exit 1
  fi
  printf 'Compiling missing eth statement module: GivenStatement\n'
  "$LEAN_BIN" "${FLAGS[@]}" -DwarningAsError=false -R "$(dirname -- "$GIVEN_STMT_SRC")" \
    -o "$BUILD_DIR/GivenStatement.olean" "$GIVEN_STMT_SRC"
fi

# Build all 97 Path B modules from scratch in topological DAG order.
START_NS="$(date +%s%N)"
python3 -I - "$PKG_ROOT" "$BUILD_DIR" "$LEAN_BIN" "$JOBS" <<'PY'
import concurrent.futures
import pathlib
import re
import subprocess
import sys
import time
from collections import defaultdict

pkg_root = pathlib.Path(sys.argv[1])
build_dir = pathlib.Path(sys.argv[2])
lean_bin = sys.argv[3]
jobs = int(sys.argv[4])

sources = []
pm = pkg_root / "ParsimoniousMultiplier.lean"
if pm.is_file():
    sources.append(pm)
sources.extend(sorted((pkg_root / "DLP").rglob("*.lean")))

mod_to_rel: dict[str, pathlib.Path] = {}
for src in sources:
    rel = src.relative_to(pkg_root)
    mod = ".".join(rel.with_suffix("").parts)
    mod_to_rel[mod] = rel

if len(mod_to_rel) != 97:
    raise SystemExit(f"Expected 97 Path B modules (96 closure + DLP.FullPathB), found {len(mod_to_rel)}")

def strip_block_comments(text: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif text[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

imp_re = re.compile(r"^\s*(?:(?:public|private|meta)\s+)?import(?:\s+all)?\s+([A-Za-z0-9_.'«»]+)")
deps: dict[str, set[str]] = {m: set() for m in mod_to_rel}
rdeps: dict[str, set[str]] = defaultdict(set)

for mod, rel in mod_to_rel.items():
    text = strip_block_comments((pkg_root / rel).read_text(encoding="utf-8"))
    for line in text.splitlines():
        s = line.split("--", 1)[0].strip()
        m = imp_re.match(s)
        if m and m.group(1) in mod_to_rel:
            dep = m.group(1)
            deps[mod].add(dep)
            rdeps[dep].add(mod)

indeg = {m: len(ds) for m, ds in deps.items()}
ready = sorted(m for m, deg in indeg.items() if deg == 0)

flags = [
    "-j1",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dpp.unicode.fun=true",
    "-Dexponentiation.threshold=2048",
    "-DmaxHeartbeats=2000000",
    "-DwarningAsError=false",
    "-R",
    str(pkg_root),
]

def compile_mod(mod: str) -> tuple[str, float]:
    rel = mod_to_rel[mod]
    src = pkg_root / rel
    out_olean = build_dir / rel.with_suffix(".olean")
    out_olean.parent.mkdir(parents=True, exist_ok=True)
    t0 = time.monotonic()
    res = subprocess.run(
        [lean_bin, *flags, "-o", str(out_olean), str(src)],
        capture_output=True,
        text=True,
    )
    dt = time.monotonic() - t0
    if res.returncode != 0:
        msg = f"FAILED {mod} ({rel}) rc={res.returncode}:\n{res.stdout}\n{res.stderr}"
        raise RuntimeError(msg)
    return mod, dt

done = 0
total = len(mod_to_rel)
t_start = time.monotonic()
in_flight: dict[concurrent.futures.Future[tuple[str, float]], str] = {}

with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    while ready or in_flight:
        while ready and len(in_flight) < jobs:
            mod = ready.pop(0)
            fut = ex.submit(compile_mod, mod)
            in_flight[fut] = mod
        completed, _ = concurrent.futures.wait(
            in_flight.keys(), return_when=concurrent.futures.FIRST_COMPLETED
        )
        for fut in completed:
            mod = in_flight.pop(fut)
            mod_name, dt = fut.result()
            done += 1
            print(f"[{done:2d}/{total}] {mod_name} ({dt:.2f}s)", flush=True)
            for nxt in sorted(rdeps[mod_name]):
                indeg[nxt] -= 1
                if indeg[nxt] == 0:
                    ready.append(nxt)
            ready.sort()

if done != total:
    raise SystemExit(f"Build incomplete ({done}/{total}); cycle in import graph?")

print(f"Built {done}/{total} Path B modules from scratch in {time.monotonic() - t_start:.2f}s", flush=True)
PY

# Compile Check.lean with warnings as errors and verify axioms fail-closed.
printf 'Checking Check.lean...\n'
CHECK_OUT="$("$LEAN_BIN" "${FLAGS[@]}" -DwarningAsError=true -R "$PKG_ROOT" "$PKG_ROOT/Check.lean" 2>&1)"
printf '%s\n' "$CHECK_OUT"

EXPECTED="'DLP.unconditional_theorem_1_1_time_space' depends on axioms: [propext, Classical.choice, Quot.sound]"
if [[ "$CHECK_OUT" != "$EXPECTED" ]]; then
  printf 'Error: unexpected Check.lean output!\nExpected: %s\nGot:      %s\n' "$EXPECTED" "$CHECK_OUT" >&2
  exit 1
fi

if [[ -n "$AXIOMS_OUT" ]]; then
  printf '%s\n' "$CHECK_OUT" > "$AXIOMS_OUT"
fi

END_NS="$(date +%s%N)"
ELAPSED_MS=$(( (END_NS - START_NS) / 1000000 ))
printf 'PASS: all 97 Path B modules + Check.lean verified cleanly in %d.%03ds.\n' \
  "$((ELAPSED_MS / 1000))" "$((ELAPSED_MS % 1000))"
