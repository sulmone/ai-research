#!/usr/bin/env bash
# Start an independent, clean run under this job folder. Existing receipts are preserved.
set -euo pipefail
job=$(cd "$(dirname "$0")" && pwd -P)
export SOURCE_ROOT
SOURCE_ROOT=$(realpath "$job/../../ext-replay/dzzf")
export TOOLCHAIN=<lean-4.36.0-toolchain>
export CAP
CAP=$(realpath "$job/../../swarm/capped.sh")
export PYTHONDONTWRITEBYTECODE=1

mkdir -p "$job/runs"
run=$(mktemp -d "$job/runs/replay.XXXXXXXX")
echo "Replay receipts: $run"
cd "$run"
mkdir -p work/{src/dep,out,logs}
"$CAP" 24G dzzf-network "$job/netcheck.sh" >work/network.txt
tau_root="$SOURCE_ROOT/.lake/packages/TauCeti"
[[ $(git -C "$SOURCE_ROOT" rev-parse HEAD) == 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4 ]]
[[ $(git -C "$tau_root" rev-parse HEAD) == d91980bdc255e6e50506be147ad9bcb88eb9fcc0 ]]
[[ $(git -C "$SOURCE_ROOT/.lake/packages/mathlib" rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
git -C "$SOURCE_ROOT" archive HEAD -- DedekindZetaZeroFree DedekindZetaZeroFree.lean Solution Challenge vendor comparator.json lakefile.toml lake-manifest.json lean-toolchain LICENSE | tar -xf - -C work/src
git -C "$tau_root" archive HEAD -- TauCeti TauCeti.lean LICENSE | tar -xf - -C work/src/dep
"$CAP" 24G dzzf-closure python3 -I "$job/closure.py"
python3 -I "$job/provenance.py" >work/provenance.txt
python3 -I "$job/signature_source.py" >work/source-matches.txt
"$CAP" 24G dzzf-source-scan python3 -I "$job/audit_sources.py" >work/scan-counts.txt
"$CAP" 24G dzzf-build python3 -I "$job/replay.py"
"$CAP" 24G dzzf-inspect python3 -I "$job/verify.py" inspect
"$CAP" 24G dzzf-cache-scan python3 -I "$job/cached_scan.py" >work/cached-scan-counts.txt
"$CAP" 24G dzzf-check python3 -I "$job/verify.py" check
"$CAP" 24G dzzf-receipts python3 -I "$job/receipts.py"
