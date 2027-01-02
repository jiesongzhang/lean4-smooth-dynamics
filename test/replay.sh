#!/usr/bin/env bash
# Replay each source module with its imports as the starting environment.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1

lake env lean -DwarningAsError=true test/BilliardsAudit.lean

# Isolate each kernel run. In particular no two tasks concurrently
# release overlapping memory-mapped imports within a single process.
# xargs propagates any worker failure to this script.
modules=()
for file in SmoothDynamics/*.lean Billiards/*.lean; do
    mod=${file%.lean}
    modules+=("${mod//\//.}")
done
printf '%s\n' "${modules[@]}" | lake env xargs -n 1 -P 3 leanchecker -v
echo "Kernel replay completed for ${#modules[@]} source modules in both libraries."
