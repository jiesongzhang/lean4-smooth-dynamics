#!/usr/bin/env bash
# Replay each source module with its imports as the starting environment.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
for file in SmoothDynamics/*.lean; do
    mod=${file%.lean}
    lake env leanchecker -v "${mod//\//.}"
done

# Keep the audit separate from the pre-existing SmoothDynamics checks.
lake env lean -DwarningAsError=true test/BilliardsAudit.lean
# Lean 4.36 checks all the oleans with this prefix. Bound the worker
# pool, then verify that no source was skipped in the replay.
report=$(mktemp)
trap 'rm -f "$report"' EXIT
LEAN_NUM_THREADS=2 lake env leanchecker -v Billiards | tee "$report"
count=0
for file in Billiards/*.lean; do
    mod=${file%.lean}
    if ! grep -Fxq "replaying ${mod//\//.}" "$report"; then
        echo "Missing kernel replay for $file" >&2
        exit 1
    fi
    count=$((count + 1))
done
echo "Billiards kernel replay completed for $count source modules."
