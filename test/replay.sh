#!/usr/bin/env bash
# Each process replays one source module, with its imports as the starting environment.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
for file in SmoothDynamics/*.lean; do
    mod=${file%.lean}
    lake env leanchecker -v "${mod//\//.}"
done

# Keep the audit separate from the pre-existing SmoothDynamics checks.
lake env lean -DwarningAsError=true test/BilliardsAudit.lean
# Set up the search path only once. Each process exits before the next
# file is replayed, so the memory bound is independent of the file count.
lake env bash -euo pipefail -c '
  for file in Billiards/*.lean; do
    mod=${file%.lean}
    leanchecker -v "${mod//\//.}"
  done
  echo "Billiards kernel replay completed."
'
