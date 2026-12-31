#!/usr/bin/env bash
# Each process replays one source module, with its imports as the starting environment.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
for file in SmoothDynamics/*.lean SmoothDynamics/RankOne/*.lean; do
    mod=${file%.lean}
    lake env leanchecker -v "${mod//\//.}"
done
