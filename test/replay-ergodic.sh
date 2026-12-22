#!/usr/bin/env bash
# Avoid prefix-wide parallel replay. The top-level module only re-exports these files.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
for file in ../SmoothDynamicsErgodic/*.lean; do
    mod=$(basename "$file" .lean)
    lake env leanchecker -v "SmoothDynamicsErgodic.$mod"
done
