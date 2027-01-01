#!/usr/bin/env bash
# Use a fresh kernel process for each module, including the import-only roots.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
lake env bash -euo pipefail <<'REPLAY'
count=0
for file in SmoothDynamics/*.lean SmoothDynamics/RankOne/*.lean SmoothDynamics.lean; do
    mod=${file%.lean}
    mod=${mod//\//.}
    case "$mod" in
        SmoothDynamics|SmoothDynamics.RankOne)
            # leanchecker interprets its arguments as prefixes. Call its
            # exact-module routine to avoid loading all children together.
            echo "replaying $mod"
            printf 'import LeanChecker\n#eval replayFromImports `%s\n' "$mod" |
                lean -s 65536 -DwarningAsError=true --stdin
            ;;
        *) leanchecker -v "$mod" ;;
    esac
    count=$((count + 1))
done
echo "Replayed $count modules."
REPLAY
