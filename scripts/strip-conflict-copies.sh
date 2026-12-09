#!/usr/bin/env bash
# Remove macOS Finder / iCloud Drive conflict copies.
#
# iCloud Drive (and Finder) sometimes materialises a second copy of a file as
# "name 2.ext", "name 3.ext", ... while syncing.  These are never part of the
# publication and must not reach git or the deployed site.  The public trees
# are stripped by sync-public.sh and stage-netlify.sh; this script is the
# standalone entry point for a manual cleanup.
#
# Usage:
#   bash scripts/strip-conflict-copies.sh            # lean, preprints, dist
#   bash scripts/strip-conflict-copies.sh lean       # only the named roots
set -euo pipefail
cd "$(dirname "$0")/.."

roots=("$@")
if [ ${#roots[@]} -eq 0 ]; then
  roots=(lean preprints dist)
fi

for root in "${roots[@]}"; do
  [ -d "$root" ] || continue
  # Basic regular expression: portable to BSD find (macOS) and GNU find.
  find "$root" -type f -regex '.* [0-9][0-9]*\.[A-Za-z0-9]*$' -delete 2>/dev/null || true
done

echo "Removed Finder/iCloud conflict copies from: ${roots[*]}"
