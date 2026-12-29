#!/usr/bin/env bash
# Run against the exact strict-built program. A missing certificate is exit 2.
set -euo pipefail
if (( $# > 1 )); then
  echo "Usage: bash scripts/check_futarchy_read_bounds.sh [build-directory]" >&2
  exit 1
fi
elf="${1:-build}/futarchy.so"
if [[ ! -s "$elf" ]]; then
  echo "Missing input ELF $elf" >&2
  exit 1
fi
python3 -B scripts/check_certified_artifacts.py --no-build-dir
lake build --wfail futarchy-read-bounds Percolator.FutarchyModule
lake env .lake/build/bin/futarchy-read-bounds futarchy "$elf"
