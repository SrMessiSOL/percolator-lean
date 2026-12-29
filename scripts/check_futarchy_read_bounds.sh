#!/usr/bin/env bash
# Recompile and check both proposed artifacts. Never install or replace them.
# Run from the repository root after the strict build documented in docs/futarchy-integration.md.
set -euo pipefail

dir="${1:-build}"
if (( $# > 1 )); then
  echo "Usage: bash scripts/check_futarchy_read_bounds.sh [build-directory]" >&2
  exit 1
fi
for file in futarchy_genesis.so reward_module.so; do
  if [[ ! -s "$dir/$file" ]]; then
    echo "Missing input ELF $dir/$file" >&2
    exit 1
  fi
done

python3 -B scripts/check_certified_artifacts.py --no-build-dir
lake build --wfail futarchy-read-bounds Percolator.RewardModule Percolator.FutarchyGenesisModule
gate=.lake/build/bin/futarchy-read-bounds
result=0
for target in reward genesis; do
  case "$target" in
    reward)  file=reward_module.so ;;
    genesis) file=futarchy_genesis.so ;;
  esac
  rc=0
  lake env "$gate" "$target" "$dir/$file" || rc=$?
  case "$rc" in
    0) ;;
    2) if (( result == 0 )); then result=2; fi ;;
    *) result=1 ;;
  esac
done
exit "$result"
