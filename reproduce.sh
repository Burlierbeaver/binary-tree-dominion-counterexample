#!/usr/bin/env bash
# Re-run both verification scripts and compare their output with the archived logs.
# Usage: ./reproduce.sh        (requires Python 3.8+, standard library only)
set -euo pipefail
cd "$(dirname "$0")/code"
tmp="$(mktemp -d)"
echo "Running verify_theorem11.py (about 10 s) ..."
python3 verify_theorem11.py > "$tmp/verify_theorem11.txt"
echo "Running independent_check.py (about 1-2 min) ..."
python3 independent_check.py > "$tmp/independent_check.txt"
status=0
for f in verify_theorem11.txt independent_check.txt; do
  if diff -q "$tmp/$f" "../results/$f" > /dev/null; then
    echo "OK        results/$f reproduced exactly"
  else
    echo "MISMATCH  results/$f differs from the archived log"; status=1
  fi
done
rm -rf "$tmp"
exit $status
