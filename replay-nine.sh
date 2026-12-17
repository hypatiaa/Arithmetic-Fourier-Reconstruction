#!/usr/bin/env bash
# Run from the repository root. Optional argument is a pinned Lake project.
set -euo pipefail
ulimit -c 0
proj=$(cd "${1:-.}" && pwd)
rev=$(git -C "$proj/.lake/packages/mathlib" rev-parse HEAD)
test "$rev" = 56a005855ea17e0b0958f73ec801ae140b0a1679
echo "Mathlib $rev"
dest=$(mktemp -d)
mods="Sixth SixthFourier FoldReview Sweep Enclosure Nine Instance Universal"
for m in $mods; do cp "$m.lean" "$dest/"; done
cp lean-toolchain reference.txt refined6.txt fresh6.txt "$dest/"
export LEAN_PATH="$dest:$(cd "$proj" && lake env printenv LEAN_PATH)"
cd "$dest"
lean --version
sha256sum *.txt
echo "Fresh build and leanchecker. Native decisions in Nine and Instance trust compiled evaluation."
for m in $mods; do
  sha256sum "$m.lean"
  lean -j1 -o "$m.olean" "./$m.lean" | tee "$m.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$m.log"; then exit 1; fi
  leanchecker "$m"
  echo "PASS $m"
done
