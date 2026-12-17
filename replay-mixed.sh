#!/usr/bin/env bash
# Run from repository root. Pass the directory of an existing pinned Lake project.
set -eu
root=$(pwd)
proj=${1:-$root}
proj=$(cd "$proj" && pwd)
rev=$(git -C "$proj/.lake/packages/mathlib" rev-parse HEAD)
test "$rev" = 56a005855ea17e0b0958f73ec801ae140b0a1679
echo "Mathlib $rev"
dest=$(mktemp -d)
mods="Mask Spectrum EvenGrid SectorLimit Critical Capacity MixedLimit FourierRank SectorBudget MixedCapacity QuarterRank Sharp"
for m in $mods; do cp "$m.lean" "$dest/"; done
cp lean-toolchain "$dest/"
export LEAN_PATH="$dest:$(cd "$proj" && lake env printenv LEAN_PATH)"
cd "$dest"
lean --version
for m in $mods; do
  sha256sum "$m.lean"
  lean -o "$m.olean" "$m.lean" > "$m.log" || { cat "$m.log"; exit 1; }
  cat "$m.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$m.log"; then exit 1; fi
  leanchecker "$m"
  echo "PASS $m"
done
