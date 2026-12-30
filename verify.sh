#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check SHA256SUMS
python3 checks/formal.py
version=$(lean --version)
echo "$version"
[[ $version == "Lean (version 4.34.1,"* ]]
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean ]]; then
    lake exe cache get Mathlib.Tactic Mathlib.Data.Nat.ChineseRemainder \
        Mathlib.NumberTheory.SumPrimeReciprocals Mathlib.NumberTheory.PrimeCounting
fi
lake build Obstruction
lake env leanchecker Obstruction
tmp=$(mktemp -d)
trap 'rm -f "$tmp/scan" "$tmp/axioms"; rmdir "$tmp"' EXIT
lake env lean Audit.lean | tee "$tmp/axioms"
python3 checks/formal.py --audit < "$tmp/axioms"

"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -pedantic checks/scan.cpp -o "$tmp/scan"
"$tmp/scan" | python3 checks/atlas.py
python3 checks/frontier.py
sha256sum --check --quiet SHA256SUMS
echo "Verification passed"
