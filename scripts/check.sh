#!/usr/bin/env bash
# Fast local checks. Run verify-comparator.sh separately for proof replay.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake build Challenge Solution
lake env lean --stdin <<'LEAN'
module
import Solution

/-- info: 'BKT.corollary_3_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BKT.corollary_3_18
/-- info: 'BKT.horn_no_sos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BKT.horn_no_sos
LEAN
echo 'Corollary 3.18 and the Horn obstruction checked with exactly propext, Classical.choice and Quot.sound.'
