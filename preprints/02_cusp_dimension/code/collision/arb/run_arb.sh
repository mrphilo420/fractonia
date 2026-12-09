#!/bin/bash
# Reproduce the Arb verification of every escape decision in the M2 + M4
# collision certificate at c_M.  Run from this directory.
set -e
cd "$(dirname "$0")"
echo "== python / flint =="
python3 -c "import sys, flint; print(sys.version.split()[0], 'flint', flint.__version__)"
echo "== M2: cover, delta, eta, r0 =="
time python3 arb_m2.py
echo "== M4: lens cover, delta_sigma =="
time python3 arb_m4.py
echo "== two-stage refinement (subdivision of the coarse kept cells) =="
time python3 refine.py
echo "== constants on the refined covers =="
time python3 recompute_refined.py
echo "== legacy-set cross-check (Arb distances on the double kept sets) =="
time python3 legacy_sets.py
time python3 recompute_refined.py m2_kept_ij_legacy.npy arb_m2_legacy_set.json m4_kept_ij_legacy.npy arb_m4_legacy_set.json
echo "== independent verification =="
time python3 verify_arb.py
echo "== legacy cball-inconclusive sample and subdivision =="
time python3 resolve_inconclusive.py
echo "ALL DONE"
