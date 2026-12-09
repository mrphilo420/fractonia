#!/bin/bash
# Reproduce the M2+M4 collision certificate at c_M.
# Run from this directory.  Total wall time ~2-3 minutes.
set -e
echo "== structural constants and series =="
python3 series.py
python3 structure.py
echo "== M2 certificate (local fundamental annulus) =="
python3 m2_certify.py
echo "== M4 certificate (lens minus disk) =="
python3 m4_certify.py
echo "== independent tree checks =="
python3 verify.py
python3 audit.py
python3 audit_margins.py
python3 recheck_mp.py
echo "== final coverage and constants =="
python3 verify_final.py
echo "ALL DONE"
