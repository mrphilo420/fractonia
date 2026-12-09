#!/usr/bin/env python3
"""Launch the eight (3,2) 1.117 annulus rings in parallel.

Each ring is a separate detached process with its own log.  The driver
waits for all eight and prints a summary.
"""
from __future__ import annotations

import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = f"{HERE}/verify_32_cfamily_annulus_1117.py"
STEP = 0.000625


def main() -> None:
    procs = []
    for i in range(8):
        r0 = i * STEP
        r1 = (i + 1) * STEP
        log_path = f"{HERE}/ann_1117_r{i}.out"
        log = open(log_path, "w", encoding="utf-8")
        p = subprocess.Popen(
            [sys.executable, SCRIPT, "128", "16000", "0.0008", f"{r0:.7f}", f"{r1:.7f}"],
            stdout=log, stderr=subprocess.STDOUT, start_new_session=True,
        )
        procs.append((i, p, log))
        print(f"ring {i}: [{r0:.7f},{r1:.7f}] pid {p.pid} log {log_path}", flush=True)

    for i, p, log in procs:
        rc = p.wait()
        log.close()
        print(f"ring {i}: rc={rc}", flush=True)
    print("all rings finished")


if __name__ == "__main__":
    main()
