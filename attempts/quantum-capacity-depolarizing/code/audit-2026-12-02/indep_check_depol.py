#!/usr/bin/env python3
"""Auditor's independent checker for depolarizing bosonic-limit certificates.

Thin wrapper around the auditor's own checker
attempts/quantum-capacity-two-pauli/code/audit-2026-12-02/indep_check.py
(no gemini-4-neon code is imported).  Usage:

  PYTHONPATH=<dir with python-flint 0.9.0> .venv/bin/python \
    attempts/quantum-capacity-depolarizing/code/audit-2026-12-02/indep_check_depol.py \
    attempts/quantum-capacity-depolarizing/code/gemini-oscillator/cert_depol_p2031_10000.json
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "attempts/quantum-capacity-two-pauli/code/audit-2026-12-02"))
import indep_check  # noqa: E402

if __name__ == "__main__":
    if "--channel" not in sys.argv:
        sys.argv += ["--channel", "depol"]
    indep_check.main()
