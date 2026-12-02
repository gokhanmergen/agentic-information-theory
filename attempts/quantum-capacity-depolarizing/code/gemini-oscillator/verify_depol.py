#!/usr/bin/env python3
"""Independent mpmath.iv + exact multi-limb integer Weyl-residual verifier for
depolarizing bosonic-limit certificates (Psi_p = Amp_{(1+eta)/(2eta)} o Loss_{2eta^2/(1+eta)})."""

import argparse
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT / "attempts/quantum-capacity-two-pauli/code/gemini-oscillator"))
import verify_iv


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--dps", type=int, default=45)
    parser.add_argument("--polish-dps", type=int, default=0)
    parser.add_argument("--polish-dd", action="store_true")
    args = parser.parse_args()
    verify_iv.verify_certificate(args.certificate, "depol", args.dps, args.polish_dps, polish_dd=args.polish_dd)
