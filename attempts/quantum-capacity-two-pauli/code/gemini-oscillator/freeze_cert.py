#!/usr/bin/env python3
"""Freeze a saved .npy bosonic state into a compact exact-integer JSON certificate
preserving exact real & mod-m zero entries, trimming negligible high-Fock tails."""

import argparse
import json
from fractions import Fraction
from pathlib import Path
import numpy as np


def freeze(npy_path: Path, out_json: Path, p_str: str, output_levels: int,
           max_input_level: int = None, scale_bits: int = 52, mod_m: int = 3, residues=(0, 1)):
    frac = Fraction(p_str)
    A = np.load(npy_path)
    R = A.shape[0]
    M_full = A.shape[1] - 1
    if max_input_level is None:
        # Trim trailing levels where max amplitude < 1e-13
        nz = np.where(np.max(np.abs(A), axis=0) > 1e-13)[0]
        max_input_level = int(nz[-1]) if len(nz) > 0 else M_full
    M = min(max_input_level, M_full)
    A_sub = A[:, :M + 1].real.copy()
    # Normalize
    A_sub /= np.linalg.norm(A_sub)
    # Enforce exact mod-m zeros
    if mod_m > 1:
        for i in range(R):
            for s in range(M + 1):
                if s % mod_m != residues[i] % mod_m:
                    A_sub[i, s] = 0.0

    scale = 1 << scale_bits
    amps = []
    for i in range(R):
        row = []
        for s in range(M + 1):
            re_int = int(round(float(A_sub[i, s]) * scale))
            row.append([re_int, 0])
        amps.append(row)

    cert = {
        "p": [frac.numerator, frac.denominator],
        "output_levels": int(output_levels),
        "source": npy_path.name,
        "scale_bits": int(scale_bits),
        "amplitudes": amps,
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(cert, indent=2))
    print(f"Wrote {out_json}: p={frac.numerator}/{frac.denominator}, R={R}, input_levels={M+1}, output_levels={output_levels}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("npy", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--p", required=True, help="Exact rational, e.g. 13/50 or 2615/10000")
    ap.add_argument("--output-levels", type=int, required=True)
    ap.add_argument("--max-input-level", type=int, default=None)
    ap.add_argument("--scale-bits", type=int, default=52)
    ap.add_argument("--mod", type=int, default=3)
    ap.add_argument("--res", type=int, nargs="+", default=[0, 1])
    args = ap.parse_args()
    freeze(args.npy, args.out, args.p, args.output_levels,
           max_input_level=args.max_input_level, scale_bits=args.scale_bits,
           mod_m=args.mod, residues=args.res)
