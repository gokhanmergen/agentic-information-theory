"""Solve the restricted symmetrized Shannon LP produced by n56/build_hybrid.cpp at (8,5,7)
for the Cascade facets.  Floating-point (HiGHS IPM); a screen, not a certificate.

Usage: PYTHONPATH=../n56 python3 solve57.py <prefix> [which]
which: comma list from {mbr,mid23,mid34}; default all.
"""
import sys
from solve_te import solve_facets

F = {
    "mbr": ("mbr", 20, 85, 9),
    "mid23": ("mid23", 135, 230, 42),
    "mid34": ("mid34", 528, 547, 142),
}
if __name__ == "__main__":
    which = sys.argv[2].split(",") if len(sys.argv) > 2 else list(F)
    solve_facets(sys.argv[1], [F[w] for w in which])
