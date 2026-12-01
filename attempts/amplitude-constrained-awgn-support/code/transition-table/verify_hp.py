"""Re-solve every transition of hp_transitions.json with different working precision and
quadrature step (default: 320 bits, h = 2^-6, truncation L = 18) and report the change in A*.

Usage:  python verify_hp.py data/hp_transitions.json [--prec 320 --hlog2 -6 --L 18]
"""
import argparse
import json

from flint import arb

import hp_solver
from hp_solver import HP, HState


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("json")
    ap.add_argument("--prec", type=int, default=320)
    ap.add_argument("--hlog2", type=int, default=-6)
    ap.add_argument("--L", type=float, default=18)
    a = ap.parse_args()
    hp_solver.set_prec(a.prec)
    hp = HP(h_log2=a.hlog2, L=a.L)
    for t in json.load(open(a.json)):
        if t["type"] not in ("birth", "split"):
            continue
        s = t["state_at_transition"]
        st = HState(s["K"], arb(s["A"]), [arb(v) for v in s["pos_atoms"][:-1]],
                    [arb(v) for v in s["pos_masses"][:-1]], arb(s["w0"]) if s["w0"] else 0, arb(s["C_nats"]))
        sol = hp.solve(st, mode=t["type"], jac="arb")
        A0 = arb(t["A_star"])
        print(f"{t['type']:5s} K {t['K_from']:2d}->{t['K_to']:2d}  A*({a.prec} bits, h=2^{a.hlog2}, L={a.L}) = "
              f"{sol.A.str(40, radius=False)}  |diff vs sweep| = {float(abs(sol.A - A0).mid()):.1e}  "
              f"newton |r|: {[f'{v:.0e}' for v in sol.hist]}", flush=True)


if __name__ == "__main__":
    main()
