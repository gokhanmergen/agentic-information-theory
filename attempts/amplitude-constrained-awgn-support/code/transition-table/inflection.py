"""For every birth (even K -> K+1) in hp_transitions.json, locate on the even-K branch the
amplitude A_infl < A_birth at which the origin turns from a local minimum of the KKT function
(i''(0) > 0, just after the preceding split) into a local maximum (i''(0) < 0), i.e. solve
KKT + i''(0) = 0 with A free, starting from the birth state.  Reports A_birth - A_infl.

By Barletta-Dytso's local theorem (the origin is the only possible inactive contact point), a
birth with i''(0) > 0 is impossible, so A_infl < A_birth must hold; the margin measures how
close the strong-conjecture mechanism comes to degenerating.

Usage:  python inflection.py data/hp_transitions.json [--prec 192]
"""
import argparse
import json

from flint import arb

import hp_solver
from hp_solver import HP, HState


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("json")
    ap.add_argument("--prec", type=int, default=192)
    a = ap.parse_args()
    hp_solver.set_prec(a.prec)
    hp = HP()
    print("K_even  A_birth                      A_infl                       A_birth-A_infl  i2(0)@birth")
    for t in json.load(open(a.json)):
        if t["type"] != "birth" or t["K_from"] < 4:
            continue
        s = t["state_at_transition"]
        st = HState(s["K"], arb(s["A"]), [arb(v) for v in s["pos_atoms"][:-1]],
                    [arb(v) for v in s["pos_masses"][:-1]], 0, arb(s["C_nats"]))
        sol = hp.solve(st, mode="split", jac="arb")     # even K, extra equation i''(0) = 0
        Ab = arb(t["A_star"])
        print(f"{t['K_from']:4d}   {Ab.str(25, radius=False):28s} {sol.A.str(25, radius=False):28s} "
              f"{float((Ab - sol.A).mid()):.6e}   {t['i2_at_0']:.3e}", flush=True)


if __name__ == "__main__":
    main()
