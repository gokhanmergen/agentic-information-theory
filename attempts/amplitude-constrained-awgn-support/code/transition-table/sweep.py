"""Continuation sweep in A of the CAID of the amplitude-constrained AWGN channel, with
precise location of every support-size transition.

Usage (defaults reproduce the data files in this directory):
    OMP_NUM_THREADS=2 python3 sweep.py --Amax 20 --dA 0.02 --h 0.04 --out data

Along a branch of fixed support size K we monitor four event functions:
  even K : E_birth = i(0) - C          (< 0 while K is optimal; = 0 -> new atom born at 0)
           E_merge = x_1               (> 0; -> 0 would mean the inner pair merges at 0)
  odd  K : E_split = i''(0)            (< 0 while K is optimal; = 0 -> the 0-atom splits)
           E_death = w0                (> 0; -> 0 would mean the 0-atom dies)
  all K  : min nonzero-atom mass (> 0), and the largest value of i(x) - C at local maxima of i
           on [0, A] that are not atoms ("nonlocal KKT margin", must stay < 0).
E_birth / E_split events are the transitions predicted by the strong Sharma-Shamai conjecture
(K -> K+1).  E_merge / E_death / mass->0 events would be *decreases* of K (counterexample to
monotonicity); a nonlocal margin reaching 0 would be a birth away from the origin.
Every event is located by Brent's method on A to xtol 1e-14; the branch is then switched by
solving the K+1 system with A free and the newborn parameter (w0 or x_1) fixed at small
values, which gives the direction of the bifurcation (A(eps) > A*  <=>  K increases with A).
"""
from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time

import numpy as np
from scipy.optimize import brentq

from awgn_caid import Channel, Quad, State, binary_state


def events(ch: Channel, st: State):
    y, lp = ch.prepare(st)
    ev = {}
    if st.odd:
        ev["split"] = ch.idens([0.0], y, lp, 2)[0]
        ev["death"] = st.w0
    else:
        ev["birth"] = ch.idens([0.0], y, lp)[0] - st.C
        ev["merge"] = st.xin[0] if st.m > 1 else st.A
    ev["minmass"] = float(np.min(st.pos_masses()))
    return ev


def interp_state(s1: State, s2: State, A: float) -> State:
    t = (A - s1.A) / (s2.A - s1.A)
    st = s1.copy()
    st.A = A
    st.xin = (1 - t) * s1.xin + t * s2.xin
    st.win = (1 - t) * s1.win + t * s2.win
    st.w0 = (1 - t) * s1.w0 + t * s2.w0
    st.C = (1 - t) * s1.C + t * s2.C
    return st


def locate(ch, s1, s2, key):
    """Root in A of event `key` along the branch between states s1 (A1) and s2 (A2)."""
    cache = {}

    def f(A):
        st = ch.solve(interp_state(s1, s2, A))
        cache[A] = st
        return events(ch, st)[key]

    Astar = brentq(f, s1.A, s2.A, xtol=1e-14, rtol=1e-15, maxiter=200)
    st = ch.solve(interp_state(s1, s2, Astar))
    return Astar, st


def switch_birth(ch, st_star, Astar, eps_list=(1e-7, 1e-6, 1e-5, 1e-4, 3e-4, 1e-3, 2e-3, 4e-3)):
    """Even K at A* (i(0)=C) -> odd K+1 with w0 = eps fixed, A free."""
    res = []
    sols = []
    cur = None
    for eps in eps_list:
        g = st_star.copy() if cur is None else cur.copy()
        g.K = st_star.K + 1
        g.w0 = eps
        if cur is None:
            g.win = st_star.win * (1 - eps)
        sol = ch.solve(g, mode="w0")
        res.append((eps, sol.A - Astar))
        sols.append(sol)
        cur = sol
    return res, sols


def switch_split(ch, st_star, Astar,
                 eps_list=(1e-3, 2e-3, 4e-3, 8e-3, 1.6e-2, 3e-2, 5e-2, 8e-2, 0.12, 0.16, 0.2)):
    """Odd K at A* (i''(0)=0) -> even K+1 with x_1 = eps fixed, A free."""
    res = []
    sols = []
    cur = None
    for eps in eps_list:
        if cur is None:
            g = State(st_star.K + 1, st_star.A, np.concatenate([[eps], st_star.xin]),
                      np.concatenate([[st_star.w0 / 2], st_star.win]), 0.0, st_star.C)
        else:
            g = cur.copy()
            g.xin = g.xin.copy(); g.xin[0] = eps
        sol = ch.solve(g, mode="x1")
        res.append((eps, sol.A - Astar))
        sols.append(sol)
        cur = sol
    return res, sols


def fmt_state(st):
    s, q = st.atoms_masses()
    return {"K": st.K, "A": st.A, "C_nats": st.C,
            "pos_atoms": [float(v) for v in st.pos_atoms()],
            "pos_masses": [float(v) for v in st.pos_masses()],
            "w0": float(st.w0) if st.odd else None}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--Amin", type=float, default=0.5)
    ap.add_argument("--Amax", type=float, default=20.0)
    ap.add_argument("--dA", type=float, default=0.02)
    ap.add_argument("--h", type=float, default=0.04)
    ap.add_argument("--L", type=float, default=13.0)
    ap.add_argument("--kktdx", type=float, default=0.01)
    ap.add_argument("--out", default="data")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    ch = Channel(Quad(h=a.h, L=a.L))
    tag = f"h{a.h}_dA{a.dA}_Amax{a.Amax}"
    fsweep = open(os.path.join(a.out, f"sweep_{tag}.csv"), "w")
    fsweep.write("A,K,C_nats,newton_res,nonlocal_kkt_margin,argmax_x,event_birth_or_split,"
                 "min_nonzero_mass,w0,masses_sorted_desc\n")
    transitions = []
    t0 = time.time()

    st = binary_state(a.Amin, ch)
    prev = None
    A = a.Amin
    while True:
        ev = events(ch, st)
        margin, xm, _ = ch.kkt_scan(st, dx=a.kktdx)
        s, q = st.atoms_masses()
        qs = np.sort(q)[::-1]
        evbs = ev.get("birth", ev.get("split"))
        fsweep.write(f"{st.A:.6f},{st.K},{st.C:.16e},{getattr(st, '_res', 0):.2e},{margin:.6e},"
                     f"{xm:.6f},{evbs:.6e},{ev['minmass']:.6e},{st.w0 if st.odd else 0:.6e},"
                     + " ".join(f"{v:.12e}" for v in qs) + "\n")
        fsweep.flush()
        if margin > -1e-12 and (st.odd or xm > 1e-9):
            print(f"!! NONLOCAL KKT VIOLATION at A={st.A} x={xm} margin={margin}", flush=True)
            transitions.append({"type": "NONLOCAL_KKT_VIOLATION", "A": st.A, "x": xm,
                                "margin": margin, "state": fmt_state(st)})
        if st.A >= a.Amax - 1e-12:
            break
        # adaptive step: halve dA until Newton (from a linear-extrapolation predictor) converges
        dA_try = a.dA
        for _ in range(16):
            Anext = min(st.A + dA_try, a.Amax)
            g = st.copy() if prev is None or prev.K != st.K else interp_state(prev, st, Anext)
            g.A = Anext
            try:
                nxt = ch.solve(g)
                break
            except (RuntimeError, np.linalg.LinAlgError):
                dA_try /= 2
        else:
            raise SystemExit(f"continuation failed at A={st.A}")
        evn = events(ch, nxt)
        switched = False
        # forward (increasing) transitions
        key_up = "split" if st.odd else "birth"
        key_dn = "death" if st.odd else "merge"
        if ev[key_dn] > 0 and evn[key_dn] <= 0:
            Astar, sst = locate(ch, st, nxt, key_dn)
            print(f"!! DECREASE EVENT {key_dn} at A={Astar!r} K={st.K}", flush=True)
            transitions.append({"type": "DECREASE_" + key_dn, "A": Astar, "state": fmt_state(sst)})
            raise SystemExit("decrease event: inspect manually")
        if evn["minmass"] <= 0:
            raise SystemExit(f"nonzero atom mass -> 0 near A={Anext}")
        if ev[key_up] < 0 and evn[key_up] >= 0:
            Astar, sst = locate(ch, st, nxt, key_up)
            y, lp = ch.prepare(sst)
            info = {"type": key_up, "K_from": st.K, "K_to": st.K + 1, "A": Astar,
                    "C_nats": sst.C, "newton_res": getattr(sst, "_res", 0)}
            if key_up == "birth":
                info["i2_at_0"] = ch.idens([0.0], y, lp, 2)[0]
                dirn, new = switch_birth(ch, sst, Astar)
            else:
                info["i4_at_0"] = ch.idens([0.0], y, lp, 4)[0]
                info["w0_splitting"] = sst.w0
                dirn, new = switch_split(ch, sst, Astar)
            info["bifurcation_eps_dA"] = dirn
            info["direction_increasing"] = all(d > 0 for _, d in dirn)
            dirn = dirn[:5]
            info["state"] = fmt_state(sst)
            transitions.append(info)
            print(f"[{time.time()-t0:7.1f}s] {key_up:5s} K {st.K}->{st.K+1} at A*={Astar:.15f}  "
                  f"dir={info['direction_increasing']}  eps->dA={[f'{e:g}:{d:.3e}' for e, d in dirn]}",
                  flush=True)
            # continue on the new branch from the last eps-continuation point
            st, prev = new[-1], new[-2]
            # sanity: the old branch must violate KKT there (so the switch is forced)
            old = ch.solve(State(nxt.K, st.A, nxt.xin, nxt.win, nxt.w0, nxt.C))
            info["old_branch_event_after"] = events(ch, old)[key_up]
            info["new_branch_kkt_margin_after"] = ch.kkt_scan(st, dx=a.kktdx)[0]
            switched = True
        if not switched:
            prev, st = st, nxt
        elif not (prev.A < st.A):
            raise SystemExit("branch switch did not move A forward")
        with open(os.path.join(a.out, f"transitions_{tag}.json"), "w") as f:
            json.dump(transitions, f, indent=1)
    with open(os.path.join(a.out, f"transitions_{tag}.json"), "w") as f:
        json.dump(transitions, f, indent=1)
    print(f"done in {time.time()-t0:.1f}s; {len(transitions)} transitions", flush=True)


if __name__ == "__main__":
    main()
