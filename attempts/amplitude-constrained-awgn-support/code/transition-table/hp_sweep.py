"""High-precision continuation sweep (python-flint / arb) of the CAID of the
amplitude-constrained AWGN channel, with every support transition solved directly.

Usage (reproduces data/hp_transitions.json, data/hp_sweep.csv):
    python hp_sweep.py --Amax 30 --dA 0.05 --prec 192 --out data

Per step (A -> A + dA, Newton from a linear predictor, step halved on failure):
  * solve the K-point KKT system to |residual| < 2^-(prec-40);
  * event functions  even K: E_up = i(0) - C, E_dn = x_1;   odd K: E_up = i''(0), E_dn = w0;
  * nonlocal KKT scan: max of i(x) - C over local maxima of i on [0, A] that are not atoms
    (grid dx = 0.05 + Newton refinement).
When E_up changes sign (- to +) between two steps, the augmented system (KKT + E_up = 0,
A unknown) is solved directly ("birth"/"split" mode of hp_solver).  The transition is then
re-solved with trapezoid step 2^-4 instead of 2^-5 (quadrature-error estimate).  The new
branch is entered by fixing the newborn parameter (w0 for a birth, x_1 for a split) at small
eps and solving for A(eps): A(eps) > A* means the new atom appears as A increases; then an
adaptive continuation in eps (w0 up to 5e-3, x_1 up to 0.4) develops the new branch before
continuation in A resumes (x_1 ~ sqrt(A - A*) after a split, so continuing in A directly is
ill-conditioned).
Newton: continuation steps use the analytic Jacobian evaluated in float64 (fast; the residual
is always evaluated in arb so the converged point is the arb-precision solution), falling back
to the arb Jacobian; transition and branch-switch solves use the arb Jacobian.  Damping uses
Deuflhard's natural monotonicity test (see hp_solver.HP.solve).
`--resume ckpt.json` restarts from a checkpointed state (data/hp_checkpoint.json).
A sign change of E_dn (atom dying / inner pair merging at 0: K would DEcrease), a nonzero
atom mass reaching 0, or a nonlocal KKT value >= 0 stops the run as an anomaly.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import time

from flint import arb, ctx

import hp_solver
from hp_solver import HP, HState


def interp(s1: HState, s2: HState, A):
    A = arb(A)
    t = (A - s1.A) / (s2.A - s1.A)
    st = s1.copy()
    st.A = A
    st.xin = [((1 - t) * a + t * b).mid() for a, b in zip(s1.xin, s2.xin)]
    st.win = [((1 - t) * a + t * b).mid() for a, b in zip(s1.win, s2.win)]
    st.w0 = ((1 - t) * s1.w0 + t * s2.w0).mid()
    st.C = ((1 - t) * s1.C + t * s2.C).mid()
    return st


def extrap(s1: HState, s2: HState, e1, e2, e3):
    """Linear extrapolation of all unknowns of two branch-switch solutions in the parameter eps."""
    t = arb(e3 - e1) / arb(e2 - e1)
    st = s2.copy()
    st.A = ((1 - t) * s1.A + t * s2.A).mid()
    st.xin = [((1 - t) * a + t * b).mid() for a, b in zip(s1.xin, s2.xin)]
    st.win = [((1 - t) * a + t * b).mid() for a, b in zip(s1.win, s2.win)]
    st.w0 = ((1 - t) * s1.w0 + t * s2.w0).mid()
    st.C = ((1 - t) * s1.C + t * s2.C).mid()
    return st


def evs(hp: HP, st: HState):
    e = hp.events(st)
    up = e["split"] if st.odd else e["birth"]
    dn = e["death"] if st.odd else e["merge"]
    return float(up.mid()), float(dn.mid()), float(e["minmass"])


def sdump(st: HState, digits=30):
    return {"K": st.K, "A": st.A.str(digits, radius=False), "C_nats": st.C.str(digits, radius=False),
            "pos_atoms": [v.str(digits, radius=False) for v in st.xin] + [st.A.str(digits, radius=False)],
            "pos_masses": [v.str(digits, radius=False) for v in st.win] + [st.wA().str(digits, radius=False)],
            "w0": st.w0.str(digits, radius=False) if st.odd else None}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--Amin", type=float, default=0.5)
    ap.add_argument("--Amax", type=float, default=30.0)
    ap.add_argument("--dA", type=float, default=0.05)
    ap.add_argument("--prec", type=int, default=192)
    ap.add_argument("--hlog2", type=int, default=-5)
    ap.add_argument("--kktdx", type=float, default=0.05)
    ap.add_argument("--out", default="data")
    ap.add_argument("--resume", default=None, help="json state file to resume from")
    a = ap.parse_args()
    hp_solver.set_prec(a.prec)
    os.makedirs(a.out, exist_ok=True)
    hp = HP(h_log2=a.hlog2)
    hp_coarse = HP(h_log2=a.hlog2 + 1)
    ftr = os.path.join(a.out, "hp_transitions.json")
    fsw = os.path.join(a.out, "hp_sweep.csv")
    transitions = []
    t0 = time.time()

    if a.resume:
        d = json.load(open(a.resume))
        transitions = json.load(open(ftr))
        s = d["state"]
        st = HState(s["K"], arb(s["A"]), [arb(v) for v in s["pos_atoms"][:-1]],
                    [arb(v) for v in s["pos_masses"][:-1]], arb(s["w0"]) if s["w0"] else 0, arb(s["C_nats"]))
        st = hp.solve(st)
        fs = open(fsw, "a")
    else:
        st = hp.solve(HState(2, a.Amin, [], [], 0, 0.1))
        fs = open(fsw, "w")
        fs.write("A,K,C_nats,E_up,E_dn,min_nonzero_mass,nonlocal_kkt_max,nonlocal_argmax,"
                 "masses_sorted_desc\n")
    prev = None
    dA = a.dA
    skip_row = bool(a.resume)
    while True:
        up, dn, mm = evs(hp, st)
        nl, nlx = hp.kkt_scan(st, dx=a.kktdx, prepared=True)
        qs = st.win + [st.wA()]
        ms = sorted([float(v.mid()) for v in qs] * 2 + ([float(st.w0.mid())] if st.odd else []), reverse=True)
        if not skip_row:
            fs.write(f"{float(st.A.mid()):.10f},{st.K},{st.C.str(25, radius=False)},{up:.6e},{dn:.6e},{mm:.6e},"
                     f"{nl:.6e},{nlx if nlx is not None else 'nan'}," + " ".join(f"{v:.10e}" for v in ms) + "\n")
        skip_row = False
        fs.flush()
        if nl >= -1e-30 and not (not st.odd and nlx is not None and nlx < 1e-9):
            transitions.append({"type": "ANOMALY_nonlocal_kkt", "A": float(st.A.mid()), "x": nlx, "val": nl,
                                "state": sdump(st)})
            json.dump(transitions, open(ftr, "w"), indent=1)
            raise SystemExit(f"nonlocal KKT violation at A={float(st.A.mid())} x={nlx} val={nl}")
        json.dump({"state": sdump(st, 50)}, open(os.path.join(a.out, "hp_checkpoint.json"), "w"))
        if float(st.A.mid()) >= a.Amax - 1e-12:
            break
        step = dA
        for _ in range(20):
            An = min(float(st.A.mid()) + step, a.Amax)
            g = st.copy() if prev is None else interp(prev, st, An)
            g.A = arb(An)
            try:
                nxt = hp.solve(g)                 # float64 Newton matrix (fast)
                break
            except (RuntimeError, ZeroDivisionError, ValueError):
                try:
                    nxt = hp.solve(g, jac="arb")  # exact analytic Jacobian in arb
                    break
                except (RuntimeError, ZeroDivisionError, ValueError):
                    step /= 2
        else:
            raise SystemExit(f"continuation failed at A={float(st.A.mid())}")
        upn, dnn, mmn = evs(hp, nxt)
        if dn > 0 and dnn <= 0:
            transitions.append({"type": "ANOMALY_decrease", "A_between": [float(st.A.mid()), An],
                                "state": sdump(nxt)})
            json.dump(transitions, open(ftr, "w"), indent=1)
            raise SystemExit("E_dn sign change: support would shrink")
        if mmn <= 0:
            raise SystemExit("nonzero atom mass reached 0")
        if up < 0 and upn >= 0:
            kind = "split" if st.odd else "birth"
            g = interp(st, nxt, float(st.A.mid()) - up * (An - float(st.A.mid())) / (upn - up))
            sstar = hp.solve(g, mode=kind, jac="arb")
            Astar = sstar.A
            if not (st.A.mid() < Astar.mid() < nxt.A.mid()):
                raise SystemExit("transition root outside bracket")
            # quadrature check with doubled step
            sc = hp_coarse.solve(sstar, mode=kind, jac="arb")
            hp.prepare(sstar)
            info = {"type": kind, "K_from": st.K, "K_to": st.K + 1,
                    "A_star": Astar.str(40, radius=False),
                    "A_star_h2x_minus_h": float((sc.A - Astar).mid()),
                    "C_nats": sstar.C.str(30, radius=False),
                    "i2_at_0": float(hp.idens(arb(0), 2).mid()),
                    "i4_at_0": float(hp.idens(arb(0), 4).mid()),
                    "newton_hist": sstar.hist}
            # branch switch
            dirs = []
            sols = []
            if kind == "birth":
                cur = sstar.copy(); cur.K += 1
                seeds, eps_max = [1e-20, 1e-12, 1e-8, 1e-6, 1e-5], 5e-3
                setp = lambda z, e: setattr(z, "w0", arb(e))
                smode = "w0"
            else:
                cur = HState(st.K + 1, Astar, [arb("1e-6")] + sstar.xin, [sstar.w0 / 2] + sstar.win, 0, sstar.C)
                seeds, eps_max = [1e-6, 1e-5, 1e-4, 1e-3, 3e-3], 0.4
                setp = lambda z, e: z.xin.__setitem__(0, arb(e))
                smode = "x1"
            # (a) fixed small eps: direction and coefficient of the bifurcating branch
            for eps in seeds:
                g = extrap(sols[-2], sols[-1], dirs[-2][0], dirs[-1][0], eps) if len(sols) >= 2 else cur.copy()
                setp(g, eps)
                cur = hp.solve(g, mode=smode, jac="arb")
                dirs.append((eps, float((cur.A - Astar).mid())))
                sols.append(cur.copy())
            # (b) adaptive natural-parameter continuation in eps until the new branch is
            #     well developed (eps_max), so that continuation in A is regular afterwards
            e, de, budget = seeds[-1], seeds[-1], 40
            while e < eps_max and de > e * 1e-3 and budget > 0:
                budget -= 1
                en = min(e + de, eps_max)
                g = extrap(sols[-2], sols[-1], dirs[-2][0], dirs[-1][0], en)
                setp(g, en)
                try:
                    cur = hp.solve(g, mode=smode, jac="arb", maxit=10)
                except (RuntimeError, ZeroDivisionError, ValueError):
                    de /= 2
                    continue
                dirs.append((en, float((cur.A - Astar).mid())))
                sols.append(cur.copy())
                e, de = en, min(de * 1.5, 0.5 * en if smode == "w0" else 0.05)
            if kind == "birth":
                info["dA_dw0"] = dirs[1][1] / dirs[1][0]
            else:
                info["dA_dx1sq"] = dirs[1][1] / dirs[1][0] ** 2
                info["w0_at_split"] = float(sstar.w0.mid())
            info["eps_dA"] = dirs[:len(seeds)] + dirs[len(seeds)::max(1, (len(dirs) - len(seeds)) // 8)]
            info["direction_increasing"] = all(d > 0 for _, d in dirs)
            # old branch must be KKT-infeasible beyond A*: E_up > 0 at the next sweep point
            info["old_branch_E_up_after"] = upn
            info["state_at_transition"] = sdump(sstar)
            transitions.append(info)
            json.dump(transitions, open(ftr, "w"), indent=1)
            print(f"[{time.time()-t0:8.1f}s] {kind:5s} K {st.K}->{st.K+1}  A* = {Astar.str(30, radius=False)}"
                  f"  h-check {info['A_star_h2x_minus_h']:.1e}  dir {info['direction_increasing']}"
                  f"  i2(0)={info['i2_at_0']:.3e} i4(0)={info['i4_at_0']:.3e}", flush=True)
            st, prev = sols[-1], sols[-2]
            dA = a.dA / 8                 # restart cautiously on the new branch
            continue
        prev, st = st, nxt
        dA = min(a.dA, 2 * step)      # grow the step back after a halving
    print(f"done {time.time()-t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
