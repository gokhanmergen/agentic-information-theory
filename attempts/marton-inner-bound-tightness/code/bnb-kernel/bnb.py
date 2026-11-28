#!/usr/bin/env python3
"""Branch-and-bound with the scheme-K box check (exact integers; see schemek.py).

Proves (if every job reports certified) G < T on the closed simplex for each listed job.

Jobs: the 27 orbit representatives of maps f:{0,1}^2->{0,1,2} and the branches sup:u, sup:v.
With --dp the 9 one-sided orbits (f depends on u only or on v only) are skipped: for such f,
G(P_UVX) <= G_branch(P_X) by data processing (X = phi(U): I(U;Y) = I(X;Y) and
I(V;Z) <= I(V;U); symmetrically for X = phi(V)), and the branches are certified on the whole
2-simplex.

Search: depth-first; a box is a leaf when box_check passes; otherwise its bounds-consistent hull
is split at the midpoint of its longest side (ties: lowest index).  The tree shape is recorded
as a bit string (1 = split, 0 = leaf) in preorder, which together with the deterministic split
rule is the whole certificate for a kernel checker that recomputes boxes.

Usage:
  python -I bnb.py --job map:0120 [--margin-e7 7] [--tree out.bits]
  python -I bnb.py --all --dp --procs 3 --out results.json
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from fractions import Fraction as Fr
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import schemek as K  # noqa: E402

# T5 of the independent certificate (Claim 2): B_T < T5 = G(19) + 5.000000000000000189e-7
T5 = Fr(-532356454721386925147158010951, 500000000000000000000000000000)


def one_sided(f):
    return (f[0] == f[1] and f[2] == f[3]) or (f[0] == f[2] and f[1] == f[3])


def all_jobs(dp: bool):
    jobs = []
    for rep, _orb in K.M.orbit_representatives():
        if dp and one_sided(rep):
            continue
        jobs.append("map:" + "".join(map(str, rep)))
    return jobs + ["sup:u", "sup:v"]


def make_model(job):
    kind, key = job.split(":")
    if kind == "map":
        return K.Model(K.M.map_model(tuple(int(c) for c in key)))
    return K.branch_model(key)


def certify(m, T: Fr, max_nodes: int, want_tree=False, fw=False):
    Tn, Td = T.numerator, T.denominator
    root = K.tighten([0] * m.n, [K.ONE] * m.n)
    stack = [(root[0], root[1], 0)]
    nodes = leaves = 0
    anchored = 0
    anchors = []
    max_depth = 0
    bits = [] if want_tree else None
    while stack:
        lo, hi, d = stack.pop()
        nodes += 1
        if nodes > max_nodes:
            return dict(certified=False, reason="max_nodes", nodes=nodes)
        if K.box_check(m, lo, hi, Tn, Td):
            leaves += 1
            if want_tree:
                bits.append(0)
            continue
        if fw:
            u = K.fw_anchor(m, lo, hi)
            if K.box_check(m, lo, hi, Tn, Td, u):
                leaves += 1
                anchored += 1
                if want_tree:
                    bits.append(2)
                    anchors.append(u)
                continue
        if want_tree:
            bits.append(1)
        widths = [b - a for a, b in zip(lo, hi)]
        ax = max(range(m.n), key=lambda i: (widths[i], -i))
        if widths[ax] < 2:
            return dict(certified=False, reason="unsplittable", nodes=nodes,
                        lo=[str(x) for x in lo], hi=[str(x) for x in hi])
        mid = (lo[ax] + hi[ax]) // 2
        # push right child first so that the left child is processed first (preorder L, R)
        for left in (False, True):
            nlo, nhi = list(lo), list(hi)
            if left:
                nhi[ax] = mid
            else:
                nlo[ax] = mid
            ch = K.tighten(nlo, nhi)
            if ch is not None:
                stack.append((ch[0], ch[1], d + 1))
                max_depth = max(max_depth, d + 1)
            elif want_tree:
                pass  # an empty child is recomputed (and skipped) by the checker
    res = dict(certified=True, nodes=nodes, leaves=leaves, anchored_leaves=anchored, max_depth=max_depth)
    if want_tree:
        res["tree_symbols"] = len(bits)
        res["_bits"] = bits
        res["_anchors"] = anchors
    return res


def run_job(args):
    job, T, max_nodes, tree_dir, fw = args
    m = make_model(job)
    t0 = time.time()
    res = certify(m, T, max_nodes, want_tree=tree_dir is not None, fw=fw)
    if tree_dir is not None and res.get("certified"):
        bits = res.pop("_bits")
        anchors = res.pop("_anchors")
        tag = job.replace(":", "_") + ("_fw" if fw else "")
        with open(os.path.join(tree_dir, tag + ".bits"), "w") as fh:
            fh.write("".join(map(str, bits)))
        if fw:
            with open(os.path.join(tree_dir, tag + ".anchors"), "w") as fh:
                fh.write("\n".join(" ".join(map(str, u)) for u in anchors))
    res.pop("_bits", None)
    res.pop("_anchors", None)
    res.update(job=job, seconds=round(time.time() - t0, 1))
    print(json.dumps(res), flush=True)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--job")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--dp", action="store_true")
    ap.add_argument("--procs", type=int, default=1)
    ap.add_argument("--max-nodes", type=int, default=20_000_000)
    ap.add_argument("--margin-e7", type=Fr, default=Fr(7),
                    help="T = T5 + margin*1e-7 (default 7: tau = G(19) + 1.2e-6)")
    ap.add_argument("--target", help="exact T (overrides --margin-e7)")
    ap.add_argument("--tree-dir")
    ap.add_argument("--fw", action="store_true", help="try Frank-Wolfe anchors before splitting")
    ap.add_argument("--out")
    a = ap.parse_args()
    T = Fr(a.target) if a.target else T5 + a.margin_e7 / 10 ** 7
    print("T =", T, "~", float(T), " T - T5 =", float(T - T5))
    jobs = [a.job] if a.job else all_jobs(a.dp)
    t0 = time.time()
    results = []
    if a.procs == 1:
        for j in jobs:
            results.append(run_job((j, T, a.max_nodes, a.tree_dir, a.fw)))
    else:
        with Pool(a.procs) as pool:
            for r in pool.imap_unordered(run_job, [(j, T, a.max_nodes, a.tree_dir, a.fw) for j in jobs]):
                results.append(r)
    if a.out:
        json.dump(dict(T=f"{T.numerator}/{T.denominator}", results=results), open(a.out, "w"), indent=1)
    ok = all(r["certified"] for r in results)
    print("ALL CERTIFIED" if ok else "NOT ALL CERTIFIED", "jobs", len(results),
          "nodes", sum(r["nodes"] for r in results),
          "leaves", sum(r.get("leaves", 0) for r in results),
          "time %.0fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
