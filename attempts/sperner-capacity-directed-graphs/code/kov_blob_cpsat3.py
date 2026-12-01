"""Transitive sums of structured blobs inside D^3 (CP-SAT), lower bound on C(D).

Usage: python3 kov_blob_cpsat3.py MASK TIMELIMIT_S [C_NUM C_DEN]

Items: singletons x in V^3 (weight 1) and "structured copies" of D^j (j = 1, 2): the image of
V^j under a map that is the identity on j chosen coordinates and constant on the others.  Such a
copy induces a digraph containing D^j (arcs of D^j are preserved coordinate-wise), so its
capacity is >= C(D)^j >= c^j where c is a proven lower bound on C(D) (default sqrt5, used as
the rational c = C_NUM/C_DEN <= sqrt5).  Chosen items must be disjoint; for two chosen items
P, Q either all arcs P -> Q exist, or all arcs Q -> P exist (then they are ordered accordingly).
By the transitive-sum lemma, C(D)^3 >= sum of weights.  Prints the optimum (or best found).
"""
import itertools, sys
from fractions import Fraction
from ortools.sat.python import cp_model


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def main():
    mask, tl = int(sys.argv[1]), float(sys.argv[2])
    c = Fraction(int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else Fraction(2236, 1000)
    assert c * c <= 5
    n, k = 5, 3
    E = {p for kk, p in enumerate(pairs(n)) if mask >> kk & 1}
    V = list(itertools.product(range(n), repeat=k))
    vid = {v: i for i, v in enumerate(V)}
    arc = lambda x, y: any((x[i], y[i]) in E for i in range(k))
    items = [((vid[x],), Fraction(1)) for x in V]
    for j in (1, 2):
        for idc in itertools.combinations(range(k), j):
            rest = [i for i in range(k) if i not in idc]
            for consts in itertools.product(range(n), repeat=k - j):
                S = []
                for w in itertools.product(range(n), repeat=j):
                    x = [0] * k
                    for a, i in enumerate(idc):
                        x[i] = w[a]
                    for a, i in enumerate(rest):
                        x[i] = consts[a]
                    S.append(vid[tuple(x)])
                items.append((tuple(S), c ** j))
    m = cp_model.CpModel()
    I = len(items)
    b = [m.NewBoolVar(f"b{i}") for i in range(I)]
    pos = [m.NewIntVar(0, I, f"p{i}") for i in range(I)]
    cover = {}
    for i, (S, _) in enumerate(items):
        for v in S:
            cover.setdefault(v, []).append(b[i])
    for v, lst in cover.items():
        m.AddAtMostOne(lst)
    sets = [set(S) for S, _ in items]
    for i in range(I):
        for j in range(i + 1, I):
            if sets[i] & sets[j]:
                continue  # already excluded by AtMostOne
            fw = all(arc(V[x], V[y]) for x in items[i][0] for y in items[j][0])
            bw = all(arc(V[y], V[x]) for x in items[i][0] for y in items[j][0])
            if not fw and not bw:
                m.AddBoolOr([b[i].Not(), b[j].Not()])
            elif fw and not bw:
                m.Add(pos[i] < pos[j]).OnlyEnforceIf([b[i], b[j]])
            elif bw and not fw:
                m.Add(pos[j] < pos[i]).OnlyEnforceIf([b[i], b[j]])
    den = c.denominator ** 2
    m.Maximize(sum(int(w * den) * b[i] for i, (_, w) in enumerate(items)))
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = tl
    sol.parameters.num_workers = 8
    st = sol.Solve(m)
    chosen = [i for i in range(I) if sol.Value(b[i])]
    val = sum(items[i][1] for i in chosen)
    print(mask, sol.StatusName(st), "items", I, "best weight %.5f" % float(val),
          "bound %.5f" % (sol.BestObjectiveBound() / den), "-> C >= %.5f" % float(val) ** (1 / 3),
          "(sqrt5^3 = %.5f)" % 5 ** 1.5, flush=True)
    print("chosen:", [(len(items[i][0]), float(items[i][1])) for i in sorted(chosen, key=lambda i: sol.Value(pos[i]))])


main()
