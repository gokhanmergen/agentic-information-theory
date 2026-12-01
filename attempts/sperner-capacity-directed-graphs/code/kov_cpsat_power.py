"""t(D^k) by CP-SAT: largest S in V^k with an order in which every earlier->later pair is an arc
of D^k (x -> y iff (x_i, y_i) in E for some i).  C(D) >= t(D^k)^(1/k).

Usage: python3 kov_cpsat_power.py MASK K TIMELIMIT_S [--sym]
  --sym : instead maximise a genuine Sperner code (arcs in both directions for every pair).
Model: s_x in {0,1}; pos_x in [0, N); non-adjacent pairs: not both; one-way x->y: both => pos_x < pos_y.
Prints best size, the solver's proven upper bound, and the witness (then re-checked exactly).
"""
import itertools, sys
from ortools.sat.python import cp_model


def pairs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def main():
    mask, k, tl = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    sym = "--sym" in sys.argv
    n = 5
    E = {p for kk, p in enumerate(pairs(n)) if mask >> kk & 1}
    V = list(itertools.product(range(n), repeat=k))
    N = len(V)
    arc = lambda x, y: any((x[i], y[i]) in E for i in range(k))
    m = cp_model.CpModel()
    s = [m.NewBoolVar(f"s{i}") for i in range(N)]
    pos = None if sym else [m.NewIntVar(0, N - 1, f"p{i}") for i in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            a, b = arc(V[i], V[j]), arc(V[j], V[i])
            if sym:
                if not (a and b):
                    m.AddBoolOr([s[i].Not(), s[j].Not()])
            elif not a and not b:
                m.AddBoolOr([s[i].Not(), s[j].Not()])
            elif a and not b:
                m.Add(pos[i] < pos[j]).OnlyEnforceIf([s[i], s[j]])
            elif b and not a:
                m.Add(pos[j] < pos[i]).OnlyEnforceIf([s[i], s[j]])
    m.Maximize(sum(s))
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = tl
    sol.parameters.num_workers = 8
    st = sol.Solve(m)
    S = [V[i] for i in range(N) if sol.Value(s[i])]
    # exact re-check of the witness
    if sym:
        assert all(arc(x, y) and arc(y, x) for x, y in itertools.permutations(S, 2))
    else:
        order = sorted(S, key=lambda x: sol.Value(pos[V.index(x)]))
        assert all(arc(order[a], order[b]) for a in range(len(order)) for b in range(a + 1, len(order)))
        S = order
    print(mask, "k=%d" % k, "sym" if sym else "trans", "best=%d" % len(S), "bound=%d" % round(sol.BestObjectiveBound()),
          sol.StatusName(st), "C>=%.5f" % len(S) ** (1 / k), "witness", S, flush=True)


main()
