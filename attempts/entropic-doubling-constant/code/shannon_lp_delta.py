"""
Exact Shannon LP (polymatroid cone + group functional dependencies + independence)
for:
1. Bounding Delta(Z, X) / d[Z; Z] where
   Delta(Z, X) = (d[Z1+Z2; X] - d[Z; X]) + (d[Z1 | Z1+Z2; X] - d[Z; X])
               = H(Z1+Z2+X) + H(Z1+X, Z2+X) - 2*H(Z1+X) - H(Z1+Z2).
2. Bounding ALL individual and combined terms in the GGMT/Liao 4-copy descent!
"""
import numpy as np
from scipy.optimize import linprog

def solve_shannon_lp_3var():
    """
    Variables: 7 atomic random variables in F_2^n:
      0: Z1
      1: Z2
      2: X
      3: Z1 + Z2
      4: Z1 + X
      5: Z2 + X
      6: Z1 + Z2 + X
    Total 2^7 = 128 subsets S of {0..6}.
    We impose:
      - H(empty) = 0
      - Monotonicity: H(S u {i}) >= H(S)
      - Submodularity (elemental): H(S u {i}) + H(S u {j}) >= H(S) + H(S u {i, j})
      - Functional dependencies (over F_2):
          any 2 of {Z1, Z2, Z1+Z2} determine the 3rd
          any 2 of {Z1, X, Z1+X} determine the 3rd
          any 2 of {Z2, X, Z2+X} determine the 3rd
          any 2 of {Z1+Z2, X, Z1+Z2+X} determine the 3rd
          any 2 of {Z1+X, Z2, Z1+Z2+X} determine the 3rd
          any 2 of {Z2+X, Z1, Z1+Z2+X} determine the 3rd
          any 2 of {Z1+X, Z2+X, Z1+Z2} determine the 3rd!
      - Independence: H(Z1, Z2, X) = H(Z1) + H(Z2) + H(X)
      - Symmetry (Z1, Z2 i.i.d.): H(S) = H(swap(Z1, Z2)(S))
    """
    m = 7
    N = 1 << m

    # Basis vectors in F_2^3 for (Z1, Z2, X):
    vecs = [
        0b001,  # 0: Z1
        0b010,  # 1: Z2
        0b100,  # 2: X
        0b011,  # 3: Z1+Z2
        0b101,  # 4: Z1+X
        0b110,  # 5: Z2+X
        0b111,  # 6: Z1+Z2+X
    ]

    # Compute linear closure of each subset S of {0..6}!
    # Two subsets with the same linear span in F_2^3 have IDENTICAL entropy!
    def span_of_mask(mask):
        sp = {0}
        for i in range(m):
            if (mask >> i) & 1:
                v = vecs[i]
                sp = sp | {u ^ v for u in sp}
        return frozenset(sp)

    spans = {}
    mask_to_var = {}
    var_to_span = []
    for mask in range(N):
        sp = span_of_mask(mask)
        if sp not in spans:
            spans[sp] = len(var_to_span)
            var_to_span.append(sp)
        mask_to_var[mask] = spans[sp]

    nvars = len(var_to_span)
    print(f"7 variables over F_2^3 -> {nvars} distinct linear subspaces (entropy variables)!")

    # Build symmetry map: swap Z1 (bit 0) and Z2 (bit 1)
    def swap_span(sp):
        def sw(v):
            b0 = v & 1
            b1 = (v >> 1) & 1
            b2 = (v >> 2) & 1
            return (b2 << 2) | (b0 << 1) | b1
        return frozenset(sw(v) for v in sp)

    # Identify symmetry classes
    sym_map = {}
    sym_classes = []
    for vid, sp in enumerate(var_to_span):
        sp2 = swap_span(sp)
        key = min(tuple(sorted(sp)), tuple(sorted(sp2)))
        if key not in sym_map:
            sym_map[key] = len(sym_classes)
            sym_classes.append(key)
    nsym = len(sym_classes)
    mask_to_sym = [sym_map[min(tuple(sorted(var_to_span[mask_to_var[mask]])),
                               tuple(sorted(swap_span(var_to_span[mask_to_var[mask]]))))]
                   for mask in range(N)]
    print(f"After Z1<->Z2 symmetry: {nsym} distinct entropy variables!")

    def var_of(*indices):
        mask = 0
        for i in indices:
            mask |= (1 << i)
        return mask_to_sym[mask]

    # Collect elemental Shannon inequalities: A_ub @ h <= b_ub
    ineqs = set()
    # 1. Monotonicity: H(S) - H(S u {i}) <= 0
    for mask in range(N):
        v1 = mask_to_sym[mask]
        for i in range(m):
            v2 = mask_to_sym[mask | (1 << i)]
            if v1 != v2:
                row = [0.0] * nsym
                row[v1] += 1.0
                row[v2] -= 1.0
                ineqs.add(tuple(row))
    # 2. Submodularity: H(S) + H(S u {i, j}) - H(S u {i}) - H(S u {j}) <= 0
    for mask in range(N):
        v0 = mask_to_sym[mask]
        for i in range(m):
            if (mask >> i) & 1:
                continue
            for j in range(i + 1, m):
                if (mask >> j) & 1:
                    continue
                vi = mask_to_sym[mask | (1 << i)]
                vj = mask_to_sym[mask | (1 << j)]
                vij = mask_to_sym[mask | (1 << i) | (1 << j)]
                row = [0.0] * nsym
                row[v0] += 1.0
                row[vij] += 1.0
                row[vi] -= 1.0
                row[vj] -= 1.0
                if any(abs(x) > 0 for x in row):
                    ineqs.add(tuple(row))

    A_ub = np.array(list(ineqs), dtype=np.float64)
    b_ub = np.zeros(len(ineqs), dtype=np.float64)

    # Equalities:
    # 1. H(empty) = 0
    # 2. Independence: H(Z1, Z2, X) = H(Z1) + H(Z2) + H(X)
    #    Note: H(Z1, Z2) = 2*H(Z1), H(Z1, X) = H(Z1) + H(X), H(Z1, Z2, X) = 2*H(Z1) + H(X)
    eqs = []
    # H(empty) = 0
    r = np.zeros(nsym); r[var_of()] = 1.0; eqs.append((r, 0.0))
    # H(Z1, Z2) - 2 H(Z1) = 0
    r = np.zeros(nsym); r[var_of(0, 1)] = 1.0; r[var_of(0)] = -2.0; eqs.append((r, 0.0))
    # H(Z1, X) - H(Z1) - H(X) = 0
    r = np.zeros(nsym); r[var_of(0, 2)] = 1.0; r[var_of(0)] = -1.0; r[var_of(2)] = -1.0; eqs.append((r, 0.0))
    # H(Z1, Z2, X) - 2 H(Z1) - H(X) = 0
    r = np.zeros(nsym); r[var_of(0, 1, 2)] = 1.0; r[var_of(0)] = -2.0; r[var_of(2)] = -1.0; eqs.append((r, 0.0))
    # Normalization: k = d[Z; Z] = H(Z1+Z2) - H(Z1) = 1
    r = np.zeros(nsym); r[var_of(3)] = 1.0; r[var_of(0)] = -1.0; eqs.append((r, 1.0))

    A_eq = np.array([e[0] for e in eqs])
    b_eq = np.array([e[1] for e in eqs])

    # Objective 1: maximize Delta = H(Z1+Z2+X) + H(Z1+X, Z2+X) - 2*H(Z1+X) - H(Z1+Z2)
    c = np.zeros(nsym)
    c[var_of(6)] -= 1.0      # -H(Z1+Z2+X)
    c[var_of(4, 5)] -= 1.0   # -H(Z1+X, Z2+X)
    c[var_of(4)] += 2.0      # +2*H(Z1+X)
    c[var_of(3)] += 1.0      # +H(Z1+Z2)

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    print(f"\n[SHANNON LP RESULT] max Delta / d[Z; Z] = {-res.fun:.10f} (status: {res.message})")
    if res.success:
        h = res.x
        print("  Achieving polymatroid values:")
        names = [
            ("H(Z1)", var_of(0)),
            ("H(X)", var_of(2)),
            ("H(Z1+Z2)", var_of(3)),
            ("H(Z1+X)", var_of(4)),
            ("H(Z1+Z2+X)", var_of(6)),
            ("H(Z1+X, Z2+X)", var_of(4, 5)),
        ]
        for nm, vid in names:
            print(f"    {nm:15s} = {h[vid]:.6f}")
        # Check dual certificate!
        # Find nonzero dual multipliers for A_ub!
        if res.ineqlin is not None and res.ineqlin.marginals is not None:
            duals = res.ineqlin.marginals
            nz = np.where(np.abs(duals) > 1e-7)[0]
            print(f"  Dual certificate has {len(nz)} active Shannon inequalities (sum duals={np.sum(np.abs(duals)):.4f})!")

    # Objective 2: maximize d[Z1+Z2; X] - d[Z; X] = H(Z1+Z2+X) - H(Z1+X) - 0.5*k
    c2 = np.zeros(nsym)
    c2[var_of(6)] -= 1.0
    c2[var_of(4)] += 1.0
    res2 = linprog(c2, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    print(f"[SHANNON LP RESULT] max (H(Z1+Z2+X)-H(Z1+X))/k = {-res2.fun:.10f}  => max (d[T;X]-d[Z;X])/k = {-res2.fun - 0.5:.10f}")

    # Objective 3: maximize d[Z1 | Z1+Z2; X] - d[Z; X] = H(Z1+X, Z2+X) - H(Z1+Z2) - H(Z1+X) + 0.5*k
    c3 = np.zeros(nsym)
    c3[var_of(4, 5)] -= 1.0
    c3[var_of(3)] += 1.0
    c3[var_of(4)] += 1.0
    res3 = linprog(c3, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    print(f"[SHANNON LP RESULT] max (d[Z1|T; X]-d[Z;X])/k  = {-res3.fun + 0.5:.10f}")

if __name__ == "__main__":
    solve_shannon_lp_3var()
