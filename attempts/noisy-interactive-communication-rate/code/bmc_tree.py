"""Uniform random-tree T-bit alternating protocol (Alice speaks at even depths, Bob at odd).
Each party's input is its bit at every node consistent with its own earlier bits.  The
noiseless frozen round is the binary multiplying channel: both parties see u_A*u_B
(u=1 <-> listen, u=0 <-> send 1; send 0 is equivalent to listen and is dropped).
A zero-error deterministic protocol's knowledge state is the set S of input pairs (i,j)
consistent with the common output string; one round with actions A (Alice inputs with
u_A=1) and B splits S into S1 = S & (A x B) and S0 = S - S1."""
import itertools
def build(T):
    def inputs(owner):
        res = [{}]
        for L in range(T):
            if L % 2 != owner: continue
            new = []
            for d in res:
                hs = [()]
                for k in range(L):
                    hs = [h + (d[h],) for h in hs] if k % 2 == owner else [h + (b,) for h in hs for b in (0, 1)]
                for bits in itertools.product((0, 1), repeat=len(hs)):
                    e = dict(d); e.update(zip(hs, bits)); new.append(e)
            res = new
        return res
    Xs, Ys = inputs(0), inputs(1)
    def tau(x, y):
        h = ()
        for L in range(T):
            h = h + ((x[h] if L % 2 == 0 else y[h]),)
        return h
    P = [(i, j) for i in range(len(Xs)) for j in range(len(Ys))]
    return Xs, Ys, P, {p: tau(Xs[p[0]], Ys[p[1]]) for p in P}
def splits(S):
    """All distinct nontrivial (S1, S0) splits of state S by one BMC round."""
    xs = sorted({i for i, _ in S}); ys = sorted({j for _, j in S}); seen = set()
    for ma in range(1, 1 << len(xs)):
        A = {xs[k] for k in range(len(xs)) if ma >> k & 1}
        for mb in range(1, 1 << len(ys)):
            B = {ys[k] for k in range(len(ys)) if mb >> k & 1}
            S1 = frozenset(p for p in S if p[0] in A and p[1] in B)
            if S1 and len(S1) != len(S) and S1 not in seen:
                seen.add(S1); yield (A, B), S1, S - S1
