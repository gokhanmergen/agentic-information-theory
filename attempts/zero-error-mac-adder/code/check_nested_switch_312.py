"""Independent check of the length-312 construction in 2026-12-03-codex-attack-binary-adder.md.
(1) seed facts: (A,B) and (Abar,B) uniquely decodable; cross-collision arcs; score multiplicities;
(2) exact N_A, N_B and the sum rate log2(N_A N_B)/312;
(3) brute-force unique decodability of the nested-switch construction at small m (base-3 encoding: the word sum a+b
    has digits <= 2, so enc(a)+enc(b) = enc(a+b) and UD <=> all pairwise integer sums distinct);
(4) negative control: a window violating t*g > omega must produce collisions."""
import itertools, numpy as np
from math import comb, log2
from fractions import Fraction
A = [3, 4, 7, 10, 14, 17, 21, 27, 32, 36, 42, 49, 56, 59, 60]
B = [8, 9, 16, 18, 24, 29, 30, 31, 32, 33, 34, 39, 45, 47, 54, 55]
bits = lambda w: [(w >> i) & 1 for i in range(6)]
vsum = lambda a, b: tuple(x + y for x, y in zip(bits(a), bits(b)))
def ud(X, Y):
    s = [vsum(a, b) for a in X for b in Y]; return len(set(s)) == len(s)
Abar = [63 - a for a in A]
C = sorted(set(A) & set(Abar)); E = sorted(set(A) - set(Abar)); Ep = sorted(set(Abar) - set(A))
print(f"(1) UD(A,B)={ud(A,B)}, UD(Abar,B)={ud(Abar,B)}, |C|={len(C)}, E={E}, E'={Ep}, |A||B|={len(A)*len(B)}")
arcs = sorted({(b, b2) for e in E for b in B for e2 in Ep for b2 in B if vsum(e, b) == vsum(e2, b2)})
print(f"    cross-collision arcs (b -> b'): {arcs}")
S = lambda b: bin(b >> 2).count('1')
print(f"    S(b)-S(b') on arcs: {sorted({S(b)-S(b2) for b, b2 in arcs})};  S multiplicities on B: "
      f"{ {k: sum(S(b) == k for b in B) for k in sorted({S(b) for b in B})} }")
m, t = 52, 5
NA = sum(comb(m, j)*3**j*12**(m-j)*(1 + j//t) for j in range(m+1))
poly = np.zeros(1, dtype=object); poly[0] = 1
step = np.array([0, 7, 2, 7], dtype=object)
for _ in range(m): poly = np.convolve(poly, step)
NB = sum(poly[100:110])
print(f"(2) N_A = {NA}\n    N_B = {NB}\n    rate = {log2(NA) + log2(NB):.6f}/312 = {(log2(NA)+log2(NB))/312:.15f}")
def construct(m, t, window):
    pi = {e: 63 - e for e in E}
    Acode = []
    for x in itertools.product(A, repeat=m):
        epos = [i for i, s in enumerate(x) if s in pi]; j = len(epos)
        for r in range(0, j + 1, t):
            y = list(x)
            for i in epos[:r]: y[i] = pi[y[i]]
            Acode.append(tuple(y))
    Bcode = [y for y in itertools.product(B, repeat=m) if window[0] <= sum(S(b) for b in y) <= window[1]]
    enc = lambda w: sum(int(bit)*3**(6*blk + i) for blk, s in enumerate(w) for i, bit in enumerate(bits(s)))
    ea = np.array([enc(w) for w in Acode], dtype=np.int64); eb = np.array([enc(w) for w in Bcode], dtype=np.int64)
    sums = (ea[:, None] + eb[None, :]).ravel()
    return len(Acode), len(Bcode), len(sums) - len(np.unique(sums))
print("(3) brute-force UD of small instances (gap g = 2, need t*g > omega = window width)")
for m_, t_, win in [(2, 1, (4, 5)), (3, 1, (6, 7)), (3, 2, (5, 8)), (2, 2, (3, 6))]:
    na, nb, coll = construct(m_, t_, win)
    print(f"    m={m_} t={t_} S-window={win} (omega={win[1]-win[0]}): |A|={na} |B|={nb} collisions={coll} "
          f"{'UD' if coll == 0 else 'NOT UD'}  rate={log2(na*nb)/(6*m_):.5f}")
print("(4) negative controls (t*g <= omega)")
for m_, t_, win in [(2, 1, (3, 5)), (3, 1, (5, 8))]:
    na, nb, coll = construct(m_, t_, win)
    print(f"    m={m_} t={t_} S-window={win} (omega={win[1]-win[0]}): collisions={coll} {'(expected > 0)' }")
