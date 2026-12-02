"""Exact toy check of the Event-3b pointwise domination step (gemini-4-neon, Claim 1).

Setting (U1 trivial, so the "type classes given u1^n" are plain type classes):
  T2 = binary length-n sequences of weight w2      (satellite codebook C_2 draws)
  T3 = binary length-n sequences of weight w3      (satellite codebooks C_3, hat C_3 draws)
  joint typicality  <=>  supports of u2 and u3 are disjoint  (no (1,1) symbol pairs,
  mirroring P*(u2=1,u3=1)=0 on the Erasure-Blackwell channel).
Encoder: M = {(j,k): typ(C2[j], C3[k])}; (k2*,k3*) uniform on M; failure if M empty.
The wrong message hat s3 uses the SAME C_2, an independent hat C_3 and an independent
tie-break.  Event 3b = both selections succeed and k2* == hat k2*.

Computed EXACTLY by enumerating all ordered C_2 in T2^N2 and all C_3 in T3^N3:
  L[u2,u3,uh3] = Pr(3b, U2(k2*)=u2, U3(k3*)=u3, hatU3(hat k3*)=uh3)
and compared with the three successive upper bounds of the re-derivation:
  (A) N2/|T2| * (N3/|T3|)^2 * E[g(C2rest)^2]            (before Jensen)
  (B) N2/|T2| * (N3/|T3|)^2 * E[1/(1+S)^2]               (after Jensen; Lemma-2 input)
where S = #{j' != j : C2[j'] in U_{k>=2} A_k}  (A_k = u2's typical with C3[k]).
Every cell with typ(u2,u3)=typ(u2,uh3)=1 should satisfy L <= (A) <= (B).
What this establishes: the finite-n inequalities (selection-probability bound,
|M| >= 1+S, conditional independence given C_2, Jensen) hold exactly at these sizes.
What it does NOT establish: the asymptotic constant 33 / Lemma-2 concentration, nor
anything about the erasure-agreement step or rates.
Usage: python3 toy_event3b.py [n w2 w3 N2 N3]   (default 6 2 2 4 3)
"""
import itertools
import sys
from math import comb

import numpy as np


def seqs(n, w):
    return [s for s in itertools.product((0, 1), repeat=n) if sum(s) == w]


def main(n=6, w2=2, w3=2, N2=4, N3=3):
    T2, T3 = seqs(n, w2), seqs(n, w3)
    a2, a3 = np.array(T2), np.array(T3)
    typ = (a2 @ a3.T == 0).astype(np.int64)          # |T2| x |T3|
    t2, t3 = len(T2), len(T3)
    t3g2 = int(typ[0].sum())                          # |T(U3|U2)|, constant
    p = t3g2 / t3
    C3 = np.array(list(itertools.product(range(t3), repeat=N3)))   # all ordered C_3
    nC3 = len(C3)
    L = np.zeros((t2, t3, t3))
    boundA = np.zeros(N2)   # E[g^2] per slot j (accumulated)
    boundB = np.zeros(N2)   # E[1/(1+S)^2] per slot j
    pC2 = 1.0 / t2 ** N2
    for C2 in itertools.product(range(t2), repeat=N2):
        C2 = np.array(C2)
        Mm = typ[C2][:, C3]                     # (N2, nC3, N3)
        Msz = Mm.sum(axis=(0, 2))               # (nC3,)
        ok = Msz > 0
        inv = np.where(ok, 1.0 / np.maximum(Msz, 1), 0.0)
        # phi[j,u3] = Pr(k2*=j, U3(k3*)=u3 | C2) = E_C3 sum_k 1{C3[k]=u3} Mm[j,k]/|M|
        phi = np.zeros((N2, t3))
        for k in range(N3):
            w = Mm[:, :, k] * inv[None, :] / nC3          # (N2, nC3)
            np.add.at(phi.T, C3[:, k], w.T)
        for j in range(N2):
            L[C2[j]] += pC2 * np.outer(phi[j], phi[j])
            # S for slot j with C3' = C3[1:]: j' != j hitting union of A_k, k>=2
            others = np.delete(C2, j)
            hit = typ[others][:, C3[:, 1:]].max(axis=2)    # (N2-1, nC3)
            S = hit.sum(axis=0)
            g = np.mean(1.0 / (1.0 + S))                   # g(C2rest)
            boundA[j] += pC2 * g * g
            boundB[j] += pC2 * np.mean(1.0 / (1.0 + S) ** 2)
    EA, EB = boundA.mean(), boundB.mean()
    cellA = N2 / t2 * (N3 / t3) ** 2 * EA
    cellB = N2 / t2 * (N3 / t3) ** 2 * EB
    mask = typ[:, :, None] * typ[:, None, :]
    assert np.all(L[mask == 0] < 1e-15), "mass outside jointly typical cells"
    Lmax = L[mask == 1].max()
    unif_cell = 1.0 / (N2 * t2 * t3g2 ** 2)      # (1/N2) * uniform product cell
    print(f"n={n} w2={w2} w3={w3} N2={N2} N3={N3} |T2|={t2} |T3|={t3} |T(U3|U2)|={t3g2} p={p:.4f}")
    print(f"Pr(3b) = {L.sum():.6f}   1/N2 = {1/N2:.6f}   N2*Pr(3b) = {N2*L.sum():.4f}")
    print(f"max cell L = {Lmax:.3e}  bound(A, pre-Jensen) = {cellA:.3e}  bound(B, post-Jensen) = {cellB:.3e}")
    print(f"ratios: maxL/A = {Lmax/cellA:.4f}  A/B = {cellA/cellB:.4f}  (both must be <= 1)")
    print(f"Gamma_n (finite-n, = maxcell-bound(B) / unif_cell) = {cellB/unif_cell:.4f};"
          f"  maxL/unif_cell = {Lmax/unif_cell:.4f}")
    same = L[mask == 1][np.isclose(L[mask == 1], Lmax)]
    diag = np.array([L[a, b, b] for a in range(t2) for b in range(t3) if typ[a, b]])
    print(f"cell values: u3==uh3 -> {diag.max():.3e}; max overall {Lmax:.3e}")
    return Lmax <= cellA * (1 + 1e-12) and cellA <= cellB * (1 + 1e-12)


if __name__ == "__main__":
    args = [int(x) for x in sys.argv[1:]] or [6, 2, 2, 4, 3]
    ok = main(*args)
    print("DOMINATION CHAIN HOLDS" if ok else "VIOLATION")
