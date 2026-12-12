"""Which Cascade modes of (k, d) are touched by the one-node conditioning lift of a
Cascade facet of (k-1, d-1)?

Lift: if w_a a + w_b b >= c on R(n-1, k-1, d-1) (homogeneous form, file size F), then
w_a a + w_b b >= c (F - a) on R(n, k, d), i.e. (w_a + c) a + w_b b >= c after normalizing.
Exact integer arithmetic.  Usage: python3 lift_touch.py KMAX TMAX
"""
import sys
from cascade_facets import casc, facets

KMAX, TMAX = int(sys.argv[1]), int(sys.argv[2])
for k in range(4, KMAX + 1):
    for t in range(0, TMAX + 1):
        d = k + t
        _, F = facets(k - 1, d - 1)
        for (m1, m2, wa, wb, c) in F:
            touched = []
            for mu in range(1, k + 1):
                a, b, Fs = casc(k, d, mu)
                s = (wa + c) * a + wb * b - c * Fs
                assert s >= 0, (k, t, m1, m2, mu, s)
                if s == 0:
                    touched.append(mu)
            print(f"k={k} t={t}: lift of ({k-1},{d-1}) facet modes {m1}-{m2} "
                  f"touches ({k},{d}) modes {touched}")
