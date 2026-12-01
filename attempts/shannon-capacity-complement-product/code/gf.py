"""Tiny finite-field arithmetic GF(p^k) via addition/multiplication tables (q <= ~32)."""
import itertools
import numpy as np

IRRED = {  # monic irreducible polynomials, coefficients low -> high (without leading 1)
    (2, 2): [1, 1], (2, 3): [1, 1, 0], (3, 2): [1, 0], (2, 4): [1, 1, 0, 0],
    (5, 2): [2, 0], (7, 2): [1, 0],
}
# x^2 + 1 is irreducible over F_3 and F_7; x^2 + 2 over F_5 (-2 = 3 non-residue mod 5)


class GF:
    def __init__(self, p, k=1):
        self.p, self.k, self.q = p, k, p ** k
        q = self.q
        els = list(itertools.product(range(p), repeat=k))  # coeff tuples low->high
        self.els = els
        idx = {e: i for i, e in enumerate(els)}
        self.add = np.zeros((q, q), dtype=np.int64)
        self.mul = np.zeros((q, q), dtype=np.int64)
        red = IRRED.get((p, k), [])
        for a, ea in enumerate(els):
            for b, eb in enumerate(els):
                self.add[a, b] = idx[tuple((x + y) % p for x, y in zip(ea, eb))]
                prod = [0] * (2 * k - 1)
                for i, x in enumerate(ea):
                    for j, y in enumerate(eb):
                        prod[i + j] = (prod[i + j] + x * y) % p
                for d in range(2 * k - 2, k - 1, -1):  # reduce x^d = -red * x^(d-k)
                    c = prod[d]
                    if c:
                        prod[d] = 0
                        for t, r in enumerate(red):
                            prod[d - k + t] = (prod[d - k + t] - c * r) % p
                self.mul[a, b] = idx[tuple(prod[:k])]
        self.zero, self.one = idx[tuple([0] * k)], idx[tuple([1] + [0] * (k - 1))]
        self.neg = np.array([int(np.where(self.add[a] == self.zero)[0][0]) for a in range(q)])
        self.inv = np.array([int(np.where(self.mul[a] == self.one)[0][0]) if a != self.zero else -1 for a in range(q)])
        self.frob = np.array([self.pow(a, p) for a in range(q)])  # x -> x^p

    def pow(self, a, e):
        r = self.one
        for _ in range(e):
            r = self.mul[r, a]
        return r

    def dot(self, x, y, conj=False, coeffs=None):
        s = self.zero
        for i, (a, b) in enumerate(zip(x, y)):
            if conj:
                b = self.frob[b] if self.k == 2 else b
            t = self.mul[a, b]
            if coeffs is not None:
                t = self.mul[coeffs[i], t]
            s = self.add[s, t]
        return s

    def proj_points(self, d):
        """Normalised representatives of PG(d-1, q): first nonzero coordinate = 1."""
        pts = []
        for v in itertools.product(range(self.q), repeat=d):
            nz = [c for c in v if c != self.zero]
            if nz and nz[0] == self.one:
                pts.append(v)
        return pts

    def rank(self, M):
        """Rank of a matrix with entries = element indices."""
        M = [list(r) for r in M]
        rows, cols = len(M), len(M[0]) if M else 0
        r = 0
        for c in range(cols):
            piv = next((i for i in range(r, rows) if M[i][c] != self.zero), None)
            if piv is None:
                continue
            M[r], M[piv] = M[piv], M[r]
            iv = self.inv[M[r][c]]
            M[r] = [self.mul[iv, x] for x in M[r]]
            for i in range(rows):
                if i != r and M[i][c] != self.zero:
                    f = self.neg[M[i][c]]
                    M[i] = [self.add[a, self.mul[f, b]] for a, b in zip(M[i], M[r])]
            r += 1
        return r
