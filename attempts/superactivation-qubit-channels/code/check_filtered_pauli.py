"""Exact checks for 2026-12-11-codex-scheduled.md. Python 3, standard library."""
from fractions import Fraction as F
from itertools import permutations
from math import prod


class Poly(dict):
    """Integer polynomials indexed by sorted tuples of variable names."""

    def __add__(self, other):
        if other == 0:
            return self
        result = self.copy()
        for key, value in other.items():
            result[key] = result.get(key, 0) + value
            if not result[key]:
                del result[key]
        return Poly(result)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            other = Poly({(): other})
        result = {}
        for k, v in self.items():
            for j, w in other.items():
                key = tuple(sorted(k + j))
                result[key] = result.get(key, 0) + v*w
        return Poly({k: v for k, v in result.items() if v})

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other


def var(name):
    return Poly({(name,): 1})


def mat(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def det(x):
    n = len(x)
    return sum((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
               * prod(x[i][p[i]] for i in range(n)) for p in permutations(range(n)))


def adj(x):
    return mat(len(x), lambda i, j: (-1)**(i+j)*det([
        [v for l, v in enumerate(row) if l != i] for k, row in enumerate(x) if k != j]))


def mul(x, y):
    return mat(len(x), lambda i, j: sum(v*y[k][j] for k, v in enumerate(x[i])))


def trace_a(x):
    return mat(2, lambda i, j: x[i][j]+x[2+i][2+j])


def reduce_a(x):
    t = trace_a(x)
    return mat(4, lambda i, j: (t[i % 2][j % 2] if i//2 == j//2 else Poly()) - x[i][j])


def check_normal():
    # Clear sqrt(det X) in H by writing sqrt(det X) H = sqrt(det X) R(X) + adj X.
    x = mat(4, lambda i, j: var(f"x{i}{j}"))
    a, b, d = reduce_a(x), adj(x), det(x)
    # Tr_A[R(H) H] must be scalar, separately at degrees 0 and 1 in sqrt(det X).
    def pair(u, v):
        return trace_a(mul(reduce_a(u), v))

    aa, ab, ba, bb = pair(a, a), pair(a, b), pair(b, a), pair(b, b)
    for t in [mat(2, lambda i, j: d*aa[i][j]+bb[i][j]),
              mat(2, lambda i, j: ab[i][j]+ba[i][j])]:
        assert t[0][0] and t[0][0] == t[1][1] and not t[0][1] and not t[1][0]


def check_score():
    # In the original four-letter basis, before the even/odd splitting.
    b, c, d = map(var, "bcd")
    a = b+c+d
    h = [a, b, c, d]
    C = mat(4, lambda i, j: h[i ^ j])
    q = [b*c, a*d, a*d, b*c]
    s, t = (a+d)*(b-c), (b+c)*(b+c)
    y = [s, t, (-1)*t, (-1)*s]
    L = mul(adj(C), mat(4, lambda i, j: y[i]*C[i][j]*q[j]))
    X = mat(4, lambda i, j: L[i][j]+L[j][i])
    assert all(not X[i][j] for i in range(4) for j in range(4) if i != j)
    assert not sum(X[i][i] for i in range(4)) and X[1][1]
    # Verify the boundary factorization for unconstrained amplitudes too.
    w = [var("a"), b, c, d]
    assert prod(sum(w)-2*v for v in w) == (
        sum(v*v for v in w)*sum(v*v for v in w) - 2*sum(v*v*v*v for v in w)
        + 8*prod(w))


def check_example():
    x, y, z, t = F(17, 20), F(1, 2), F(1, 2), F(71, 200)
    assert (1+z)**2-t*t > (x+y)**2 and (1-z)**2-t*t > (x-y)**2

    def extendible(s, u):
        assert s*s+u*u == 1
        i, j, k = u*x, u*y, z+s*t
        p = [(1+i+j+k)/4, (1+i-j-k)/4, (1-i+j-k)/4, (1-i-j+k)/4]
        assert min(p) > 0 and sum(p) == 1
        gap = sum(v*v for v in p)-F(1, 2)
        return gap <= 0 or gap*gap <= 16*prod(p)

    assert extendible(0, 1) and not extendible(F(7, 25), F(24, 25))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_normal()
    check_score()
    check_example()
    print("Normal, SLD score, boundary factorization and nonunital example passed.")
