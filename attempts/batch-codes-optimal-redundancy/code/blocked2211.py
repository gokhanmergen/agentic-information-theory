"""Enumerate 'fully blocked' 2+2+1+1 requests in C(p,5): P=(0,0) doubled, Q doubled, R, S single,
with the five directions PQ,PR,PS,QR,QS equal to the five stored classes (in some order).
Usage: python blocked2211.py p"""
import itertools
DIRS = [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3)]


def blocked(p):
    inv = lambda a: pow(a % p, p - 2, p)
    out = []
    for perm in itertools.permutations(range(5)):
        dPQ, dPR, dPS, dQR, dQS = [DIRS[i] for i in perm]
        Q = dPQ  # use a dilation to put Q at the direction vector itself

        def solve(dPX, dQX):
            # X = r*dPX with X - Q = u*dQX, i.e. r*dPX - u*dQX = Q
            a, b, c, d = dPX[0], -dQX[0], dPX[1], -dQX[1]
            det = (a * d - b * c) % p
            if det == 0:
                return None
            r = (Q[0] * d - b * Q[1]) * inv(det) % p
            return ((r * dPX[0]) % p, (r * dPX[1]) % p)
        R = solve(dPR, dQR)
        S = solve(dPS, dQS)
        if R is None or S is None:
            continue
        pts = [(0, 0), Q, R, S]
        if len(set(pts)) < 4:
            continue
        out.append((perm, (0, 0), Q, R, S))
    return out


if __name__ == "__main__":
    import sys
    for x in blocked(int(sys.argv[1])):
        print(x)
