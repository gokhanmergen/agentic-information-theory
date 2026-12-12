"""Two-demand Shannon LP screen. Run with Python 3, numpy and scipy."""
from itertools import permutations
from pathlib import Path
import sys
import gc

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'man-corner-lp'))
import caching_lp as lp


def representatives():
    # A permutation acts on users by s and file names by f.
    # The first demand has pattern 112345.
    first = (1, 1, 2, 3, 4, 5)
    group = [(s+p, (0, 1)+p+q) for s in ((0, 1), (1, 0))
             for p in permutations(range(2, 6)) for q in permutations(range(6, 9))]
    assert all(first[s[i]] == f[first[i]] for s, f in group for i in range(6))
    pool = {d for x in range(1, 6) for y in (x, 6, 7, 8)
            for d in permutations((x, 6, 7, 8, y, y))}
    assert len(pool) == 2400
    def image(d, s, f):
        out = [None]*6
        for i in range(6):
            out[s[i]] = f[d[i]]
        return tuple(out)
    result = []
    while pool:
        d = min(pool)
        orbit = {image(d, s, f) for s, f in group}
        assert orbit <= pool
        result.append((''.join(map(str, d)), len(orbit)))
        pool -= orbit
    assert len(result) == 26
    return sorted(result, key=lambda pair: (pair[1], pair[0]))


def run(d):
    demands = [tuple(int(x)-1 for x in s) for s in ('112345', d)]
    model = lp.CachingLP(8, 6, demands)
    value, res = model.solve(8/3)
    assert res.success, res.message
    return model.m, len(model.ineq_ids), value


if __name__ == '__main__':
    # Use the interior point solver instead of default dual simplex.
    base = lp.linprog
    def ipm(*args, **kwargs):
        kwargs['method'] = 'highs-ipm'
        return base(*args, **kwargs)
    lp.linprog = ipm
    print('second,orbit,classes,rows,minimum', flush=True)
    for demand, size in representatives():
        if len(sys.argv) == 1 or demand in sys.argv[1:]:
            print(demand, size, *run(demand), sep=',', flush=True)
            gc.collect()
