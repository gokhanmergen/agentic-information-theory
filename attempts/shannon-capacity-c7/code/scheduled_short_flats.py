"""Additional exact classifications. SciPy proposes solutions, never certifies them."""

import numpy as np
from scipy.optimize import linprog

from scheduled_quotients import Q, dot, half, lower, representatives, twice_cos, upper


SCALE = 10**10


def enclose(holes, r, nonnegative):
    # Dual: min 1 + sum y, y >= 0, C^T y <= -1 (equality for ordinary theta).
    indices = [[dot(w, h) for h in holes] for w in half(r)]
    C = np.cos((2*np.pi/7)*np.array(indices))
    constraints = (C.T, -np.ones(len(holes)))
    if nonnegative:
        lp = linprog(np.ones(len(C)), *constraints)
        marginals = lp.ineqlin.marginals
    else:
        lp = linprog(np.ones(len(C)), A_eq=constraints[0], b_eq=constraints[1])
        marginals = lp.eqlin.marginals
    assert lp.success
    y = [max(0, round(float(v)*SCALE)) for v in lp.x]
    x = [round(-float(v)*SCALE) for v in marginals]
    if nonnegative:
        x = [max(0, v) for v in x]
    # Recheck the rounded vectors, including vanishing and signed entries.
    lo = [lower(twice_cos(k))/2 for k in range(7)]
    hi = [upper(twice_cos(k))/2 for k in range(7)]

    def interval(row, weights):
        totals = [0]*7
        for k, v in zip(row, weights):
            totals[k] += v
        a = sum(min(lo[k]*v, hi[k]*v) for k, v in enumerate(totals))
        b = sum(max(lo[k]*v, hi[k]*v) for k, v in enumerate(totals))
        return a, b

    divisor = max([SCALE]+[-interval(row, x)[0] for row in indices])
    lb = 1+Q(sum(x), divisor)
    assert lb > 0  # also checks the trivial frequency
    cost = sum(y)
    for col in zip(*indices):
        a, b = interval(col, y)
        # Each variable represents a pair of opposite holes, so |x_h| <= 2.
        cost += 2*max(0 if nonnegative else -SCALE-a, SCALE+b)
    ub = 1+Q(cost, SCALE)
    assert lb <= ub
    return lb, ub


if __name__ == '__main__':
    for r, m, expected in [(2, 3, (1, 2)), (3, 5, (47, 22))]:
        excluded, surviving = [], []
        target = 7**(8-m+r)
        for cols, holes in representatives(r, m):
            lo, hi = enclose(holes, r, True)
            if hi * Q('3.31766720740')**(13-m) < target:
                excluded.append(cols[r:])
            else:
                assert lo * Q('3.31766720739')**(13-m) > target
                surviving.append(cols[r:])
            if r == 2 and cols[-1] == (1, 3):
                a, b = enclose(holes, r, False)
                assert Q('4.996') < a <= b < Q('5.0')
        if r == 2:
            assert excluded == [((1, 3),)]
        assert (len(excluded), len(surviving)) == expected
        print('rank', r, 'excluded', len(excluded), 'surviving', len(surviving))
        for tail in surviving:
            print(' '.join(''.join(map(str, col)) for col in tail))
