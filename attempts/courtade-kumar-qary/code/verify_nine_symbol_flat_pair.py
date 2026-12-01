"""Verify the nine-symbol flat-pair contraction and quantizer entropy bound."""
from fractions import Fraction

from verify_six_symbol_flat_pair import check_middle, prepare
from verify_small_output_contraction import (
    ONE, add, log_range, mul, ratio, scale, sub, verify_capacity_ratio,
)


Q = 9
N = Q**3
CEILING = ratio(2113, 1000)
HIGH_EXPONENT = 9
LOW_EXPONENT = 64


def check_endpoints():
    high = Fraction(1, 2**HIGH_EXPONENT)
    assert 8*(1-2*high) > (1+8*high)*(31+129*high**2)/4
    low = Fraction(1, 2**LOW_EXPONENT)
    assert Fraction(1067, 1000)*(1-low) >= Fraction(1066, 1000)
    assert (1-low)**2 >= Fraction(999, 1000)
    log_two = log_range(scale(ONE, 2))
    assert log_two[0] > ratio(11, 16)[1] and log_two[1] < ratio(7, 10)[0]
    assert add(ONE, log_range(scale(ONE, 8)))[1] < ratio(308, 100)[0]
    assert (Fraction(66, 1000)*LOW_EXPONENT*Fraction(11, 16)
            + Fraction(1066, 1000)*Fraction(299, 1000)) > Fraction(308, 100)


def candidate_sizes():
    log_n = log_range(scale(ONE, N))
    log_other = log_range(scale(ONE, Q-1))
    sizes = []
    for size in range(1, N):
        a, b = ratio(size, N), ratio(N-size, N)
        la = sub(log_n, log_range(scale(ONE, size)))
        lb = add(sub(log_n, log_range(scale(ONE, N-size))), log_other)
        if add(mul(a, la), mul(b, lb))[1] > CEILING[0]:
            sizes.append(size)
    return tuple(sizes)


def check_quantizer_bounds():
    verify_capacity_ratio(Q, ratio(1965, 1000))
    assert log_range(scale(ONE, Q))[0] > ratio(21972, 10000)[1]
    assert log_range(scale(ONE, Q-1))[1] < ratio(2080, 1000)[0]
    inverse_scalar = Fraction(1000, 1965)
    inverse_flat = Fraction(10000, 21972)
    assert Fraction(2113, 3000)*(inverse_scalar+2*inverse_flat) < 1
    assert Fraction(2080, 3000)*(inverse_scalar+2*inverse_flat) < 1


if __name__ == '__main__':
    check_endpoints()
    profiles = prepare(Q, ratio(31, 4), ratio(1067, 1000))
    assert len(profiles) == 48615
    print(f'{len(profiles):,} downsets passed the endpoint coefficient checks.', flush=True)
    count, depth = check_middle(profiles, Q, HIGH_EXPONENT, LOW_EXPONENT)
    print(f'{count} accepted intervals, depth {depth}.', flush=True)
    check_quantizer_bounds()
    sizes = candidate_sizes()
    assert sizes == tuple(range(7, 189))
    print('Above the cutoff, all nine labels are used and sizes lie in 7 through 188.', flush=True)
