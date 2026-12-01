"""Verify the eight-symbol flat-pair contraction and quantizer entropy bound."""
from fractions import Fraction

from verify_six_symbol_flat_pair import check_middle, prepare
from verify_small_output_contraction import (
    ONE, add, log_range, mul, ratio, scale, sub, verify_capacity_ratio,
)


Q = 8
N = Q**3
CEILING = ratio(1997, 1000)
HIGH_EXPONENT = 8
LOW_EXPONENT = 56


def check_endpoints():
    high = Fraction(1, 2**HIGH_EXPONENT)
    assert 7*(1-2*high) > (1+7*high)*(27+99*high**2)/4
    low = Fraction(1, 2**LOW_EXPONENT)
    assert Fraction(1073, 1000)*(1-low) >= Fraction(1072, 1000)
    assert (1-low)**2 >= Fraction(999, 1000)
    log_two = log_range(scale(ONE, 2))
    assert log_two[0] > ratio(11, 16)[1] and log_two[1] < ratio(7, 10)[0]
    assert add(ONE, log_range(scale(ONE, 7)))[1] < scale(ONE, 3)[0]
    assert (Fraction(72, 1000)*LOW_EXPONENT*Fraction(11, 16)
            + Fraction(1072, 1000)*Fraction(299, 1000)) > 3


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
    verify_capacity_ratio(Q, ratio(1851, 1000))
    assert log_range(scale(ONE, Q))[0] > ratio(20794, 10000)[1]
    assert log_range(scale(ONE, Q-1))[1] < ratio(1946, 1000)[0]
    inverse_scalar = Fraction(1000, 1851)
    inverse_flat = Fraction(10000, 20794)
    assert Fraction(1997, 3000)*(inverse_scalar+2*inverse_flat) < 1
    assert Fraction(1946, 4000)*(2*inverse_scalar+2*inverse_flat) < 1


if __name__ == '__main__':
    check_endpoints()
    profiles = prepare(Q, ratio(27, 4), ratio(1073, 1000))
    assert len(profiles) == 12865
    print(f'{len(profiles):,} downsets passed the endpoint coefficient checks.', flush=True)
    count, depth = check_middle(profiles, Q, HIGH_EXPONENT, LOW_EXPONENT)
    print(f'{count} accepted intervals, depth {depth}.', flush=True)
    check_quantizer_bounds()
    sizes = candidate_sizes()
    assert sizes == tuple(range(9, 142))
    print('Above the cutoff, all eight labels are used and sizes lie in 9 through 141.', flush=True)
