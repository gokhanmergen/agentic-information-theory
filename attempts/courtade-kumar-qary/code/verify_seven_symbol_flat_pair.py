"""Verify the seven-symbol flat-pair contraction and quantizer entropy bound."""
from fractions import Fraction

from verify_six_symbol_flat_pair import check_middle, prepare
from verify_small_output_contraction import (
    ONE, SCALE, add, divide, log_range, mul, ratio, scale, sub, verify_capacity_ratio,
)


Q = 7
N = Q**3
CEILING = ratio(233, 125)
HIGH_EXPONENT = 8
LOW_EXPONENT = 46


def check_endpoints():
    high = Fraction(1, 2**HIGH_EXPONENT)
    assert 6*(1-2*high) > (1+6*high)*(23+73*high**2)/4
    low = Fraction(1, 2**LOW_EXPONENT)
    assert Fraction(1081, 1000)*(1-low) >= Fraction(27, 25)
    assert (1-low)**2 >= Fraction(999, 1000)
    log_two = log_range(scale(ONE, 2))
    assert log_two[0] > ratio(11, 16)[1] and log_two[1] < ratio(7, 10)[0]
    assert add(ONE, log_range(scale(ONE, 6)))[1] < ratio(14, 5)[0]
    assert (Fraction(2, 25)*LOW_EXPONENT*Fraction(11, 16)
            + Fraction(27, 25)*Fraction(299, 1000)) > Fraction(14, 5)


def candidate_sizes():
    """A size outside this set forces entropy at most the cutoff."""
    log_n = log_range(scale(ONE, N))
    log_other = log_range(scale(ONE, Q-1))
    sizes = []
    for size in range(1, N):
        a, b = ratio(size, N), ratio(N-size, N)
        la = sub(log_n, log_range(scale(ONE, size)))
        lb = add(sub(log_n, log_range(scale(ONE, N-size))), log_other)
        entropy = add(mul(a, la), mul(b, lb))
        if entropy[1] > CEILING[0]:
            sizes.append(size)
    return tuple(sizes)


def check_quantizer_bounds():
    verify_capacity_ratio(Q, ratio(1721, 1000))
    log_seven_lower = Fraction(19459, 10000)
    assert log_range(scale(ONE, Q))[0] > ratio(19459, 10000)[1]
    assert log_range(scale(ONE, 6))[1] < ratio(224, 125)[0]
    inverse_scalar = Fraction(1000, 1721)
    inverse_flat = 1/log_seven_lower
    assert Fraction(233, 375)*(inverse_scalar+2*inverse_flat) < 1
    assert Fraction(224, 625)*(3*inverse_scalar+2*inverse_flat) < 1


if __name__ == '__main__':
    check_endpoints()
    profiles = prepare(Q, ratio(23, 4), ratio(1081, 1000))
    assert len(profiles) == 3427
    print(f'{len(profiles):,} downsets passed the endpoint coefficient checks.', flush=True)
    count, depth = check_middle(profiles, Q, HIGH_EXPONENT, LOW_EXPONENT)
    print(f'{count} accepted intervals, depth {depth}.', flush=True)
    check_quantizer_bounds()
    sizes = candidate_sizes()
    assert sizes == tuple(range(9,104))
    print('All output-size patterns above the entropy cutoff use sizes 9 through 103.')
