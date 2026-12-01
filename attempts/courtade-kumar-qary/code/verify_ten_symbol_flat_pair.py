"""Verify the ten-symbol flat-pair contraction and quantizer entropy bound."""
from fractions import Fraction

from verify_flat_pair_batched import check_middle_batch
from verify_six_symbol_flat_pair import prepare
from verify_small_output_contraction import (
    ONE, SCALE, add, log_range, mul, ratio, scale, sub, verify_capacity_ratio,
)


Q = 10
N = Q**3
CEILING = ratio(2218, 1000)
HIGH_EXPONENT = 9
LOW_EXPONENT = 64


def check_endpoints():
    high = Fraction(1, 2**HIGH_EXPONENT)
    assert 9*(1-2*high) > (1+9*high)*(35+163*high**2)/4


def check_low_endpoints(profiles):
    stay = 1-Fraction(1,2**LOW_EXPONENT)
    log_q = log_range(scale(ONE,Q))
    log_two = Fraction(log_range(scale(ONE,2))[0],SCALE)
    log_errors = Fraction(log_range(scale(ONE,Q-1))[1],SCALE)
    w_log_w = {}
    for d in range(1,2*(Q-1)+1):
        w = ratio(d,Q-1)
        w_log_w[d] = mul(w,log_range(w))[1]
    for profile, log_size in profiles:
        k = next(iter(profile))[0]
        flux = Fraction(sum(d*count for (_,d,z),count in profile.items() if d and not z),
                        k*(Q-1))
        log_flux = Fraction(sum(w_log_w[d]*count
                                for (_,d,z),count in profile.items() if d and not z),
                            k*SCALE)
        t_upper = Fraction(log_size[1],log_q[0])
        coefficient = stay*flux-t_upper
        assert coefficient>0
        margin = (coefficient*LOW_EXPONENT*log_two + stay**3*flux
                  -max(log_flux,stay*log_flux)-t_upper*(1+log_errors))
        assert margin>0, (k,float(margin))
    print("All weighted low-noise comparisons passed.", flush=True)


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
    verify_capacity_ratio(Q, ratio(2068, 1000))
    assert log_range(scale(ONE, Q))[0] > ratio(23025, 10000)[1]
    assert log_range(scale(ONE, Q-1))[1] < ratio(21973, 10000)[0]
    inverse_scalar = Fraction(1000, 2068)
    inverse_flat = Fraction(10000, 23025)
    assert Fraction(2218, 3000)*(inverse_scalar+2*inverse_flat) < 1
    assert Fraction(21973, 30000)*(inverse_scalar+2*inverse_flat) < 1


if __name__ == '__main__':
    check_endpoints()
    profiles = prepare(Q, ratio(35, 4), ratio(1062, 1000))
    assert len(profiles) == 184751
    print(f'{len(profiles):,} downsets passed the endpoint coefficient checks.', flush=True)
    check_low_endpoints(profiles)
    count, depth = check_middle_batch(profiles, Q, HIGH_EXPONENT, LOW_EXPONENT)
    print(f'{count} accepted intervals, depth {depth}.', flush=True)
    check_quantizer_bounds()
    sizes = candidate_sizes()
    assert sizes == tuple(range(6, 243))
    print('Above the cutoff, all ten labels are used and sizes lie in 6 through 242.', flush=True)
