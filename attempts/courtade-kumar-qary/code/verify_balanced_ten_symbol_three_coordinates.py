"""Verify balanced ten-symbol quantizers in three coordinates."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import cache

from verify_balanced_seven_symbol_three_coordinates import check_endpoints, prepare, verify_middle
from verify_unrestricted_eight_symbol_three_coordinates import coefficient_profiles
from verify_unrestricted_quinary_three_coordinates import pair_majorants


Q = 10
SLAB = Q**2
PREFIX_SCALE = 1 << 18
LOW_EXPONENT = 18


@cache
def slice_tables():
    tables = pair_majorants(Q, rounded_scale=PREFIX_SCALE)
    assert 3*Q**2*SLAB*tables[-1] < 2**63
    return tables


def profiles_for_largest(largest):
    packed, count = coefficient_profiles(
        SLAB, *slice_tables(), q=Q, omit_slab=True,
        largest_slice=largest, prefix_scale=PREFIX_SCALE,
    )
    if not count:
        return 0, []
    coefficients, denominators, indices = packed
    terms = [tuple(Fraction(int(value), int(denominator)) for value in row[1:])
             for row, denominator in zip(coefficients, denominators)]
    return count, [[terms[index] for index in row] for row in indices]


def profiles():
    with ProcessPoolExecutor(max_workers=4) as pool:
        completed = list(pool.map(profiles_for_largest, range(Q, SLAB)))
    count = sum(n for n, _ in completed)
    rows = [row for _, group in completed for row in group]
    assert count == 5_921_636 and len(rows) == 86
    return rows


if __name__ == '__main__':
    rows = profiles()
    check_endpoints(rows, Q, variance_gap=Fraction(121, 625), flux_floor=Fraction(46, 45),
                    root_bound=Fraction(16, 5), low_exponent=LOW_EXPONENT)
    print(f'{len(rows)} coefficient profiles passed the endpoint checks.', flush=True)
    print(verify_middle(*prepare(rows, Q), q=Q, low_exponent=LOW_EXPONENT), flush=True)
