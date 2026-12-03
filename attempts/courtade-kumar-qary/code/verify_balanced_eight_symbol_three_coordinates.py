"""Verify balanced eight-symbol quantizers in three coordinates."""
from fractions import Fraction

from verify_balanced_seven_symbol_three_coordinates import (
    check_endpoints, prepare, profiles, verify_middle,
)


if __name__ == '__main__':
    q = 8
    groups = profiles(q, expected_tuples=105351, expected_groups=52)
    check_endpoints(groups, q, variance_gap=Fraction(243, 1024),
                    flux_floor=Fraction(29, 28), root_bound=Fraction(11, 4))
    print(f'{len(groups)} coefficient profiles passed the endpoint checks.', flush=True)
    print(verify_middle(*prepare(groups, q), q=q), flush=True)
