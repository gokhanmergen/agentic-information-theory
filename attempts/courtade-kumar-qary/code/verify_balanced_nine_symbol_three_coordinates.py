"""Verify balanced nine-symbol quantizers in three coordinates."""
from fractions import Fraction

from verify_balanced_seven_symbol_three_coordinates import check_endpoints, prepare, verify_middle
from verify_unrestricted_eight_symbol_three_coordinates import coefficient_profiles
from verify_unrestricted_quinary_three_coordinates import pair_majorants


Q = 9


def profiles():
    size = Q**2
    tables = pair_majorants(Q)
    assert 3*Q**2*size*tables[-1] < 2**63
    (coefficients, denominators, indices), count = coefficient_profiles(
        size, *tables, q=Q, omit_slab=True
    )
    assert count == 781_893 and len(indices) == 68
    # The exact integer coefficients fit in binary64 before conversion.
    terms = [tuple(Fraction(int(value), int(denominator)) for value in row[1:])
             for row, denominator in zip(coefficients, denominators)]
    return [[terms[index] for index in row] for row in indices]


if __name__ == '__main__':
    rows = profiles()
    check_endpoints(rows, Q, variance_gap=Fraction(1400, 6561),
                    flux_floor=Fraction(37, 36), root_bound=Fraction(3))
    print(f'{len(rows)} coefficient profiles passed the endpoint checks.', flush=True)
    print(verify_middle(*prepare(rows, Q), q=Q), flush=True)
