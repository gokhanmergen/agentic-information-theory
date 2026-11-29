"""Verify the two-coordinate comparison for eleven symbols."""
from fractions import Fraction

from verify_eight_symbols import verify


if __name__ == '__main__':
    verify(q=11, profile_count=353739, internal_edges=92,
           gaps=(Fraction(18, 121), Fraction(5, 33)),
           high_exponent=20, low_exponent=40)
