"""Verify the two-coordinate comparison for nine symbols."""
from fractions import Fraction

from verify_eight_symbols import verify


if __name__ == '__main__':
    verify(q=9, profile_count=24565, internal_edges=58, gaps=(Fraction(14, 81), Fraction(8, 45)),
           high_exponent=19, low_exponent=33)
