"""Verify the two-coordinate comparison for ten symbols."""
from fractions import Fraction

from verify_eight_symbols import verify


if __name__ == '__main__':
    verify(q=10, profile_count=92889, internal_edges=74, gaps=(Fraction(4, 25), Fraction(9, 55)),
           high_exponent=20, low_exponent=36)
