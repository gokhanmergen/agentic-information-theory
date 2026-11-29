"""Check the five-symbol two-coordinate comparison over its middle noise interval."""
from fractions import Fraction

from verify_fibers import verify


if __name__ == '__main__':
    verify(q=5, high_exponent=15, low_exponent=39, profile_count=2153,
           partition_count=376, internal_edges=14, gaps=(Fraction(6, 25), Fraction(4, 15)))
