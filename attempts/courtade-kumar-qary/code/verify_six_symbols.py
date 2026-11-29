"""Check the six-symbol two-coordinate comparison over its middle noise interval."""
from fractions import Fraction

from verify_fibers import verify


if __name__ == '__main__':
    verify(q=6, high_exponent=17, low_exponent=57, profile_count=43608,
           partition_count=2431, internal_edges=22, gaps=(Fraction(2, 9), Fraction(5, 21)))
