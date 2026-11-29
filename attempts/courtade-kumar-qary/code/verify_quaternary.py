"""Check the quaternary two-coordinate comparison over its middle noise interval."""
from fractions import Fraction

from verify_fibers import verify


if __name__ == '__main__':
    verify(q=4, high_exponent=14, low_exponent=32, profile_count=178,
           partition_count=63, internal_edges=8, gaps=(Fraction(1, 4), Fraction(3, 10)))
