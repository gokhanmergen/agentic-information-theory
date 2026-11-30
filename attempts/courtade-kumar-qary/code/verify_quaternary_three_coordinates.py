"""Exact four-symbol three-coordinate certificate."""
from fractions import Fraction

from verify_ternary_three_coordinates import verify


if __name__ == '__main__':
    verify(q=4, sets=232847, profiles=40233, edges=86,
           gaps=(Fraction(13, 128), Fraction(9, 85)), patterns_count=2279, high=17, low=32)
