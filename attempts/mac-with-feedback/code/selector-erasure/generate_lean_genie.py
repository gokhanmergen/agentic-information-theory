"""Print the Lean certificate for the random selector's genie integrand.

Run from any directory. Lean verifies the logarithm bounds, every corner
inequality, and the covering by recursively splitting the unit square.
"""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil, floor

from verify_selector import LN2_HI, LN2_LO, log_series


def lean(x):
    x = Q(x)
    if x.denominator == 1:
        return f'({x.numerator})' if x.numerator < 0 else str(x.numerator)
    return f'({x.numerator} / {x.denominator})'

def scaling(p):
    e = 0
    q = p
    while q < 1:
        q *= 2
        e -= 1
    return e, q

precision = 10**8

@cache
def enclosure(p):
    e, q = scaling(p)
    low, high = log_series(q)
    lower = max(0, floor(precision * low / LN2_HI) - 2)
    upper = ceil(precision * high / LN2_LO) + 2
    return e, q, Q(lower, precision), Q(upper, precision)

def line_value(p, x):
    def upper_neg_log(q):
        e, _, lower, _ = enclosure(q)
        return -e - lower
    return x * upper_neg_log(p) + (1 - x) * upper_neg_log(1 - p)

d, h, w = Q(22847, 200000), Q(1954, 100000), Q(75199, 100000)
goal = Q(316, 1000)

lines = {}
leaves = []
splits = []

def certify(al, ah, bl, bh):
    am, bm = (al + ah) / 2, (bl + bh) / 2
    bias = (am, bm / 2, (1 - bm) / 2)
    def bound(a, b):
        private = (
            (1 - a) * (line_value(bias[1], b / 2) - b) +
            a * (line_value(bias[2], (1 - b) / 2) - (1 - b))
        )
        return d * (1 - a - b + 2 * a * b) + h * line_value(am, a) + w * private
    if max(bound(a, b) for a, b in product((al, ah), (bl, bh))) < goal:
        for p in bias:
            lines.setdefault(p, f'line{len(lines)}')
        name = f'leaf{len(leaves)}'
        leaves.append((name, (al, ah, bl, bh), bias))
        return name
    if ah - al >= bh - bl:
        args = 'first', certify(al, am, bl, bh), certify(am, ah, bl, bh)
    else:
        args = 'second', certify(al, ah, bl, bm), certify(al, ah, bm, bh)
    name = f'branch{len(splits)}'
    splits.append((name, (al, ah, bl, bh), args))
    return name

root = certify(Q(0), Q(1), Q(0), Q(1))
print('''import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorBounds
import InfoTheory.Solutions.MacWithFeedbackSupport.RationalLog

namespace InfoTheory.Solutions.MacWithFeedbackSupport

open Set

/-!
The dyadic rectangles certify the random selector's genie integrand at the weights
`(1954, 75199, 22847) / 100000`. Each entropy line comes from lower rational bounds
on two logarithms. The four comparisons per leaf are exact rational inequalities.
-/

private noncomputable def halfLine : EntropyUpper :=
  EntropyUpper.of_log_bounds (p := 1 / 2) (u := 1) (v := 1)
    (by norm_num [Set.mem_Ioo])
    (by rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]; simp [log2, Real.log_inv, (Real.log_pos one_lt_two).ne'])
    (by rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num]; simp [log2, Real.log_inv, (Real.log_pos one_lt_two).ne'])

private theorem neg_log2_le {x q lo hi u : ℝ} (e : ℤ)
    (hq : 1 ≤ q) (hx : x = (2 : ℝ) ^ e * q) (hlo₀ : 0 ≤ lo) (hhi₀ : 0 ≤ hi)
    (hlo : lo * 0.6931471808 ≤ logPartial 12 q)
    (hhi : logPartial 12 q + logTail 12 q ≤ hi * 0.6931471803)
    (hu : -(e + lo) ≤ u) : -log2 x ≤ u :=
  (neg_le_neg (log2_mem_bounds 12 e hq hx hlo₀ hhi₀ hlo hhi).1).trans hu

private abbrev GenieBox := SelectorRectangle (22847 / 200000) (1954 / 100000) 0
  (75199 / 100000) (316 / 1000)
''')

for p, name in lines.items():
    bounds = [enclosure(x) for x in (p, 1 - p)]
    print('private noncomputable def', name, ': EntropyUpper :=')
    u, v = map(lambda rec: -rec[0] - rec[2], bounds)
    print(f'  EntropyUpper.of_log_bounds (p := {lean(p)}) (u := {lean(u)}) (v := {lean(v)})')
    print('    (by norm_num [Set.mem_Ioo])')
    for e, q, lo, hi in bounds:
        print(f'    (neg_log2_le ({e}) (q := {lean(q)}) (lo := {lean(lo)}) (hi := {lean(hi)})')
        print('      (by norm_num) (by norm_num) (by norm_num) (by norm_num)')
        print('      (by norm_num [logPartial, Finset.sum_range_succ])')
        print('      (by norm_num [logPartial, logTail, Finset.sum_range_succ]) (by norm_num))')
    print()

for name, box, bias in leaves:
    a, b, bc = map(lines.__getitem__, bias)
    bound = f'⟨{a}, halfLine, halfLine, {b}, {bc}⟩'
    print(f'private theorem {name} : GenieBox', ' '.join(map(lean, box)), ':= by')
    print('  intro a b ha hb haBox hbBox')
    print(f'  apply (show SelectorUpper from {bound}).lt_of_corners')
    print('    (by norm_num) (by norm_num) (by norm_num) ha hb haBox hbBox')
    print(f'  all_goals norm_num [SelectorUpper.eval, EntropyUpper.eval, {a}, {b}, {bc},')
    print('    halfLine, EntropyUpper.of_log_bounds]')
    print()

for name, box, (direction, left, right) in splits:
    print(f'private theorem {name} : GenieBox', ' '.join(map(lean, box)), ':=')
    print(f'  SelectorRectangle.split_{direction} {left} {right}')
    print()

print(f'''/-- The rational pointwise inequality in the operational genie bound. -/
theorem genie_integrand_lt {{a b : ℝ}} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    selectorObjective (22847 / 200000) (1954 / 100000) 0 (75199 / 100000) a b < 316 / 1000 :=
  {root} a b ha hb ha hb

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.genie_integrand_lt
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{{decl}} depends on non-standard axiom {{ax}}"
'''.rstrip())
