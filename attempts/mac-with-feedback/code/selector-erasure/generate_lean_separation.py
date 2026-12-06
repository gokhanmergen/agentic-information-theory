#!/usr/bin/env python3
"""Print the data for the Lean two-use support certificate.

The four witness rows are rounded from two_use_witnesses.json. The integer
calculations below search for rectangle covers. Lean independently checks the
rows, logarithm enclosures, corner comparisons, and the coverage.
"""
from functools import cache
from itertools import product
import json
from pathlib import Path


SCALE = 1 << 40
GRID = 4096
DEN = 4096
MARGIN = (SCALE + 1999) // 2000
PIECES = [(0, 45, 20), (45, 52, 24), (52, 57, 27), (57, 60, 29)]
STRATEGIES = list(product(range(2), repeat=3))
OUTPUTS = list(product(range(2), repeat=2))


def ln_lower(p, q):
    return sum(
        2 * SCALE * (p - q) ** n // ((p + q) ** n * n)
        for n in range(1, 26, 2)
    )


LN2 = ln_lower(2, 1)


@cache
def log2_bounds(p, q):
    assert 0 < p <= q
    k = q.bit_length() - p.bit_length()
    a = p << k
    if a < q:
        k += 1
        a *= 2
    assert q <= a <= 2 * q
    lower = ln_lower(a, q)
    return (
        SCALE * lower // (LN2 + 14) - k * SCALE,
        SCALE * (lower + 14) // LN2 + 1 - k * SCALE,
    )


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def sub(x, y):
    return x[0] - y[1], x[1] - y[0]


def scale(x, n, d):
    return x[0] * n // d, -((-x[1] * n) // d)


def total(values):
    ans = (0, 0)
    for x in values:
        ans = add(ans, x)
    return ans


def entropy(counts, den):
    terms = []
    assert sum(counts) == den
    for n in counts:
        if n:
            lo, hi = log2_bounds(n, den)
            terms.append(scale((-hi, -lo), n, den))
    return total(terms)


TABLE = [
    [
        [
            (int(a[0] == y0) + int(b[0] == y0))
            * (int(a[1 + y0] == y1) + int(b[1 + y0] == y1))
            for y0, y1 in OUTPUTS
        ]
        for b in STRATEGIES
    ]
    for a in STRATEGIES
]


def round_row(row, den):
    scaled = [x * DEN for x in row]
    nums = [x // den for x in scaled]
    missing = DEN - sum(nums)
    order = sorted(range(len(nums)), key=lambda i: scaled[i] % den, reverse=True)
    for i in order[:missing]:
        nums[i] += 1
    return nums


def witness_intervals(aux, first, second):
    h1 = h2 = rows = (0, 0)
    mixed = [0] * 4
    for w, p, q in zip(aux, first, second):
        h1 = add(h1, scale(total(
            scale(entropy([sum(p[a] * TABLE[a][b][z] for a in range(8)) for z in range(4)],
                          DEN * 4), q[b], DEN)
            for b in range(8)
        ), w, DEN))
        h2 = add(h2, scale(total(
            scale(entropy([sum(q[b] * TABLE[a][b][z] for b in range(8)) for z in range(4)],
                          DEN * 4), p[a], DEN)
            for a in range(8)
        ), w, DEN))
        rows = add(rows, scale(total(
            scale(total(scale(entropy(TABLE[a][b], 4), q[b], DEN) for b in range(8)),
                  p[a], DEN)
            for a in range(8)
        ), w, DEN))
        for a, b, z in product(range(8), range(8), range(4)):
            mixed[z] += w * p[a] * q[b] * TABLE[a][b][z]
    private = sub(scale(add(h1, h2), 1, 2), rows)
    joint = scale(sub(entropy(mixed, DEN**3 * 4), rows), 1, 2)
    return private, joint


@cache
def cross_coefficients(center):
    den = 2 * GRID
    return -log2_bounds(center, den)[0], -log2_bounds(den - center, den)[0]


def tangent_numerator(center, n):
    u, v = cross_coefficients(center)
    return n * u + (2 * GRID - n) * v - 2 * n * SCALE


def corner_numerator(am, bm, weight, a, b):
    equal = GRID**2 - GRID * a - GRID * b + 2 * a * b
    return weight * (2 * SCALE * equal) + (100 - weight) * (
        (GRID - b) * tangent_numerator(am, a)
        + b * tangent_numerator(GRID - am, GRID - a)
        + (GRID - a) * tangent_numerator(bm, b)
        + a * tangent_numerator(GRID - bm, GRID - b)
    )


def cover(weight, bound, a0=0, a1=GRID, b0=0, b1=GRID):
    am, bm = (a0 + a1) // 2, (b0 + b1) // 2
    assert 0 < am < GRID and 0 < bm < GRID
    limit = bound * 200 * GRID**2
    if all(corner_numerator(am, bm, weight, a, b) < limit
           for a, b in product((a0, a1), (b0, b1))):
        return ".leaf"
    assert max(a1 - a0, b1 - b0) > 1
    if a1 - a0 >= b1 - b0:
        pieces = cover(weight, bound, a0, am, b0, b1), cover(weight, bound, am, a1, b0, b1)
        return (".cutFirst", *pieces)
    pieces = cover(weight, bound, a0, a1, b0, bm), cover(weight, bound, a0, a1, bm, b1)
    return (".cutSecond", *pieces)


def print_tree(tree, indent):
    if isinstance(tree, str):
        print(" " * indent + tree)
        return
    name, first, second = tree
    print(" " * indent + "(" + name)
    print_tree(first, indent + 2)
    print_tree(second, indent + 2)
    print(" " * indent + ")")


def vec(row):
    return "![" + ", ".join(map(str, row)) + "]"


def print_matrix(rows):
    print("    ![")
    for i, row in enumerate(rows):
        print("      " + vec(row) + ("," if i < len(rows) - 1 else ""))
    print("    ]")


def main():
    source = json.loads(Path(__file__).with_name("two_use_witnesses.json").read_text())
    den = source["denominator"]
    print("""import InfoTheory.Solutions.MacWithFeedbackSupport.SelectorSeparation
import Mathlib.Data.Fin.VecNotation

namespace InfoTheory.Solutions.MacWithFeedbackSupport

/-! Four witnesses and their endpoint rectangle covers, generated by
`attempts/mac-with-feedback/code/selector-erasure/generate_lean_separation.py`. -/
""")
    for i, (left, right, j) in enumerate(PIECES):
        src = source["witnesses"][j]
        aux = round_row(src["aux"], den)
        first = [round_row(row, den) for row in src["first"]]
        second = [round_row(row, den) for row in src["second"]]
        private, joint = witness_intervals(aux, first, second)
        print(f"private def piece{i} : SelectorSeparationPiece where")
        print(f"  left := {left}")
        print(f"  right := {right}")
        print("  witness := {")
        print("    auxiliary := " + vec(aux))
        print("    first :=")
        print_matrix(first)
        print("    second :=")
        print_matrix(second)
        print("  }")
        for label, w in (("leftCover", left), ("rightCover", right)):
            bound = add(scale(private, 100 - w, 100), scale(joint, w, 100))[0] - MARGIN
            print("  " + label + " :=")
            print_tree(cover(w, bound), 4)
        print()
    print("""set_option maxHeartbeats 0 in
private theorem piece0_checked : piece0.check = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem piece1_checked : piece1.check = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem piece2_checked : piece2.check = true := by decide +kernel
set_option maxHeartbeats 0 in
private theorem piece3_checked : piece3.check = true := by decide +kernel

/-- Uniform strict separation of the one-use product-law objective by four
two-use witness lines on the full interval of support weights. -/
theorem uniform_selector_separation {w : ℝ} (hw : w ∈ Set.Icc 0 (3 / 5)) :
    ∃ s : SelectorWitness, ∃ hs : s.Valid,
      ∀ a b, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 →
        selectorObjective w 0 (1 - w) (1 - w) a b + 1 / 2000 <
          weightedInformation w (s.scorePair hs) := by
  have h₀ := piece0.sound piece0_checked
  have h₁ := piece1.sound piece1_checked
  have h₂ := piece2.sound piece2_checked
  have h₃ := piece3.sound piece3_checked
  by_cases h45 : w ≤ 45 / 100
  · exact h₀ w ⟨by change (0 : ℝ) / 100 ≤ w; simpa using hw.1, h45⟩
  · by_cases h52 : w ≤ 52 / 100
    · exact h₁ w ⟨le_of_not_ge h45, h52⟩
    · by_cases h57 : w ≤ 57 / 100
      · exact h₂ w ⟨le_of_not_ge h52, h57⟩
      · exact h₃ w ⟨le_of_not_ge h57, by change w ≤ (60 : ℝ) / 100; linarith [hw.2]⟩

end InfoTheory.Solutions.MacWithFeedbackSupport

open Lean Elab Command in
run_cmd do
  let decl := ``InfoTheory.Solutions.MacWithFeedbackSupport.uniform_selector_separation
  for ax in ← collectAxioms decl do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError m!"{decl} depends on non-standard axiom {ax}" """ .rstrip())


if __name__ == "__main__":
    main()
