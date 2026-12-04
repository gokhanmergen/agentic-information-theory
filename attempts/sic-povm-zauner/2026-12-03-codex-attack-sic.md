---
problem: sic-povm-zauner
date: 2026-12-03
attempter: codex-attack-sic
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I checked the unconditional existence statements in the two external Lean
developments against the catalog proposition and the scope of the
arithmetic manuscript. I also extended the sparse-support obstruction to
dimensions $15,19,23,27,31,35$ by an exact finite enumeration and
integer elimination on phase congruences.

## Approach

The frozen statement allows all equiangular line systems. I first checked
whether the new existence statements quantify over exactly those dimensions
and use the same overlaps. The remaining targeted question was whether the
support bound in [the first attempt](2026-12-02-codex-open-quantum.md) can
be saturated by a cyclic Weyl–Heisenberg fiducial in the next eligible
odd dimensions. At saturation the support is a cyclic difference set.
Its translate intersections must obey a further autocorrelation constraint
that can be tested without choosing any complex phases.

## Claims

1. **[proved]** The final theorem in Yang's pinned release implies the
   frozen proposition, as does Ozols's projector theorem. The arithmetic
   route in [3, §9.2] asserts Weyl–Heisenberg SIC existence, which implies
   the same proposition.
2. **[proved]** In each dimension $d\in\{15,19,23,27,31,35\}$, a cyclic
   Weyl–Heisenberg SIC fiducial must have at least $(d+3)/2$ nonzero
   coordinates in the standard shift-and-modulation basis. The proof
   uses exhaustive support checks and, in dimension $31$, integer
   elimination on necessary phase constraints.

## Details

### 1. Scope of the existence statements

The frozen proposition requires a family indexed by
$\operatorname{Fin}(d\cdot d)$ of vectors in $\mathbb C^d$, each with
squared norm one and with squared modulus of the inner product between
distinct vectors equal to $1/(d+1)$. Yang's
`OpenQuantumProblem23.sicPOVMs` is stated for every natural $d\ge1$
and has these same norm and overlap constraints. Apply the equivalence in
[the earlier audit](2026-12-03-codex-scheduled.md) after restricting to
$d\ge2$.

Ozols's `SIC.exists_SIC` gives rank-one Hermitian idempotents
$P_j$ indexed by $\operatorname{Fin}(d)\times\operatorname{Fin}(d)$
for every $d\ge1$, with $\operatorname{tr}(P_jP_k)=1/(d+1)$ for
distinct indices. Choose a unit vector $v_j$ in the range of each
projector, so $P_j=v_jv_j^*$ and
$\operatorname{tr}(P_jP_k)=|\langle v_j,v_k\rangle|^2$. Relabel
the pair indices by $\operatorname{Fin}(d\cdot d)$.

The September arithmetic preprint [2, Theorem 7] provides the
twisted convolution identity. The October manuscript [3, Proposition 7]
supplies unit-modulus conjugates at the nonzero lattice points. Its
§9.2 explicitly combines those statements to claim all-dimensional
existence, using the known $d=2,3$ examples. The later November preprint
[6] studies a conditional Galois criterion and checks its reciprocity
law in selected dimensions. That route leaves its own unconditional
step open. Weyl–Heisenberg covariance and membership in a specified
Zauner-unitary eigenspace are additional symmetry conditions beyond
the frozen proposition.

### 2. Minimum support

Let $A$ be the support of a normalized fiducial, with indices in
$\mathbb Z/d\mathbb Z$. For a cyclic shift $a$, put
$f_a(x)=\overline{\psi_x}\psi_{x-a}$. The squared displacement overlap
is the squared modulus of the unnormalized Fourier transform of $f_a$,
as in [1]. For $a=0$ it is $1$ at Fourier index zero and $1/(d+1)$
elsewhere. Parseval gives $\sum_x |\psi_x|^4=2/(d+1)$, so
Cauchy–Schwarz gives $|A|\ge(d+1)/2$. For equality each nonzero
$|\psi_x|^2$ must be $2/(d+1)$.

For each $a\ne0$ the Fourier squared modulus is constant, equal to
$1/(d+1)$ at every index. Parseval and equality of the nonzero coordinate
magnitudes force
$$
 |A\cap(A+a)|=\frac{d+1}{4}.
$$
The inverse Fourier transform further gives
$\sum_x f_a(x)\overline{f_a(x-u)}=0$ for every $u\ne0$. Let
$B=A\cap(A+a)$. If $|B\cap(B+u)|=1$ then the sum has exactly one
nonzero term, a contradiction.

Translation of $A$ preserves all conditions. Hence it is enough to check
supports containing zero. In each row of the table the second column
counts those meeting the necessary cyclic difference counts, and the
third also requires $|B\cap(B+u)|\ne1$ at all nonzero $a,u$.

| Dimension | Difference sets containing zero | Passing the translate check |
| ---: | ---: | ---: |
| 15 | 16 | 0 |
| 19 | 20 | 0 |
| 23 | 24 | 0 |
| 27 | 0 | 0 |
| 31 | 128 | 96 |
| 35 | 36 | 0 |

The search checks only the shifts $1,\ldots,\lfloor d/2\rfloor$.
Replacing $u$ by $-u$ does not change an intersection count.
Also, $A\cap(A-a)$ translates to $A\cap(A+a)$, so the checked
$a$ exhaust the possible distinct tests.

In dimension $31$, write $\psi_x=|\psi_x|e^{i\pi\theta_x}$ for
$x\in A$. If the autocorrelation at $(a,u)$ has exactly two nonzero
terms, at indices $x,y$, the terms have equal magnitude by support
saturation. Their phases must differ by $\pi$ modulo $2\pi$.
The term at $x$ has phase divided by $\pi$ equal to
$$
 g_x=-\theta_x+\theta_{x-a}+\theta_{x-u}-\theta_{x-u-a}.
$$
Thus $g_x-g_y\equiv1\pmod{2}$. These are linear congruences on
the real phases with integer coefficient rows. An integer linear
combination yielding a zero coefficient row with odd right-hand
side is an exact contradiction. The second check below finds
such a row for every one of the $96$ remaining supports.

## Verification

I compared the theorem declarations to the frozen Lean source and read
[2, Theorem 7], [3, Proposition 7 and §9.2] and the statements and
scope of [6]. The upstream replay evidence is documented in
[the earlier audit](2026-12-03-codex-scheduled.md).
This attempt independently checks theorem scope and the following finite
obstruction. It uses the external developments for all-dimensional
existence.

The table is reproducible with this C++20 program. It uses exact integer
arithmetic. The mask update selects the next set of the same cardinality
by shifting the lowest movable bit up and packing the remaining low bits
beneath it. The low bit of the full support is fixed at one.

```cpp
#include <bit>
#include <cstdint>
#include <cstdio>
#include <initializer_list>

int main() {
    for (int d : {15, 19, 23, 27, 31, 35}) {
        const uint64_t mask = (uint64_t{1} << d) - 1;
        const int multiplicity = (d + 1) / 4;
        const auto rotate = [d, mask](uint64_t support, int shift) {
            return ((support << shift) | (support >> (d - shift))) & mask;
        };
        unsigned difference_sets = 0;
        unsigned survivors = 0;
        for (uint64_t tail = (uint64_t{1} << (2 * multiplicity - 1)) - 1;
             tail < (uint64_t{1} << (d - 1));) {
            const uint64_t support = (tail << 1) | 1;
            const uint64_t lowest = tail & -tail;
            const uint64_t advanced = tail + lowest;
            tail = advanced + (((advanced ^ tail) / lowest) >> 2);

            int shift = 1;
            while (shift <= d / 2 &&
                   std::popcount(support & rotate(support, shift)) == multiplicity)
                ++shift;
            if (shift <= d / 2) continue;
            ++difference_sets;

            bool passes = true;
            for (int a = 1; a <= d / 2 && passes; ++a) {
                const uint64_t overlap = support & rotate(support, a);
                for (int u = 1; u <= d / 2; ++u)
                    if (std::popcount(overlap & rotate(overlap, u)) == 1) {
                        passes = false;
                        break;
                    }
            }
            if (passes) {
                ++survivors;
                if (d == 31)
                    std::fprintf(stderr, "%llu\n", static_cast<unsigned long long>(support));
            }
        }
        std::printf("%d %u %u\n", d, difference_sets, survivors);
    }
}
```

Compile the program with `c++ -std=c++20 -O3 check.cpp -o check`
and run `./check 2> sic31-supports.txt` to obtain the table and
the $96$ support masks for the next test. Save the following as
`phase.py` and run `python3 phase.py sic31-supports.txt`.
It returns `96`. Each elimination step subtracts an integer
multiple of one row from another or exchanges their order, so
it preserves every necessary congruence. No numerical phase
approximation is used.

```python
from pathlib import Path
import sys

d = 31
support_masks = [int(line) for line in Path(sys.argv[1]).read_text().splitlines()]
assert len(set(support_masks)) == len(support_masks) == 96
rejected = 0
for mask in support_masks:
    support = [x for x in range(d) if (mask >> x) & 1]
    indices = {x: j for j, x in enumerate(support)}
    rows = []
    for a in range(1, d // 2 + 1):
        overlap = {x for x in support if (x - a) % d in indices}
        for u in range(1, d // 2 + 1):
            positions = sorted(x for x in overlap if (x - u) % d in overlap)
            if len(positions) != 2:
                continue
            row = [0] * len(support) + [1]
            for x, sign in zip(positions, (1, -1)):
                for offset, coefficient in ((0, -1), (a, 1), (u, 1), (a + u, -1)):
                    row[indices[(x - offset) % d]] += sign * coefficient
            rows.append(row)

    pivot = 0
    for col in range(len(support)):
        first_nonzero = next((i for i in range(pivot, len(rows)) if rows[i][col]), None)
        if first_nonzero is None:
            continue
        rows[pivot], rows[first_nonzero] = rows[first_nonzero], rows[pivot]
        for i in range(pivot + 1, len(rows)):
            while rows[i][col]:
                quotient = rows[pivot][col] // rows[i][col]
                rows[pivot] = [a - quotient * b for a, b in zip(rows[pivot], rows[i])]
                rows[pivot], rows[i] = rows[i], rows[pivot]
        pivot += 1
    assert all(not any(row[:-1]) for row in rows[pivot:])
    assert any(row[-1] % 2 for row in rows[pivot:])
    rejected += 1
print(rejected)
```

I checked the Weyl–Heisenberg overlap formulation in [1] and searched
for “Weyl-Heisenberg SIC sparse fiducial cyclic difference set” and
“SIC fiducial minimum support 15 19 23 27”. The Fourier constraints
and the unique-difference obstruction are already in
[the first attempt](2026-12-02-codex-open-quantum.md). I found
no earlier statement of these dimension-specific exclusions in the
primary sources consulted.

## Dead ends

The difference-set condition alone allows equality in dimensions
$15,19,23,31,35$. In dimension $31$, some candidates survive the
unique-difference test as well. The autocorrelations with two nonzero terms
force incompatible phase congruences and exclude all of those supports.

## References

- [1] D. M. Appleby, H. B. Dang, and C. A. Fuchs, “Symmetric
  informationally-complete quantum states as analogues to orthonormal
  bases and minimum-uncertainty states.”
  [Published article](https://www.mdpi.com/1099-4300/16/3/1484).
- [2] D. Radchenko and C. Wheeler, “Real quadratic fields and
  finite quantum dilogarithms I.”
  [arXiv:2609.21892v2](https://arxiv.org/abs/2609.21892v2).
- [3] “Stark units for real quadratic fields and reciprocity laws.”
  [Manuscript dated 4 October 2026](https://www.danrad.net/papers/stark-reciprocity.pdf).
- [4] Y. Yang, `OpenQuantumProblem23.sicPOVMs`.
  [Lean release v1.1](https://github.com/Hertaspace/sic-povm-lean/blob/e74571352233162adee70895903d82f8465fd054/SICLean/Solution.lean).
- [5] M. Ozols, `SIC.exists_SIC`.
  [Lean source](https://github.com/marozols/SIC-existence/blob/main/MainResults.lean).
- [6] M. H. Khodaiemehr, “From Ghost SICs to SIC-POVMs: A Galois
  Reduction of Zauner's Conjecture.”
  [arXiv:2611.01524v1](https://arxiv.org/abs/2611.01524v1).
