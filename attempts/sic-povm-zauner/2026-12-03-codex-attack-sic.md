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
dimensions $15,19,23,27,35$ by an exact finite enumeration.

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
2. **[proved]** In each dimension $d\in\{15,19,23,27,35\}$, a cyclic
   Weyl–Heisenberg SIC fiducial must have at least $(d+3)/2$ nonzero
   coordinates in the standard shift-and-modulation basis. The proof
   uses exhaustive integer checks of the finite support patterns.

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
            if (passes) ++survivors;
        }
        std::printf("%d %u %u\n", d, difference_sets, survivors);
    }
}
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
unique-difference test as well. Their translate autocorrelations
have several possibly cancelling terms, and this check leaves
their phase feasibility unresolved.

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
