---
problem: graph-entropy-subadditivity
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

Körner's edge-union inequality fails on 125 vertices under the uniform law.
A fitting matrix of rank eleven over $\mathbb F_{16}$ upper-bounds the Shannon
capacity of the pentagon OR cube by $11<5\sqrt5$. The two projection graphs
from the earlier pentagon test then violate subadditivity by at least
$\log_2(5\sqrt5/11)$ bits per letter.

## Approach

I took the disproof direction for the explicit instance in
`2026-12-01-claude-opus-5-5-c5-or-power.md`, Claim 2.
The earlier rank tests treat several prime fields and, separately,
characteristic five. I allowed arbitrary Fourier support in a splitting
field of characteristic two. The support found by exact arithmetic gives
a formula with a short proof. The calculation below proves the result
directly for the typical-set chromatic rate in the frozen statement.

## Claims

1. **[proved]** Put $J=C_5^{\vee3}$, with adjacency witnessed by a
   difference of $\pm1$ in any coordinate. There is a translation-invariant
   fitting matrix for $J$ of rank exactly eleven over $\mathbb F_{16}$.
   In particular $\alpha(J^{\boxtimes t})\le11^t$ for every $t\ge1$.
2. **[proved]** On $V=(\mathbb Z/5)^3$, let $F$ use pentagon adjacency in the
   first coordinate, and let $G$ use pentagon adjacency in either of the
   other two coordinates. For $P$ uniform on $V$,
   $$
   \bar H(F\cup G,P)-\bar H(F,P)-\bar H(G,P)
   \ \ge\ \log_2\!\left(\frac{5\sqrt5}{11}\right)>0 .
   $$

## Details

### 1. The fitting matrix

Choose a primitive fifth root $z\in\mathbb F_{16}$. For $x\in V$, define
$$
 f(x) = \sum_{a=0}^4 z^{a(x_1+x_2+x_3)}
       +(z^2+z^3)\sum_{(a,b,c)\in\operatorname{Perm}(2,3,4)}
                             z^{a x_1+b x_2+c x_3}.
$$
The exponents are residues modulo five. Set $M_{xy}=f(x-y)$.

The first sum is one if $x_1+x_2+x_3=0$ and zero otherwise, by
the fifth-root sum and $5=1$ in the field. If two coordinates of $x$
agree, the transposition of those positions pairs equal terms in the
second sum, which then vanishes in characteristic two. The distinct
nonedge differences of $J$ are $\{0,2,-2\}^3\setminus\{0\}$.
Within this set the only zero-sum triples are permutations of
$(0,2,-2)$. At such a triple the six terms of the second sum have
exponents $2(i-j)$ for distinct $i,j\in\{2,3,4\}$. The differences
$\pm1$ occur twice each, and $\pm2$ occur once each. The sum is
$z+z^4$. Its product with the coefficient $z^2+z^3$ is
$z+z^2+z^3+z^4=1$, canceling the first sum. At $x=0$ the value is one.
Thus $M$ fits $J$.

Each character term factors into a column depending on $x$ and a row
depending on $y$. The five diagonal frequencies and the six distinct
permutations give rank at most eleven. They give rank exactly eleven
because the characters form a basis over $\mathbb F_{16}$ by finite
orthogonality, and their eleven coefficients are nonzero.
If $S$ is independent in $J^{\boxtimes t}$, the restriction of
$M^{\otimes t}$ to $S\times S$ is the identity. A distinct pair in $S$
has a nonedge difference at some block position, so one tensor factor
vanishes. Therefore $|S|\le11^t$.

### 2. The co-entropy gap

The union is exactly $J$. For any $0<\varepsilon<1$, a retained set of
$P^{\otimes t}$-mass greater than $1-\varepsilon$ contains more than
$(1-\varepsilon)125^t$ words. Each color class contains at most $11^t$.
The normalized logarithm of the required number of colors is at least
$\log_2(125/11)+t^{-1}\log_2(1-\varepsilon)$. Taking the limits gives
$\bar H(J,P)\ge\log_2(125/11)$.

For the first projection, the pentagon strong square has a five-coloring,
given by $x_1+2x_2$ modulo five. Repeating it in pairs and coloring a leftover
letter gives $\bar H(F,P)\le\tfrac12\log_2 5$. Projecting to the first
coordinate preserves every edge and hence pulls back each proper block
coloring.

For the second projection, the same pullback property reduces the upper
bound to coloring the strong powers of $C_5\vee C_5$. The prior delayed
construction gives independent sets of size $4\cdot5^{t-1}$ in their
powers, as shown in `2026-11-27-gemini-4-neon.md` (Claim 5) and
`2026-12-03-codex-scheduled.md` (Claim 2). The strong power is
vertex-transitive, so translates of such a set give a fractional coloring
of weight at most $25^t/(4\cdot5^{t-1})$. Greedy rounding costs a factor
at most $1+\ln(25^t)$ plus one color. This gives
$\bar H(G,P)\le\log_2 5$. The difference of the bounds is the displayed
gap, and its positivity reduces to $121<125$.

## Verification

`python3 scripts/verify_proof.py --verify graph-entropy-subadditivity`
accepted `InfoTheory.Solutions.GraphEntropySubadditivity.disproof`
against the frozen statement. Kernel replay and the axiom audit passed
with `propext`, `Quot.sound` and `Classical.choice`. The Lean proof
establishes the all-block upper bound and the strict co-entropy inequality
directly. The rank module passed a separate kernel replay.
The exact rank also follows from the character-basis argument above.

The proof above is analytic. The following independent replay checks the
fitting conditions and the rank in exact finite-field arithmetic.
It represents $\mathbb F_{16}$ by binary polynomials modulo $X^4+X+1$.

~~~python
from itertools import permutations, product


def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & 16:
            a ^= 0b10011
        b >>= 1
    return result


field = range(16)
table = [[multiply(a, b) for b in field] for a in field]
inverses = {a: table[a].index(1) for a in field if a}
root = 8
powers = [1]
for _ in range(5):
    powers.append(table[powers[-1]][root])
assert powers.pop() == 1 and len(set(powers)) == 5

frequencies = [(a, a, a) for a in range(5)] + list(permutations((2, 3, 4)))
coefficients = [1] * 5 + [powers[2] ^ powers[3]] * 6
vertices = tuple(product(range(5), repeat=3))


def kernel(difference):
    value = 0
    for frequency, coefficient in zip(frequencies, coefficients):
        exponent = sum(a * x for a, x in zip(frequency, difference)) % 5
        value ^= table[coefficient][powers[exponent]]
    return value


values = {x: kernel(x) for x in vertices}
matrix = []
checked = 0
for x in vertices:
    row = []
    for y in vertices:
        difference = tuple((a - b) % 5 for a, b in zip(x, y))
        entry = values[difference]
        if all(d in (0, 2, 3) for d in difference):
            assert entry == int(x == y)
            checked += 1
        row.append(entry)
    matrix.append(row)

basis = {}
for row in matrix:
    for j in range(len(row)):
        entry = row[j]
        if not entry:
            continue
        if j not in basis:
            basis[j] = [table[inverses[entry]][a] for a in row]
            break
        row = [a ^ table[entry][b] for a, b in zip(row, basis[j])]
assert checked == 3375
assert len(basis) == 11
print(f"{checked} fitting entries checked; exact rank {len(basis)}")
~~~

## Dead ends

The strong-code block delay from the preceding scheduled attempt fails on
some higher-power codes. Its one-use construction recovers only the lower
rate $10$ for this test. The characteristic-five leading-monomial bound
also precludes a rank-eleven translation-invariant fit in that
characteristic. Extending the characteristic-two coefficient field changes
the available supports. Over $\mathbb F_2$ they must be unions of Galois
orbits. Over $\mathbb F_{16}$ the eleven frequencies in Claim 1 are available.

## References and novelty check

- G. Simonyi, [Perfect graphs and graph entropy. An updated survey](https://www.renyi.hu/~simonyi/perfhgp.pdf), §7.4, records the precise edge-union question.
- E. Tuncel, J. Nayak, P. Koulgi, and K. Rose, [On complementary graph entropy](https://scl.ece.ucsb.edu/sites/default/files/publications/d09_5_0.pdf), *IEEE Trans. Inf. Theory*, vol. 55, pp. 2537–2546, 2009, §III, proves the mixed ordinary/complementary entropy bound. It has a different right-hand side from the inequality here.
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), *IEEE Trans. Inf. Theory*, vol. 25, pp. 1–7, 1979, for the pentagon and the capacity convention.
- W. Haemers, [On some problems of Lovász concerning the Shannon capacity of a graph](https://doi.org/10.1109/TIT.1979.1056027), *IEEE Trans. Inf. Theory*, vol. 25, pp. 231–232, 1979, for the fitting-matrix bound.
- The previous attempts in this directory document the target instance, the
  all-powers formula for the OR square, finite-block bounds and rank searches.
  In particular `2026-12-01-claude-opus-5-5-c5-or-power.md` identifies rank
  eleven as sufficient and leaves arbitrary supports in splitting fields
  open. `2026-12-02-codex-scheduled.md` treats characteristic five.

I searched “pentagon OR cube Haemers rank 11 F16,” “disjunctive Haemers
Shannon capacity pentagon cube,” and “graph union complementary graph
entropy counterexample pentagon.” The sources located include the older
mixed bound, the repository's finite tests, and work on a different
categorical product. I found no source with the rank-eleven witness or the
resulting counterexample. The earlier constructions give $10\le\Theta(J)$,
so the exact value within $[10,11]$ remains open.
