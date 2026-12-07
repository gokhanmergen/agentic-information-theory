---
problem: sperner-capacity-directed-graphs
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

In a uniform random tournament, the largest length-$k$ Sperner code with
injective coordinate projections has $(1+o(1))\,2k\ln n/[-\ln(1-2^{1-k})]$
words, uniformly up to any $k=o(\sqrt{\ln n})$. The upper bound allows
arbitrary overlaps of the coordinate alphabets and matches the previous
lower bound from disjoint alphabets. A consequence for unrestricted codes
improves the range of lengths provably below the logarithmic scale.
The all-length capacity conjecture remains open.

## Approach

A row pair in an array of codewords needs both signs among its coordinate
comparisons. With injective projections, each tournament edge participates in
at most $k$ comparisons across row pairs, and its actual multiplicity can vary
from one to $k$. Integrating the independent edge bits in order of increasing
multiplicity permits different Hölder exponents. For a signed nonconstancy
test, concavity of its negative log mixed norm reduces the bound to tests
with only the two extreme exponents.

## Claims

1. **[proved]** Fix $k\ge2$ and put $p_k=1-2^{1-k}$. Let $\mathcal F$ be a
   finite family of tests on independent fair bits. Each test requires a list of
   at most $k$ signed bits to contain both signs, and each bit is used by
   at most $k$ tests. Delete the tests that contain a bit in both signs.
   If $v$ distinct bits occur in the remaining tests, the probability
   that all the original tests succeed is at most $p_k^{v/k}$.
2. **[proved]** Let $A_k(T_n)$ be the maximum size of a length-$k$ Sperner
   code with injective coordinate projections. Set $\lambda_k=-\ln p_k$.
   For every fixed $\eta>0$ and every integer function
   $2\le K(n)=o(\sqrt{\ln n})$, with probability tending to one,
   $$
   \left| \frac{A_k(T_n)}{2k\ln n/\lambda_k}-1\right|\le\eta
   \qquad(2\le k\le K(n)).
   $$
3. **[proved]** Let $W_k(T_n)$ be the maximum size with arbitrary projections.
   Put $L_2=\ln\ln n$. For every fixed $\xi>0$, with probability tending to one,
   $$
   \max_{1\le k\le
       \sqrt{2L_2/\ln 2}-(1+\xi)\ln L_2/\ln 2}
       W_k(T_n)^{1/k}=o(\ln n).
   $$
   In particular the older leading cutoff $\sqrt{2/\ln 2}\sqrt{L_2}$
   holds with a second-order subtraction of $(1+\xi)\ln L_2/\ln 2$.
   The previous product estimate gives this conclusion with
   $3/2+\xi$ in place of $1+\xi$.

## Details

### 1. A probability bound using the multiplicity of each bit

A test with both signs of the same bit is automatic. In every remaining
test, delete repeated signed entries and pad the list to $k$ with private
fair bits, each used by just that test. This enlarges the joint success
event. Count the number $d$ of padded tests containing each bit and
integrate the independent bits in order of increasing $d$.
For the integration over a bit used by $d$ tests, pull the other factors
outside and apply Hölder with exponent $d$ to the $d$ factors using the
bit. Each of these factors becomes its conditional $L^d$ norm. When all
bits have been integrated, the probability is bounded by the product of
the resulting mixed norms of the individual tests. This is the
variable-by-variable Hölder argument with a separate exponent at each
integration. The assigned exponents remain valid even if a conditional
norm happens to be constant in a later bit.

For one padded test, write the incoming exponents as
$1\le d_1\le\cdots\le d_k\le k$ and put $a_i=1/d_i$. After integrating
$j<k$ bits, the conditional norm equals one if the remaining signs are
already nonconstant. If the remaining signs are all equal, let $u_j$ be
the negative logarithm of the conditional norm. Set $u_0=+\infty$.
The next bit agrees with the remaining common sign with probability
$1/2$, giving the recursion
$$
 u_j=a_j\phi(u_{j-1}/a_j),\qquad
 \phi(x)=-\ln((1+e^{-x})/2),\qquad 1\le j\le k-1.
$$
The first term is $u_1=a_1\ln 2$. Integration over the last bit leaves
$u_{k-1}$ unchanged since either value of that bit gives the same norm.
Possible sign flips of individual fair bits do not change the recursion.

The function $\phi$ is increasing and concave, so
$(a,u)\mapsto a\phi(u/a)$ is jointly concave and nondecreasing in $u$.
It follows inductively that $u_{k-1}$ is concave in the reciprocal
exponents. We show
$$
 u_{k-1}\ge \frac{\lambda_k}{k}\sum_{i=1}^k a_i .
 \tag{1}
$$
Any decreasing sequence of $a_i$ in $[1/k,1]$ is a convex combination of
the $k+1$ step sequences with the first $t$ entries equal to one and
the rest equal to $1/k$, for $0\le t\le k$. For example, the weight on
the $t$th step for $1\le t<k$ is
$(a_t-a_{t+1})/(1-1/k)$, with endpoint weights
$(1-a_1)/(1-1/k)$ and $(a_k-1/k)/(1-1/k)$. It therefore suffices to
prove (1) on those steps.

For a step with $t$ entries equal to one, integrate those bits first.
When the $k-t$ remaining bits are constant, the conditional success
probability is $1-2^{-t}$, and otherwise it is one. For $t<k$ the mixed
norm to the power $k$ is consequently
$$
 1-2^{1-k+t}\bigl[1-(1-2^{-t})^k\bigr].
 \tag{2}
$$
For $t=0$ and $t=k$, (1) holds with equality. For $t=k-1$, the
conditional probability given the last bit is always $p_k$, which
suffices since $\sum_i a_i\le k$. For $1\le t\le k-2$, by
$(1-q)^s\ge1-sq$ for $s\ge1$ and $q=2^{1-k}$, it suffices to prove
$$
 2^t\bigl[1-(1-2^{-t})^k\bigr]\ge 1+t-t/k.
 \tag{3}
$$
For $t=1$, this follows from $2^{k-1}\ge k$. For $t\ge2$ and
$k=t+2$, the left side is at least $k-\binom{k}{2}2^{-t}$ by the
two-term union bound with $k$ independent Bernoulli events of
probability $2^{-t}$. The inequality
$\binom{t+2}{2}2^{-t}\le 1+t/(t+2)$ holds with equality at $t=2$,
and thereafter the left side decreases while the right side
increases. For $t\ge3$ and $k\ge t+3$, monotonicity in $k$ and
$\binom{t+3}{2}2^{-t}\le2$ give a lower bound of $t+1$ by using
$k=t+3$ in the same union estimate. The binomial inequality holds
at $t=3$ and its left side decreases thereafter. For $t=2$ and
$k\ge5$, the left side is at least $4(1-(3/4)^5)=781/256>3$.
This proves (3).

The norm of each test is at most $p_k^{\sum_i 1/d_i\,/\,k}$ by
(1). Upon multiplying these bounds, each distinct bit appears
$d$ times with weight $1/d$ and contributes one to the exponent's
numerator. Discarding the extra contribution from the padding
bits proves Claim 1.

### 2. Counting arrays with arbitrary alphabet overlap

Fix a labelled array with $m\ge2$ rows and $k$ injective columns.
Let $b$ count the symbols in the union of the column images. For
each row pair, take the comparisons in the same order in every
coordinate. A tournament edge bit is used by at most one row
pair in each column, so it is used by at most $k$ tests. The tests
with an opposite-sign repetition arise from two columns that
present the same edge with its endpoints exchanged. For each
pair of columns and each first row there is at most one partner
row with this property, by injectivity. The number of automatic
row-pair tests is therefore at most $m\binom{k}{2}/2$.

Before deleting the automatic tests, every symbol occurs in a column
having $m-1$ other distinct symbols. Thus at least $b(m-1)/2$ distinct
unordered pairs supply bits. Deleting the automatic tests loses at
most $km\binom{k}{2}/2$ bits, since there are at most $k$ per test.
By Claim 1 the probability that the array is a Sperner code is at most
$$
 \exp\left[-\frac{\lambda_k b}{2k}
                 \bigl(m-1-k\textstyle\binom{k}{2}\bigr)\right].
 \tag{4}
$$
Here $b\ge m$ was used in bounding the loss. The estimate is valid
even when the displayed bound is above one.

With $b$ distinct symbols the number of arrays is at most
$n^b b^{km}$. Choosing the symbols and then allowing arbitrary
entries from them gives this bound. Since $m\le b\le km$, the expected
number of successful labelled arrays with $m$ rows is at most
$$
 \sum_{b=m}^{\min(n,km)}
 \exp\left[b\left(\ln n+k\ln(km)
       -\frac{\lambda_k}{2k}\bigl(m-1-k\textstyle\binom{k}{2}\bigr)\right)\right].
 \tag{5}
$$
If $m>n$, injectivity already excludes the array. Otherwise take
$m=\lceil(1+\delta)2k\ln n/\lambda_k\rceil$ with fixed $\delta>0$.
Because $2^{1-k}\le\lambda_k\le 2^{2-k}$,
$\ln(km)=O(k+\ln\ln n)$ uniformly for $2\le k\le K(n)$.
Thus $k\ln(km)=o(\ln n)$ and
$\lambda_k(1+k\binom{k}{2})/(2k)=O(1)$ uniformly. For large $n$
the parenthesis in (5) is at most $-\delta\ln n/2$. The geometric
sum is $O(n^{-\delta m/2})$, so a union bound over the lengths
gives failure probability $o(1)$. Any array with more rows would
contain one with $m$ rows.

For the lower bound use the disjoint-alphabet construction from
[the previous fixed-length attempt](2026-12-03-codex-scheduled.md#2-the-first-order-threshold-with-disjoint-alphabets).
For fixed $0<\delta<1$, give each column an alphabet of size
$N=\lfloor n/k\rfloor$ and use
$m=\lfloor(1-\delta)2k\ln N/\lambda_k\rfloor$. If $Z$ counts the
successful injective arrays on these alphabets, that proof bounds
the ratio of the second moment to the squared first moment by
$(1-r)^{-k}$, where
$$
 r=\frac{m^2}{N-m}\exp\!\left(\frac{\lambda_k m}{2k}\right).
$$
The estimate compares the two arrays conditional on their shared
bits, whose positions in the two arrays are allowed to differ.
Uniformly over $k\le K(n)$, we have $m=N^{o(1)}$,
$r\le N^{-\delta+o(1)}$, and $k=n^{o(1)}$. Thus the chance of
$Z=0$ is at most $(1-r)^{-k}-1=n^{-\delta+o(1)}$
uniformly. A union bound gives the lower bound simultaneously.
Taking $\delta<\min(\eta/2,1/2)$ absorbs the integer rounding and
the use of $\ln N$ in place of $\ln n$.

### 3. The consequence for general codes

As in the earlier fixed-length attempt, form the $k$-partite hypergraph
whose hyperedges are words and whose vertices are coordinate-symbol
pairs. A maximal matching has size at most $A_k(T_n)$. Each codeword
meets at least one of its at most $kA_k(T_n)$ vertices. The words
meeting a given vertex are constant in that coordinate and hence
project to a length-$k-1$ Sperner code when that coordinate is
deleted. Therefore $W_k\le k A_k W_{k-1}$, and $W_1=1$.

By Claim 2 with $\eta=1$ and $\lambda_j\ge2^{1-j}$, we have
$jA_j\le 2^{j+1}j^2\ln n$ simultaneously up to the range in Claim 3.
Multiplication gives
$$
 \frac{W_k^{1/k}}{\ln n}
 \le 2 k^2\exp\!\left(\frac{(k+1)\ln 2}{2}-\frac{L_2}{k}\right).
 \tag{6}
$$
Let $K_0=\sqrt{2L_2/\ln 2}$. The function
$g(x)=x\ln2/2-L_2/x$ vanishes at $K_0$ and has derivative at least
$\ln2$ for $0<x\le K_0$. For the specified $k$ we have
$g(k)\le-(1+\xi)\ln L_2$, and $k^2\le 2L_2/\ln2$. Thus (6) is
$O(L_2^{-\xi})$ uniformly, and $W_1/\ln n$ also tends to zero.
The previous bound uses $4k^3$ in place of $2 k^2$ in (6), which
explains the difference between the two second-order subtractions.

## Verification

The asymptotic results use the analytic arguments above. The following
standard-library replay checks (2) against direct enumeration of the
unintegrated bits, verifies its power comparison in (1) with exact
fractions, and checks Claims 1 and (4) on small arrays by enumerating
all tournaments on their labels. The replay passed 170 exact step
comparisons and 31,244 exact array checks. The catalog, frozen
statement lock and site build also passed. The row-pair criterion is
the condition in Lean's `IsSpernerCode` for an injective array. The
frozen `Statement` takes the supremum over all lengths and arbitrary
projections, and these partial results have no Lean formalization.

```python
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random

step_checks = 0
for k in range(2, 19):
    p = 1 - Fraction(2, 2**k)
    for t in range(k):
        conditional = 1 - Fraction(1, 2**t)
        raw = sum(conditional**k if len(set(bits)) == 1 else 1
                  for bits in product((0, 1), repeat=k-t))
        moment = 1 - Fraction(2, 2**(k-t)) * (1 - conditional**k)
        assert raw / 2**(k-t) == moment
        assert moment**k <= p**(k + (k-1)*t)
        step_checks += 1


def orientation_masks(n):
    edges = tuple(combinations(range(n), 2))
    cases = 1 << len(edges)
    full = (1 << cases) - 1
    masks = {}
    for index, (u, v) in enumerate(edges):
        masks[u, v] = sum(1 << bits for bits in range(cases)
                          if (bits >> index) & 1)
        masks[v, u] = full ^ masks[u, v]
    return masks, cases, full


def replay(arrays, n, m):
    masks, cases, full = orientation_masks(n)
    rows = tuple(combinations(range(m), 2))
    checked = 0
    for columns in arrays:
        k = len(columns)
        p = 1 - Fraction(2, 2**k)
        survivors = full
        used = set()
        forced = 0
        for i, j in rows:
            signed = {(column[i], column[j]) for column in columns}
            if any((v, u) in signed for u, v in signed):
                forced += 1
                continue
            all_forward = all_backward = full
            for u, v in signed:
                used.add(tuple(sorted((u, v))))
                all_forward &= masks[u, v]
                all_backward &= masks[v, u]
            survivors &= full ^ (all_forward | all_backward)
        b = len({u for column in columns for u in column})
        assert 2*forced <= m*comb(k, 2)
        assert 2*len(used) >= b*(m-1) - 2*k*forced
        probability = Fraction(survivors.bit_count(), cases)
        assert probability**k <= p**len(used)
        assert probability**(2*k) <= p**(b*(m-1-k*comb(k, 2)))
        checked += 1
    return checked


def exhaustive(n, m, lengths):
    columns = tuple(permutations(range(n), m))
    return (array for k in lengths for array in product(columns, repeat=k))


rng = Random(20261206)
arrays = (
    tuple(tuple(rng.sample(range(6), 4)) for _ in range(k))
    for k in range(2, 9) for _ in range(128)
)
array_checks = replay(exhaustive(3, 3, range(2, 5)), 3, 3)
array_checks += replay(exhaustive(4, 3, (2, 3)), 4, 3)
array_checks += replay(exhaustive(4, 4, (2, 3)), 4, 4)
array_checks += replay(arrays, 6, 4)
print(f"{step_checks} exact step comparisons and {array_checks} exact array checks")
```

## Dead ends

The frozen Lean statement asks for one upper bound on $W_k^{1/k}$ at
all lengths. I tried to get this directly by combining the new
probability bound with a matching and fiber recursion. The injective
matching size itself grows as $k\,2^k\ln n$ in the proved regime, and
the factor $2^k$ accumulates in the product. In addition, in (5)
the cost of describing the overlap pattern can be of order
$k^2$ per distinct symbol at the threshold size. The crude overlap
count therefore does not yield a sharp growing-length result as
$k$ approaches $\sqrt{\ln n}$, even for injective projections.
Using an ordinary fitting-rank certificate on the full power
would encounter the square-root obstruction in
[the sparse fitting attempt](2026-12-03-codex-attack-sperner.md).
The unrestricted supremum remains open.

## References

- N. Alon, “On the capacity of digraphs,” *European J. Combin.* 19 (1998),
  1–5, Theorem 1.2 and Conjecture 4.1. His capacity is exponential
  Sperner capacity. [Author copy](https://web.math.princeton.edu/~nalon/PDFS/sperner1.pdf).
- N. Alon, “Graph powers,” *Contemp. Math.*, 2002, Section 5.
  [Author copy](https://web.math.princeton.edu/~nalon/PDFS/cap2.pdf).
- H. Finner, “A generalization of Hölder's inequality and some probability
  inequalities,” *Ann. Probab.* 20 (1992), 1893–1901.
  [Published article](https://doi.org/10.1214/aop/1176989534).
- S. Chatterjee and P. Diaconis, “Isomorphisms between random graphs,”
  *J. Combin. Theory Ser. B*, 2023. [Author version](https://arxiv.org/abs/2108.04323).
- E. Surya, L. Warnke, and E. Zhu, “Isomorphisms between dense random
  graphs,” *Combinatorica* 45 (2025), Art. 35.
  [Published article](https://link.springer.com/article/10.1007/s00493-025-00157-z).
- Prior attempts in this directory, especially the
  [disjoint-alphabet threshold and matching bound](2026-12-03-codex-scheduled.md),
  the [sparse fitting bound](2026-12-03-codex-attack-sperner.md), and the
  [two-coordinate concentration result](2026-12-04-codex-scheduled.md).
  The latter gives stronger conclusions when $k=2$ because it resolves
  the second-order location and the possible two-point window.

For novelty I checked Alon's article and survey, the independent
random-graph isomorphism papers above, and searches for “Alon random
tournament Sperner capacity conjecture”, “random tournament Sperner
capacity disjoint overlapping alphabets injective projections”, and
“Finner mixed norm read k generalized Holder heterogeneous exponents
not all equal”. The earlier attempt uses a common Hölder exponent in
the intersecting-alphabet upper bound, losing a factor up to $k$ for
injective codes. I did not find the distinct-bit estimate (1) or its
use to match the disjoint-alphabet threshold in the sources checked.
