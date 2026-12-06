---
problem: list-decoding-capacity-binary-linear
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Prescribed disjoint parity checks impose an exact loss in the worst-case list-decoding
capacity of binary linear codes. For check weight $w$ and checks per coordinate $a$,
the loss at radius $p$ is asymptotic to $a(1-2p)^w/\ln 2$ as $w$ grows. Packing
disjoint checks in a parity-check matrix doubles the leading row-weight lower bound
from the earlier syndrome-entropy argument when the maximum column weight is
subpolynomial in the inverse capacity gap.

## Approach

The frozen question concerns arbitrary binary linear codes at rates
$1-h_2(p)-\varepsilon$. The random-code lower bound counts bad configurations
using probabilities for prescribed matrices to lie in a uniform random kernel.
A deterministic version would need a lower bound on the corresponding count for
every kernel. The first attempt below uses a large fiber of a partial syndrome map to
force a large fiber of the full map. Disjoint checks let us evaluate the large
fiber by a product weight enumerator and a change of measure.

## Claims

1. **[proved]** Fix $0<p<1/2$ and a maximum check weight $w$. For each blocklength
   $n$, prescribe disjoint nonempty check supports, with $t_j(n)$ checks of
   weight $j$ for $1\le j\le w$. Suppose $t_j(n)/n\to a_j$, set $a=\sum_j a_j$,
   and let $U_n$ be their common kernel. Write $D_2(p\|q)$ for binary relative
   entropy in bits. The supremum of limiting rates of linear subcodes of $U_n$ with
   bounded worst-case list size at radius $p$ equals
   $$
   R_* = 1-h_2(p)-\Delta,\qquad
   \Delta=\min_{0<q\le1/2}
     \left[D_2(p\|q)+\sum_{j=1}^w a_j\log_2(1+(1-2q)^j)\right].
   $$
   At any feasible limiting rate $R\in[0,1-a]$, the optimal normalized
   logarithm of the maximum list size tends to $(R-R_*)_+$.

2. **[proved]** Suppose a sequence of parity-check matrices of binary codes of
   rate at least $1-h_2(p)-\varepsilon$ has at least $a n-o(n)$ disjoint checks
   of weights at most $w$, where $w\ge 2$ and $a>0$ are fixed as $n\to\infty$.
   Let $L_n$ be the actual maximum list size at radius $p$ and $\rho=1-2p$.
   Then
   $$
   \varepsilon+\liminf_n \frac{\log_2 L_n}{n}
   \ ≥\ \min_{0<q\le1/2}[D_2(p\|q)+a\log_2(1+(1-2q)^w)].
   $$
   The right side is positive, is at most $a\log_2(1+\rho^w)$, and is at least
   $$
   a\log_2(1+\rho^w)-
   \frac{a^2w^2\rho^{2w-2}}{2\ln 2\,(1+\rho^w)^2}.
   $$
   For fixed $p$ this gives $a\rho^w(1+o(1))/\ln 2$ uniformly for
   $0<a\le 1$ as $w\to\infty$. The penalty is exact when all prescribed checks
   have weight $w$, by Claim 1.

3. **[proved]** For each small $\varepsilon>0$, take a sequence of binary linear
   codes of rate at least $1-h_2(p)-\varepsilon$ and subexponential worst-case
   list size. Suppose the chosen full-rank parity-check matrices have maximum
   column weight at most $d_\varepsilon$ for all sufficiently large $n$ and
   $\ln d_\varepsilon=o(\ln(1/\varepsilon))$. Write
   $b_\varepsilon=\liminf_n \overline w_{n,\varepsilon}$ for their lower
   limiting average row weight. Then
   $$
   \liminf_{\varepsilon\downarrow0}
   \frac{b_\varepsilon}{\ln(1/\varepsilon)}
   \ \ge\ \frac{1}{-\ln(1-2p)}.
   $$
   The earlier attempt `2026-12-02-codex-open-codes.md` gives
   $1/[-2\ln(1-2p)]$ without a column-weight hypothesis.

## Details

**1. The largest slice and an optimal subcode.** Let $U\subseteq\mathbb F_2^n$
be the common kernel of $t_j$ disjoint parity checks of weight $j$, let
$t=\sum_j t_j$, and let $f=n-\sum_j jt_j$ count the free coordinates. The weight
enumerator of $U$ is
$$
 A(z)=(1+z)^f\prod_j E_j(z)^{t_j},\qquad
 E_j(z)=\tfrac12[(1+z)^j+(1-z)^j].
$$
Translating a ball centered at $y$ back to zero replaces each even polynomial
by the odd polynomial on checks where $y$ has odd parity. For $0<z\le1$ the
odd polynomial is at most the even polynomial. With $M$ the maximum number of
points of $U$ in any radius-$r$ ball, we get
$$
 \log_2 M\le F_r:=\inf_{0<z\le1}(\log_2 A(z)-r\log_2 z).
$$

For a finite reverse bound put $\lambda=\sqrt{wn}$ and assume
$r>\lambda$. Give each word in $U$ probability proportional to $z^{\mathrm{wt}}$.
Its weight $W$ is a sum of independent block weights, including free singleton
blocks. Its variance is at most $\sum_j j^2 t_j/4+f/4\le wn/4$.
The mean is continuous, starts at zero as $z\downarrow0$, and is
nondecreasing because its derivative with respect to $\ln z$ is the variance.
Choose $z=1$ if the mean at $1$ is at most $r-\lambda$. In this case
Chebyshev implies $|U\cap B(0,r)|\ge 3A(1)/4$. Otherwise choose $z$ with
mean $r-\lambda$. Chebyshev gives probability at least $3/4$ to the weight
range $[r-2\lambda,r]$. Each word in that range has probability at most
$z^{r-2\lambda}/A(z)$. In the second case write $q=z/(1+z)$.
In a check of weight $j$ the single-coordinate mean under the tilted law is
$q[1-(1-2q)^{j-1}]/[1+(1-2q)^j]\le q$, by conditioning independent
Bernoulli bits on even parity. Free bits have mean $q$. Thus $q\ge(r-\lambda)/n$.
Both cases yield
$$
 \log_2|U\cap B(0,r)|\ge F_r
   -2\lambda\log_2\frac{n-r+\lambda}{r-\lambda}-\log_2(4/3)
$$
for $\lambda<r\le n/2$. This also covers a kernel consisting of the zero word.

For $r=\lfloor pn\rfloor$, put $p_n=r/n$ and substitute $z=q/(1-q)$ into
$F_r/n$. The resulting expression is $h_2(p_n)-t/n$ plus the minimum in
Claim 1 with $p_n,t_j/n$ in place of $p,a_j$. The minimizations converge
because all summands after the substitution are nonnegative, $q=1/2$ gives
an upper bound independent of $n$, and $D_2(p_n\|q)\to\infty$ uniformly
as $q\downarrow0$ for $p_n$ near $p>0$. On the remaining compact interval
the objectives converge uniformly. The finite error is $O_{p,w}(\sqrt n)$.
Consequently $n^{-1}\log_2 M\to h_2(p)-a+\Delta$.

Here is how to best thin any ambient linear subspace $U$ of dimension $D$ with
maximum list size $M$ at radius $r$. If $C$ has codimension $s$ in $U$, partition
a ball attaining $M$ into its $2^s$ cosets of $C$. Translate the largest part
to obtain a list of $C$ of size at least $M2^{-s}$. Conversely, let $C'$ be
the kernel in $U$ of $s$ independent uniform random linear functionals, with
independence in the probabilistic sense. Its dimension is at least $D-s$.
For an integer $b\ge1$, any ball containing at least $J\ge 2^b$ words of
$C'$ contains at least $(J/2)^b$ ordered linearly independent $b$-tuples,
since the span of the previous vectors has cardinality at most $2^{b-1}$.
Each fixed linearly independent tuple lies in $C'$ with probability $2^{-sb}$.
The union bound over all $2^n$ centers and Markov's inequality give probability
at most $2^n(2M2^{-s}/J)^b$ of a list of size at least $J$.
If that quantity is below one, take a successful $C'$ and restrict it to
dimension $D-s$.

For the prescribed checks, $D=n-t$. For dimensions $k_n\le D$ with
$k_n/n\to R$, the exponent of $M2^{-s}$ at $s=D-k_n$ is $R-R_*$.
For any $\eta>0$, set $J=\lceil2^{n[(R-R_*)_++\eta]}\rceil$ and choose
a fixed integer $b>2/\eta$. The probability bound tends to zero, matching
the coset lower bound in the limit. For $R<R_*$ the same argument with
$J=2^b$ and $b>2/(R_*-R)$ gives bounded lists. At rate zero the singleton
code has list size one. Since $1\le M\le 2^D$, $0\le R_*\le1-a$,
so these statements give the capacity even if $R_*=0$. For example, when the checks partition the
coordinates into pairs, $U_n$ repeats each bit twice. The zero slice has
exponent $h_2(p)/2$ by the ordinary ball count on the pairs. Thus the capacity
per binary coordinate is $(1-h_2(p))/2$.

**2. Loss from a packing of small checks.** One can pass along a subsequence
realizing the lower limit of $n^{-1}\log_2 L_n$ and then take a further
subsequence on which every disjoint check density converges. The total density
is at least $a$. For every $q$ in the minimization, the parity terms in
Claim 1 dominate $a\log_2(1+(1-2q)^w)$. The coset lower bound with
$R\ge 1-h_2(p)-\varepsilon$ gives the desired list bound, taking a
further subsequence of rates if necessary. The minimum is attained away
from $q=0$ by divergence and is strictly positive: the divergence vanishes
only at $q=p$, where the parity term is positive. Evaluating at $p$
gives the upper bound.

For the lower bound, the function $g(q)=\log_2(1+(1-2q)^w)$ is convex on
$[0,1/2]$. In the variable $u=1-2q$ the sign of its second derivative
in the interior is the sign of $w-1-u^w$, which is nonnegative for $w\ge2$.
Combine $g(q)\ge g(p)+g'(p)(q-p)$ with the binary Pinsker bound
$D_2(p\|q)\ge 2(q-p)^2/\ln 2$. The latter also follows from the second
derivative bound $4/\ln 2$ in the first argument of the divergence. Minimizing
the resulting quadratic over the real line gives the displayed correction.
The relative size of that correction is $O_p(w^2\rho^w)$ for $a\le1$.

**3. Row weight.** Put $\kappa=-\ln\rho>0$. Suppose for some fixed
$0<\xi<1$ we had $b_\varepsilon\le(1-\xi)\ln(1/\varepsilon)/\kappa$
along a sequence of gaps tending to zero. For each gap take an infinite
blocklength subsequence with average row weight at most
$(1-\xi/2)\ln(1/\varepsilon)/\kappa$. Let
$w=\lceil(1-\xi/4)\ln(1/\varepsilon)/\kappa\rceil$.
A fixed positive fraction of the rows have weight at most $w$ by Markov's
inequality. If there are $m$ independent rows, the ordinary ball count
$L_n\ge 2^{-m}\sum_{i\le\lfloor pn\rfloor}\binom ni$ gives
$\liminf_n m/n\ge h_2(p)$ from subexponential list size and Stirling's
formula. Hence there are at least $c n$ eligible rows for a fixed
$c>0$ depending on $p,\xi$. Greedily selecting one such row and deleting
its conflicts discards at most $1+w(d_\varepsilon-1)$ eligible rows per
selection. Apply Claim 2 with $a=c/[1+w(d_\varepsilon-1)]$ to obtain
$\varepsilon\ge a\rho^w(1+o(1))/\ln 2$. Because
$\ln(1/a)=o(\ln(1/\varepsilon))$ and
$\rho^w\ge\rho\,\varepsilon^{1-\xi/4}$, the right side divided by
$\varepsilon$ tends to infinity. This contradicts the assumed row weights.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** Claim 1's exponent at $R=1-a$ (coset-count side) was confirmed by exact counts in nine cases. Claim 2's sandwich was confirmed on a grid. See `2026-12-06-claude-opus-5-5-disjoint-checks-exact-counts.md`. The proofs were not re-read line by line.


The proofs above use standard Hamming balls with the inclusive boundary
$\lfloor pn\rfloor$ and the full-rank linear code convention of the paired
Lean statement. They are analytic proofs of special-case results without
a Lean certificate. The exact finite checks below compare the slice
polynomials to independent bit-vector enumeration and exercise the coset bound
and tilted upper bound. The script passed 34,116 polynomial and tilt checks
and 3,763 coset checks through length eight.

```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def check_shapes(remaining, minimum=1):
    yield ()
    for weight in range(minimum, remaining + 1):
        for tail in check_shapes(remaining - weight, weight):
            yield (weight,) + tail


def times(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            result[i + j] += a * b
    return result


def expand_span(words, vector):
    return words | {word ^ vector for word in words}


slice_checks = 0
coset_checks = 0
for n in range(1, 9):
    for weights in check_shapes(n):
        free = n - sum(weights)
        masks = []
        start = free
        for weight in weights:
            masks.append(((1 << weight) - 1) << start)
            start += weight
        slices = {}
        for word in range(1 << n):
            syndrome = tuple((word & mask).bit_count() % 2 for mask in masks)
            slices.setdefault(syndrome, []).append(word)
        zero = (0,) * len(masks)
        ambient = slices[zero]
        for syndrome in product((0, 1), repeat=len(masks)):
            coefficients = Counter({i: comb(free, i) for i in range(free + 1)})
            for weight, bit in zip(weights, syndrome):
                factor = {i: comb(weight, i) for i in range(bit, weight + 1, 2)}
                coefficients = times(coefficients, factor)
            assert coefficients == Counter(word.bit_count() for word in slices[syndrome])
            for z in (Fraction(1, 3), Fraction(3, 4), Fraction(1)):
                value = sum(count * z**i for i, count in coefficients.items())
                even = sum(z**word.bit_count() for word in ambient)
                assert value <= even
                for r in range(n // 2 + 1):
                    count_in_ball = sum(word.bit_count() <= r for word in slices[syndrome])
                    assert count_in_ball * z**r <= even
                    slice_checks += 1

        # Test every prefix of a basis chosen by ascending bit-vector enumeration.
        code = {0}
        for vector in ambient + [None]:
            if vector in code:
                continue
            for r in range(n // 2 + 1):
                actual = max(sum((c ^ y).bit_count() <= r for c in code)
                             for y in range(1 << n))
                ambient_max = max(sum(v.bit_count() <= r for v in words)
                                  for words in slices.values())
                assert actual * len(ambient) >= ambient_max * len(code)
                coset_checks += 1
            if vector is not None:
                code = expand_span(code, vector)

assert max(sum(v.bit_count() <= 1 for v in words)
           for words in ([0, 3], [1, 2])) == 2  # A finite odd-syndrome maximum.
print(slice_checks, "exact polynomial/tilt checks;", coset_checks, "exact coset checks")
```

## Dead ends

The second-moment proof for random linear codes uses inclusion probabilities for
a prescribed tuple of rank $b$ and for pairs of such tuples. The rank alone
gives no such control for a fixed code. Truncating the Bernoulli zero-syndrome
probability also fails as a general shortcut. Its Fourier expansion
$2^{-m}\sum_{u\in C^\perp}(1-2q)^{\mathrm{wt}(u)}$ is positive, but the
quantity can be exponentially small. An unconditional atypical-weight bound can
dominate the whole zero-syndrome probability. The product tilt above controls
weights conditional on satisfying the prescribed checks. An odd syndrome can
attain the finite maximum. For one check on two bits and radius one, the zero
fiber has size one and the odd fiber has size two. The zero fiber and largest
fiber have the same exponent in Claim 1. Matrices with many high-degree columns can
have too few disjoint rows for Claim 3, and the unrestricted
$h_2(p)/\varepsilon$ list-size conjecture remains open.

## References and comparison

- `2026-11-28-claude-opus-5-5-provenance-audit.md` separates the
  random-ensemble threshold from the universal question. The closest
  previous argument here is `2026-12-02-codex-open-codes.md`. Its
  Shannon-entropy defect is quadratic in the check bias. The product
  kernel's largest fiber above yields a defect linear in that bias and
  a matching achievability result for the prescribed-check constraint.
- Guruswami and Narayanan, *Combinatorial Limitations of Average-Radius List
  Decoding*, IEEE TIT 2014. The author version gives the logarithmic universal
  lower bound and its constant-weight zero-rate obstruction. I also checked
  the published Gallager-ensemble result of Mosheiff et al. and Silas's
  two-value window for random linear and random LDPC codes. Their scope is
  an ensemble threshold. Yuan and Zhu's December 2 revision also concerns
  random linear codes. [Guruswami–Narayanan](https://www.cs.cmu.edu/~venkatg/pubs/papers/avg-ld-lb.pdf)
  [Mosheiff et al., journal](https://doi.org/10.1137/20M1365934)
  [Mosheiff et al., author version](https://arxiv.org/abs/1909.06430)
  [Silas, v2](https://arxiv.org/html/2609.06570v2)
  [Yuan–Zhu, v3](https://arxiv.org/html/2609.01070v3)
- I searched for “parity-check density list-decodability necessary row weight,”
  “list decoding Hamming ball disjoint parity checks,” and “random subcode
  largest Hamming ball intersection.” Sason and Urbanke analyze
  parity-check density in the probabilistic channel model. The
  closest other recent converse results I found concern generalized
  Hamming weights or implications from list decodability to stochastic
  decoding. I found no stated disjoint-check capacity formula or matching
  row-weight coefficient under the above column-weight hypothesis in
  those sources. The independent-tuple argument is a standard linear
  random-coding argument, and the novelty claim is limited to its use with
  the parity-kernel slice count and the resulting deterministic converse.
  [Sason–Urbanke](https://arxiv.org/abs/cs/0505078)
  [Griesmer-type bound](https://arxiv.org/html/2607.18941)
  [Pernice–Sprumont–Wootters](https://oscarsprumont.github.io/pdfs/ListDecodingCapacity.pdf)
  [Kougang-Yombi–Hązła](https://arxiv.org/html/2604.02994v1)
  [Doron et al.](https://arxiv.org/html/2606.24471v3)
