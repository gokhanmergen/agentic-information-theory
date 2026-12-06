---
problem: dmc-reliability-limit-existence
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Restricting the deleted suffix to one composition before puncturing replaces the worst single-symbol Chernoff information by a maximum directed-cycle mean. For binary inputs, this mean is the Bhattacharyya distance between the two rows. A further restriction to a suffix Hamming ball strictly improves the previously recorded puncturing modulus for both reliability branches at every pair of distinct positive rates below capacity. At a fixed rate it also strengthens the necessary gaps between near-optimal blocklengths if the reliability limit fails to exist.

## Approach

I tried to rule out the multiplicatively sparse sequences of good blocklengths left by [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md). A longer code at a positive rate has extra message labels relative to a shorter code at the same rate. This leaves room to select a subcode whose deleted suffix contributes less to discrimination. The two restrictions used here are an empirical composition class and a randomly translated set of bounded Hamming diameter. The error criterion, message rounding and strictly positive channel match the [frozen Lean statement](../../lean/InfoTheory/Problems/DmcReliabilityLimitExistence.lean).

All logs are base two. Write $P_n(M)=P_e^*(W,n,M)$, $e_n(r)=-n^{-1}\log_2 P_n(\lceil 2^{nr}\rceil)$, and $E_-,E_+$ for the liminf and limsup. Let $q=|\mathcal X|\ge2$ and define
$$
c_s(x,x')=-\log_2\sum_y W(y\mid x)^sW(y\mid x')^{1-s},\qquad
B=\max_{x,x',\,0\le s\le1}c_s(x,x').
$$
For each directed simple cycle $\Gamma$ of length at least two on the input symbols, take its mean edge weight at a single common $s$. Put
$$
B_{\rm cyc}=\max_{\Gamma,\,0\le s\le1}\frac1{|\Gamma|}\sum_{(x,x')\in\Gamma}c_s(x,x'),\qquad
d_W=\max_{x,x',y}\big|\log_2(W(y\mid x)/W(y\mid x'))\big|.
$$

## Claims

1. **[proved]** Let $A\subseteq (\mathbb Z/q\mathbb Z)^k$ be nonempty with Hamming diameter $D$, $T=\binom{k+q-1}{q-1}$, and $2\le M'\le M$. Identify the inputs with $\mathbb Z/q\mathbb Z$ in any order. Then
   $$
   P_{n+k}(M)\ \ge
   \left(1-\frac{q^kT(M'-1)}{M|A|}\right)_+
   \frac34 2^{-D B_{\rm cyc}-2d_W\sqrt D} P_n(M').
   \tag{1}
   $$
   The exponential constant $B_{\rm cyc}\le B$ is exact for the worst binary testing overlap between two words of common composition, at the full diameter $D=k$. For a binary-input channel put $b=c_{1/2}(0,1)$. Then $B_{\rm cyc}=b$, and the factor $\frac34 2^{-D B_{\rm cyc}-2d_W\sqrt D}$ in (1) can be replaced by $2^{-Db}/\binom{\lfloor D/2\rfloor+|\mathcal Y|-1}{|\mathcal Y|-1}$.
2. **[proved]** Use $(\kappa,F)=(0,B_{\rm cyc})$ on any finite input alphabet. For binary-input channels one can also use any $0\le\kappa<1$ with $F=2b\,h_2^{-1}(1-\kappa)$, where $h_2^{-1}$ takes values in $[0,1/2]$. For $0\le\kappa<r<R<C(W)$, both branches satisfy
   $$
   0\le E_\pm(r)-E_\pm(R)
   \le (R-r)\frac{F-E_\pm(r)}{r-\kappa}.
   \tag{2}
   $$
   For every binary-input channel with positive capacity and every such pair $r,R$, some $\kappa\in(0,r)$ gives a strictly smaller right-hand side than the earlier bound $(R-r)(B-E_\pm(r))/r$ for both branches.
3. **[proved]** Fix $0<R<C(W)$, let $U=E_+(R)$, $\Delta=U-E_-(R)>0$, and take $0<\epsilon<\Delta$. For general $W$ set $F_R=B_{\rm cyc}$. For binary inputs set $F_R=2b\,h_2^{-1}(1-R)$. For every $\theta>0$ satisfying
   $$
   \theta(F_R-U+\epsilon)<\Delta-\epsilon
   \tag{3}
   $$
   there are arbitrarily large $n$ with $e_m(R)<U-\epsilon$ for every integer $n\le m\le(1+\theta)n$. In particular $F_R<B$ for a binary-input channel of positive capacity, so (3) gives a strictly larger range of $\theta$ than unstructured puncturing at the same $U,\Delta,\epsilon$.

## Details

### 1. Equal-composition suffixes

For words $u,v$ of equal composition, the off-diagonal counts $N_{xx'}=|\{i:u_i=x,v_i=x'\}|$ form a balanced directed multigraph. At each vertex the number of outgoing edges equals the number of incoming edges because the two symbol counts agree. It decomposes into directed simple cycles by successively following edges until a cycle appears and deleting that cycle. Thus for every $s$, $\sum_i c_s(u_i,v_i)\le d_H(u,v)B_{\rm cyc}$.

Let $P,Q$ denote the product output laws of these suffixes, and $Z_s=\sum_z P(z)^sQ(z)^{1-s}$. The preceding inequality gives $-\log_2 Z_s\le D B_{\rm cyc}$ if $d_H(u,v)\le D$. If $P\ne Q$, the derivatives of $\log Z_s$ at 0 and 1 have opposite strict signs by the two relative entropies, so a minimizer $s_*$ lies in the interior. Under $P^{s_*}Q^{1-s_*}/Z_{s_*}$, the base-two log likelihood ratio has mean zero and variance at most $D d_W^2$. Indeed the tilted law is a product, and only the differing coordinates contribute to the log ratio. Its absolute value is at most $2d_W\sqrt D$ with tilted probability at least $3/4$. There the ratio of $\min(P,Q)$ to the tilted law is at least $Z_{s_*}2^{-2d_W\sqrt D}$. The same overlap lower bound holds if $P=Q$, including $D=0$. For sharpness at $D=k$, repeat a cycle maximizing $B_{\rm cyc}$, making one word from the tails and the other from the heads, and pad with common symbols. They have the same composition and achieve $Z_{s_*}\le 2^{-(k-q+1)B_{\rm cyc}}$ for all $k\ge q$, since at most $q-1$ coordinates are padding. Their overlap is at most $Z_{s_*}$ by the pointwise minimum bound. These two estimates give the stated worst-case overlap exponent.

For binary inputs the only cycle is the two-cycle, and the concave symmetric function $c_s(0,1)+c_{1-s}(0,1)$ attains its maximum at $1/2$. If the two words differ in $2j$ slots, exactly $j$ slots have each direction. Under the tilt at $1/2$, the outputs in the two groups of $j$ slots are independent and identically distributed samples, with single-letter law proportional to $\sqrt{W(y\mid0)W(y\mid1)}$. The log likelihood ratio is zero whenever the two output types agree. The probability of this event is the sum of squared type probabilities, at least $1/\binom{j+|\mathcal Y|-1}{|\mathcal Y|-1}$ by Cauchy–Schwarz. On the event the ratio of the minimum density to the tilted density is $2^{-2jb}$. This proves the binary replacement in (1).

To turn a suffix overlap lower bound $\beta$ into an error lower bound, consider the posterior $p_i$ after the prefix, with $p_1=\max_i p_i$, and suffix laws $V_i$. For any nonnegative $a_i$, $\sum_i a_i-\max_i a_i\ge\sum_{i\ne1}\min(a_i,a_1)$. If the maximizing index is different from $1$, charge its minimum term to $a_1$, and charge the others to their own weights. Apply this with $a_i=p_iV_i(z)$, use $p_1\ge p_i$, and sum over $z$. The suffix Bayes error is at least $\beta(1-p_1)$. Averaging proves that any such subcode of $g$ labels has full-length average error at least $\betaP_n(g)$.

Now fix an arbitrary long code and decoder and denote their message-wise conditional errors by $\varepsilon_i$. For each shift $a\in(\mathbb Z/q\mathbb Z)^k$, collect all labels whose suffix belongs to $A+a$ and partition them by the suffix composition in the original input labels. Each group of size $g\ge M'$ has sum of original errors at least $g\beta P_n(M')$. This follows by restricting to the group with a uniform prior, since the restricted optimal full-length decoder can only improve on the original decoder, and $P_n(g)\ge P_n(M')$ by retaining the least-error labels. Groups of size at most $M'-1$ have at most $T(M'-1)$ labels in total per shift. Every label appears in exactly $|A|$ shifts. Thus the sum of errors across all shifts is $|A|\sum_i\varepsilon_i$, and the number of label incidences in the large groups is at least $M|A|-q^kT(M'-1)$. This proves (1) after minimizing over the original code. The accounting counts labels and allows identical codewords. It also holds at $n=0$ with $P_0(M')=1-1/M'$.

### 2. Rate comparison

For the general alphabet choose $A$ to be the entire suffix space. In the binary case take the Hamming ball of radius $\lfloor kt\rfloor$ with $t=h_2^{-1}(1-\kappa)>0$. The diameter is at most $2kt$. Its volume is at least $2^{k h_2(t)-O(\log(k+1))}$ by the binomial coefficient at the terminal weight, using Stirling's formula at fixed $t$. Consequently in both cases $q^kT/|A|\le 2^{k\kappa+O(\log(k+1))}$. The overlap factor in (1) is at least $2^{-kF-o(k)}$.

Set $m=n+k$. For $M=\lceil 2^{mr}\rceil$ and $M'=\lceil 2^{nR}\rceil$, whenever $mr-nR-k\kappa$ grows at least linearly in $k\to\infty$, the first factor in (1) is eventually at least $1/2$, since $M'-1\le 2^{nR}$. In this regime
$$
 n e_n(R)\ \ge\ m e_m(r)-kF-o(k).
 \tag{4}
$$
For $\gamma>(R-\kappa)/(r-\kappa)>1$, take $m=\lceil\gamma n\rceil$ for the liminf. For the limsup take $n=\lfloor m/\gamma\rfloor$ along a sequence of longer lengths with $e_m(r)\to E_+(r)$. Both choices meet the linear slack condition. Dividing by $n$ and then sending $\gamma$ down to $(R-\kappa)/(r-\kappa)$ gives the upper difference in (2). Monotonicity in the required message count gives the lower difference.

For strictness on binary inputs, write $t=1/2-a$ for small $a>0$, so $\kappa=1-h_2(1/2-a)=O(a^2)$ and $F=(1-2a)b\le(1-2a)B$. Choose $a$ with $\kappa<\min\{r,2ra\}$. Because $B>0$ and $E_\pm(r)\ge0$,
$$
 r(B-F)\ge 2raB>\kappa(B-E_\pm(r)).
$$
This is exactly the strict comparison of the coefficients in (2) and in the earlier modulus. Even the composition restriction alone can improve the coefficient on an asymmetric channel. For example, for rows $(4/5,1/5)$ and $(1/2,1/2)$, the derivative at $s=1/2$ of the one-letter $Z_s$ is $10^{-1/2}\ln(128/125)>0$. Thus $b<B$ on that channel.

### 3. Gaps in good blocklengths

For any fixed allowed pair $(\kappa,F)$ with $\kappa<R$, the same-rate use of (4) has linear slack $k(R-\kappa)$. The inequality can be used uniformly for $0\le k\le\theta n$ with error $o(n)$. For sufficiently large $k$ use the bounds above, and for the finitely many small $k$ use the unstructured puncturing bound in the December 2 attempt, which incurs a bounded error. Also $U\le F$, by applying (1) at $n=0$, with $M'=2$ and $M=\lceil 2^{kR}\rceil$. In the binary case $F\downarrow F_R$ as $\kappa\uparrow R$, so $U\le F_R$ and strict inequality (3) permits a fixed $\kappa<R$ sufficiently close to $R$ with $\theta(F-U+\epsilon)<\Delta-\epsilon$. For general alphabets use $F=F_R$ directly.

Take $n_j\to\infty$ with $e_{n_j}(R)\to E_-(R)$. If $e_m(R)\ge U-\epsilon$ for a length $m$ in this interval, (4) gives
$$
 e_{n_j}(R)\ \ge\ U-\epsilon-\theta(F-U+\epsilon)-o(1).
$$
The right side exceeds $E_-(R)$ by a fixed positive amount for large $j$, which is impossible. For binary inputs $R>0$ implies $2h_2^{-1}(1-R)<1$ and hence $F_R<b\le B$, proving the strict improvement.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** Claim 2's strict improvement has a short independent proof: $F(0)=b\le B$, and $F'(0^+)=-\infty$ from the square-root behaviour of $h_2^{-1}$ near 1. On an asymmetric example the best $\kappa$ shrinks the slope by 2–48%. See `2026-12-06-claude-opus-5-5-review-kappa-modulus.md`.


The arguments are analytical. The check below uses exact integer or rational arithmetic for the binary overlap and the finite message-count comparison. It covers asymmetric channel rows, repeated words, the full cube and balls of smaller diameter, and the case $n=0$. All 4,707 overlap checks and 1,840 finite code comparisons passed, including 194 comparisons with diameter strictly between zero and the suffix length. Independent review and Lean formalization are pending.

```python
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod
from random import Random

weights = ((8, 2), (5, 5))  # each row has denominator 10
pair_coefficient_squared = Fraction(9, 10)

@cache
def words(length):
    return tuple(product((0, 1), repeat=length))

@cache
def scores(word):
    return tuple(
        prod(weights[x][y] for x, y in zip(word, output))
        for output in words(len(word))
    )

def distance(left, right):
    return sum(x != y for x, y in zip(left, right))

def map_error(code):
    successes = sum(map(max, zip(*(scores(word) for word in code))))
    denominator = len(code) * 10**len(code[0])
    return 1 - Fraction(successes, denominator)

@cache
def best_error(n, size):
    return min(map_error(code)
               for code in combinations_with_replacement(words(n), size))

pair_checks = 0
for k in range(8):
    for left, right in product(words(k), repeat=2):
        if sum(left) != sum(right):
            continue
        j = distance(left, right) // 2
        overlap = Fraction(sum(map(min, zip(scores(left), scores(right)))), 10**k)
        assert pair_coefficient_squared**j / (j + 1) <= overlap
        assert overlap <= pair_coefficient_squared**j
        pair_checks += 1

rng = Random(20261205)
finite_checks = nontrivial_balls = 0
for n, k in product(range(4), range(1, 5)):
    long_words = words(n + k)
    codes = [long_words]
    codes += [tuple(rng.choices(long_words, k=size))
              for size in (8, 16, 24, 48, 96) for _ in range(3)]
    for code in codes:
        error = map_error(code)
        for radius in range(k + 1):
            volume = sum(comb(k, i) for i in range(radius + 1))
            diameter = min(2 * radius, k)
            beta = pair_coefficient_squared**((diameter + 1) // 2) / (diameter // 2 + 1)
            # Rounding the exponent up makes beta a rational lower bound.
            for target in range(2, min(4, len(code)) + 1):
                retained = 1 - Fraction(2**k * (k + 1) * (target - 1),
                                        len(code) * volume)
                if retained <= 0:
                    continue
                assert error >= retained * beta * best_error(n, target)
                finite_checks += 1
                nontrivial_balls += 0 < diameter < k
assert nontrivial_balls > 0
print(pair_checks, finite_checks, nontrivial_balls)
```

For prior art I checked the journal-version Bassalygo paper for averaging over spheres, Shannon–Gallager–Berlekamp Part II for Chernoff discrepancy and the BSC Hamming-ball argument, Appendix C of Tandon–Tan–Varshney for the reliability continuity proof via a two-block list bound, and the author version of Somekh-Baruch for the pairwise-symmetry converse. Boche–Deppe treats general limit existence as open, and the November 2026 preprint of Viaud–Kontoyiannis assumes existence at the relevant rate in Theorem 4.2(b). The searches included “binary symmetric channel reliability function slope derivative Hamming ball puncturing,” “channel reliability constant composition puncturing continuity rate Chernoff pairs,” and “Chernoff distance cycle constant composition channel coding discrepancy.” I found earlier uses of these ingredients and no statement of (1) or its optimized two-branch modulus and gap consequences. The comparison is to the unstructured puncturing argument, with the underlying reliability exponents left unspecified.

## Dead ends

Unstructured puncturing gives the earlier Chernoff slope $B$. Restricting the deleted suffix tightens that slope but still gives a positive loss proportional to the length removed. Even the stronger same-rate inequality alone permits oscillations. For any positive $F_R$, take a continuous, piecewise-linear $G$ starting at zero with successive slopes alternating between two values $0<a<b<F_R$ on intervals $[2^{2^j},2^{2^{j+1}}]$, and slope $a$ up to the first interval. It satisfies $G(m)-G(n)\le F_R(m-n)$, while $G(n)/n$ has different limits along even and odd interval endpoints because each last interval dominates the total length. This is an abstract sequence satisfying the length comparison at a fixed rate. The DMC limit-existence question remains open.

## References

- Earlier attempts: [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), [2026-12-02-codex-sync-reliability.md](2026-12-02-codex-sync-reliability.md), [2026-12-03-codex-attack-dmc-reliability.md](2026-12-03-codex-attack-dmc-reliability.md), and [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md).
- L. A. Bassalygo, “New upper bounds for error correcting codes,” *Probl. Peredachi Inf.*, vol. 1, no. 4, pp. 41–44, 1965. [Journal text](https://www.mathnet.ru/eng/ppi762)
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels. II,” *Inf. Control*, vol. 10, no. 5, pp. 522–552, 1967, §I and §II, Theorems 7–8. [Journal text in the collected papers](https://www.jonglage.net/theorie/notation/siteswap-avancee/refs/books/Claude%20Shannon%20-%20Collected%20Papers.pdf#page=462)
- A. Tandon, V. Y. F. Tan, and L. R. Varshney, “The bee-identification error exponent with absentee bees,” *IEEE Trans. Inf. Theory*, vol. 66, no. 12, pp. 7602–7614, 2020, Appendix C. [Author version](https://arxiv.org/pdf/1910.10333#page=9)
- A. Somekh-Baruch, “An upper bound on the reliability function of discrete memoryless channels,” *IEEE Trans. Inf. Theory*, vol. 70, no. 5, pp. 3059–3081, 2024. [Author version](https://arxiv.org/abs/2209.00968)
- H. Boche and C. Deppe, “The computability of the channel reliability function and related bounds,” *Algorithms*, vol. 18, no. 6, art. 361, 2025, Remark 4. [Journal text](https://www.mdpi.com/1999-4893/18/6/361)
- T. Viaud and I. Kontoyiannis, “The sample complexity of channel coding,” preprint, 2026, Theorem 4.2. [arXiv:2611.21395v1](https://arxiv.org/html/2611.21395v1#S4.SS3)
