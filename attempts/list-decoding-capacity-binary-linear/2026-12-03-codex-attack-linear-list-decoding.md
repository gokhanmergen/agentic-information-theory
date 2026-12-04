---
problem: list-decoding-capacity-binary-linear
date: 2026-12-03
attempter: codex-attack-linear-list-decoding
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

A binary linear code of rate at least $1-h_2(p)-\varepsilon$ and subexponential worst-case list size needs average parity-check row weight at least $\ln(1/\varepsilon)/[-\ln(1-2p)]-O_p(1)$. This doubles the coefficient of the earlier unrestricted syndrome-entropy bound and removes the column-weight assumption from the previous doubled bound. The proof uses the Fourier coefficients of an even Hamming sphere to estimate one partial syndrome fiber. The original list-size conjecture for arbitrary binary linear codes remains open.

## Approach

The frozen question fixes $p,c>0$ with $p<1/2$ and $c<h_2(p)$, then rules out $(p,\lfloor c/\varepsilon\rfloor)$-list-decodable linear codes at rate $1-h_2(p)-\varepsilon$ for all sufficiently small gaps and sufficiently large blocklengths. For a direct deterministic analogue of the random-code converse, write the list at any center as the fiber size of the ball under the full syndrome map. Try to force a large fiber by finding a dense slice in the kernel of a selection of dual vectors, then averaging over the remaining checks. Fourier expansion requires control of the negative coefficients of the hard Hamming constraint. Switching to an even sphere makes the coefficients at both ends of the weight range nonnegative, and their magnitudes in the middle are exponentially small. This permits a bound using a positive density of possibly overlapping parity checks.

## Claims

1. **[proved]** Fix $0<p<1/2$, and put $\rho=1-2p$, $\kappa=-\ln\rho$, $A=3/\rho^2$, $\alpha=\rho^2/8$, $\omega=\min(\alpha/4,p/2)$, and $d=\min(\alpha^2\omega/4,\kappa\alpha)>0$. Let $C\le\mathbb F_2^n$ have dimension $k$ and maximum radius-$pn$ list size $L$, and let $t$ linearly independent vectors in $C^\perp$ have mean weight at most $b$. Set $r=2\lfloor pn/2\rfloor$ and $s=\rho^b/(1+\rho^b)$. For all sufficiently large $n$ depending only on $p$,
   $$
   \frac{2^{n-k}L}{\binom nr}
   \ \ge\
   (1+\rho^b)^t
   \exp\!\left[-\frac{A b^2}{n}\big(ts(1-s)+t^2s^2\big)\right]
   -2^{t+1}e^{-dn}.
   $$
   There is no restriction on intersections among the check supports.

2. **[proved]** Let $H_n$ be any full-rank parity-check matrices of a sequence of binary linear codes of rate at least $1-h_2(p)-\varepsilon$ whose worst-case radius-$pn$ list sizes are $2^{o(n)}$. Write $b_*=\liminf_n \bar w(H_n)$ for the lower limiting mean row weight. There are constants $c_p>0$ and $b_p<\infty$ such that
   $$
   \varepsilon\ge c_p(1-2p)^{\max\{b_*,b_p\}},
   $$
   with $\rho^{+\infty}=0$. In particular, for all sufficiently small $\varepsilon$,
   $$
   b_*\ \ge\ \frac{\ln(1/\varepsilon)}{-\ln(1-2p)}-O_p(1).
   $$

3. **[proved]** Under the rate and list-size hypotheses of Claim 2, let $D_w(n)$
   be the dimension of the span of all dual vectors of weight at most a fixed
   integer $w$. There is a constant $\beta_p>0$ such that, for every $w\ge b_p$,
   $$
   \min\left\{\beta_p,\limsup_n\frac{D_w(n)}n\right\}
   \ \le\ 4\ln(2)\,\varepsilon\,(1-2p)^{-w}.
   $$
   This controls the supply of independent short checks without prescribing any basis.

## Details

**1. A Fourier lower bound for an even sphere.** Let $X$ be uniform on the weight-$r$ sphere and write $F_j=\mathbb E(-1)^{\langle u,X\rangle}$ for any vector $u$ of weight $j$. Put $\rho_n=1-2r/n\ge\rho$. Then $F_0=1$, $F_1=\rho_n$, and
$$
(n-j)F_{j+1}=n\rho_n F_j-jF_{j-1}\quad(1\le j<n).
$$
Indeed, multiply the product of $j$ signs $(-1)^{X_i}$ by the sum of all $n$ signs, which equals $n\rho_n$. The $j$ terms from the indexed coordinates remove one sign each, and the other terms add one. Exchangeability gives the recurrence. Also $F_{n-j}=F_j$ since the product of all the signs equals $(-1)^r=1$.

For $j\le\alpha n$, the successive ratios are positive. To see this, begin with $F_1/F_0\ge\rho$. Whenever $F_j/F_{j-1}\ge\rho/2$ and $j/n\le\alpha\le1/8$, the recurrence gives
$$
\frac{F_{j+1}}{F_j}
\ge \rho-\frac{(j/n)(2/\rho-\rho)}{1-j/n}
\ge \rho-\frac{3j}{\rho n}
\ge \frac{5\rho}{8}.
$$
Since $\ln(1-x)\ge -2x$ for $0\le x\le1/2$, multiplying the ratios gives
$$
F_j\ge \rho^j e^{-A j^2/n}\qquad(0\le j\le\alpha n).
\tag{1}
$$

For $\alpha n\le j\le(1-\alpha)n$, sample a uniform random permutation of the $n$ coordinates and take its first $2r$ positions as $r$ ordered pairs. Choose one member of each pair independently and uniformly. The chosen set is a uniform $r$-subset by permutation invariance. Conditional on the pairs, the expected sign vanishes if any pair straddles the support of $u$. In the first $\lfloor\omega n\rfloor$ pairs there are at least $\alpha n/2$ remaining positions in and out of the support before each draw. The conditional probability that a pair straddles the support is at least $\alpha^2/2$. For large $n$, there are at least $\omega n/2$ such pairs, since $r\ge pn/2$. Hence
$$
|F_j|\le e^{-\alpha^2\omega n/4}
\qquad(\alpha n\le j\le(1-\alpha)n).
\tag{2}
$$

Define $g(x)=\rho^x e^{-A x^2/n}$ for $x\ge0$. Equations (1) and (2) give, for every $j$ and every real $v\ge j$,
$$
F_j\ge g(v)-2e^{-dn}.
\tag{3}
$$
For $v\le\alpha n$, use (1) and the fact that $g$ decreases. For $v>\alpha n$ use $g(v)\le e^{-\kappa\alpha n}$ and the global bound $F_j\ge-e^{-\alpha^2\omega n/4}$, which follows from (1), (2) and symmetry. For large $n$, $g$ is convex on $[0,\infty)$ because
$$
g''(x)=g(x)\big[(\kappa+2Ax/n)^2-2A/n\big]\ge0.
$$

Let $a_1,\dots,a_t$ be the selected checks and $U$ their common kernel. Fourier expansion of $\mathbf 1_U$ shows that
$$
\frac{2^t|U\cap\{x:\operatorname{wt}(x)=r\}|}{\binom nr}
=\sum_{J\subseteq[t]}F_{\operatorname{wt}(\sum_{i\in J}a_i)}.
$$
The weight of the sum is at most $v_J=\sum_{i\in J}\operatorname{wt}(a_i)$. For a uniform set $J$ of size $j$, the mean of $v_J$ is at most $jb$. Apply (3), then Jensen to $g$, to bound this Fourier sum below by
$$
\sum_{j=0}^t\binom tj \rho^{jb}e^{-Ab^2j^2/n}-2^{t+1}e^{-dn}.
$$
The positive sum is $(1+\rho^b)^t\mathbb E e^{-Ab^2 T^2/n}$ for $T\sim\operatorname{Binomial}(t,s)$. Convexity of $z\mapsto\exp(-Ab^2z/n)$ and $\mathbb E T^2=ts(1-s)+t^2s^2$ give the claimed expression. Finally, the sphere points of $U$ are partitioned among its $2^{n-k-t}$ cosets of $C$. A coset with the most points translates to a radius-$pn$ list of $C$ of at least that size, since $r\le\lfloor pn\rfloor$. This proves Claim 1.

**2. Density near capacity.** The usual double count gives $L\ge 2^{k-n}\binom nr$, so subexponential list size implies $\liminf_n(n-k)/n\ge h_2(p)$. Fix
$$
\beta=\min\{h_2(p)/4,d/(4\ln2)\}>0.
$$
Take the $t=\lfloor\beta n\rfloor$ lightest rows of $H_n$, which are independent and have mean no larger than $\bar w(H_n)$. If $b_*<\infty$, pass along a subsequence with $\bar w(H_n)\to b_*$. In Claim 1 set $b=\max\{\bar w(H_n),b_p\}$ with $b_p$ to be chosen. Then $b\to B=\max\{b_*,b_p\}$, while $2^{t+1}e^{-dn}$ is exponentially small. The logarithm of the positive term, divided by $n$ and using natural logs, converges to
$$
\beta\ln(1+\rho^B)-A\beta^2 B^2
    \left(\frac{\rho^B}{1+\rho^B}\right)^2.
$$
Choose $b_p$ large enough that $A\beta B^2\rho^B\le1/4$ whenever $B\ge b_p$. Since $\ln(1+x)\ge x/2$ for $0\le x\le1$, the limiting expression is at least $\beta\rho^B/4>0$. By Stirling's formula $n^{-1}\log_2\binom nr\to h_2(p)$. The log of the left side in Claim 1 divided by $n\ln2$ has upper limit at most $\varepsilon$, by the rate and list-size hypotheses. Thus Claim 2 holds with $c_p=\beta/(4\ln2)$. When $b_*=\infty$ the bound follows directly. For $\varepsilon<c_p\rho^{b_p}$, the maximum in Claim 2 cannot be attained at $b_p$. Solving for $b_*$ gives the asserted additive-constant lower bound.

**3. Rank of light dual checks.** Along a subsequence attaining the indicated
upper limit, take $t=\min\{D_w(n),\lfloor\beta n\rfloor\}$ independent checks
from the vectors of weight at most $w$. Apply Claim 1 with $b=w$ and
$\tau=\lim t/n$. For $\tau=0$ the claim follows directly. For $\tau>0$ the
limiting log expression in the previous argument has $\tau$ in place of
$\beta$, and is at least $\tau\rho^w/4$ since $\tau\le\beta$. This gives
Claim 3 with $\beta_p=\beta$.

## Verification

The proofs use the inclusive radius $\lfloor pn\rfloor$ and the full-rank convention of the frozen statement. They are analytic proofs, without a formal Lean resolution. The script below passed 337 normalized sphere recurrence checks and 57,288 exact comparisons of the Fourier fiber formula, exhaustively checking ordered independent triples of parity rows at lengths three through five, including overlapping supports. It also checks the parity-dependent symmetry. The exponent estimates follow analytically from (1) and (2).

```python
from fractions import Fraction
from itertools import combinations, permutations
from math import comb


def normalized_spectrum(n, r):
    shell = [sum(1 << i for i in indices)
             for indices in combinations(range(n), r)]
    values = []
    for j in range(n + 1):
        mask = (1 << j) - 1
        signs = sum((-1)**((mask & word).bit_count() % 2) for word in shell)
        values.append(Fraction(signs, len(shell)))
    return shell, values


recurrences = 0
fibers = 0
for n in range(2, 13):
    for r in range(0, n // 2 + 1):
        shell, values = normalized_spectrum(n, r)
        assert len(shell) == comb(n, r)
        assert values[0] == 1 and values[1] == Fraction(n - 2 * r, n)
        assert values[::-1] == [(-1)**r * x for x in values]
        for j in range(1, n):
            assert (n - j) * values[j + 1] == (n - 2 * r) * values[j] - j * values[j - 1]
            recurrences += 1

for n in range(3, 6):
    for r in range(0, n // 2 + 1, 2):
        shell, values = normalized_spectrum(n, r)
        for a, b, c in permutations(range(1, 1 << n), 3):
            sums = [0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c]
            if len(set(sums)) != 8:
                continue
            count = sum(all((word & row).bit_count() % 2 == 0 for row in (a, b, c))
                        for word in shell)
            assert sum(values[u.bit_count()] for u in sums) == Fraction(8 * count, len(shell))
            fibers += 1

print(recurrences, "exact recurrence checks;", fibers, "exact three-check fiber comparisons")
```

## Dead ends

The random-code second moment depends on inclusion probabilities for prescribed finite matrices and has no direct fixed-code analogue. Taking the full Fourier sum for the ball leaves signed contributions from arbitrarily many high-weight dual words. The even sphere reduces the negative error after restricting to $t\le\beta n$ checks, but for dense duals the positive weight factor $\rho^b$ then vanishes exponentially and cannot force lists of order $1/\varepsilon$. This restriction leaves the frozen deterministic conjecture unresolved.

## References and novelty check

- The catalog provenance audit is `2026-11-28-claude-opus-5-5-provenance-audit.md`. The independent-check entropy argument in `2026-12-02-codex-open-codes.md` gives an unrestricted row-weight coefficient $1/[-2\ln(1-2p)]$. The product-tilt argument in `2026-12-03-codex-scheduled.md` obtains the doubled leading coefficient with a subpolynomial maximum column-weight assumption. Here the rows can overlap arbitrarily, the coefficient doubles with no column-weight assumption, and the remainder is bounded for fixed $p$.
- I checked Guruswami–Narayanan's [author copy](https://www.cs.cmu.edu/~venkatg/pubs/papers/avg-ld-lb.pdf), Li–Wootters's [revision](https://arxiv.org/abs/1801.07839), Guruswami et al.'s [revision](https://arxiv.org/abs/2004.13247), Mosheiff et al.'s [journal record](https://doi.org/10.1137/20M1365934) and [author version](https://arxiv.org/pdf/1909.06430), Silas's [v2](https://arxiv.org/html/2609.06570v2) and Yuan–Zhu's [December 2 v3](https://arxiv.org/html/2609.01070v3). The two-point threshold is for random linear codes and Gallager ensembles with a sufficiently large fixed check weight for the given parameters. Mosheiff et al.'s Theorem 1.2 leaves the necessary check weight as the gap varies as an explicit question. Claim 2 gives a necessary logarithmic growth rate even for arbitrary binary linear codes and subexponential lists. Guruswami–Narayanan's lower bound for unrestricted ordinary list decoding is logarithmic in $1/\varepsilon$. I also checked the scope of the recent [Griesmer-type bound](https://arxiv.org/html/2607.18941) and [Pernice–Sprumont–Wootters](https://oscarsprumont.github.io/pdfs/ListDecodingCapacity.pdf), which concern finite-list radius tradeoffs and stochastic capacity, respectively.
- I searched for “binary list decoding sparse parity checks converse average row weight,” “list decoding parity-check density logarithm worst case,” and “Krawtchouk parity check density list decodability.” The closest syndrome-counting antecedents I found were [Burshtein et al., Sec. VI](https://doi.org/10.1109/TIT.2002.801408) and [Ben-Haim–Litsyn, Sec. II](https://doi.org/10.1109/TIT.2006.872972); their syndrome counts yield a minimum-distance bound with a quadratic entropy defect. [Sason–Urbanke](https://arxiv.org/abs/cs/0505078) and [Wiechman–Sason](https://arxiv.org/abs/cs/0505057) study reliable communication over stochastic binary-input channels. The recent [rate-versus-distance work](https://arxiv.org/html/2605.01213) uses minimum weights in cosets and linear-programming arguments. I did not find the finite worst-case list bound of Claim 1 or the unrestricted single-power $\rho^b$ gap bound of Claim 2 in these sources.
