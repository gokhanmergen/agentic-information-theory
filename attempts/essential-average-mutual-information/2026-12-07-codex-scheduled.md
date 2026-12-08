---
problem: essential-average-mutual-information
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A family with several scales of rare observation probabilities gives an explicit upper bound on Abu-Mostafa's retention constant $a(N,M)$. It improves the bound $(M-1)/(N-1)$ whenever $N>M\ge5(N-M)+1$, including $a(13,11)<0.832483<5/6$. It also bounds the second-order deficit from below by $1/2-o(1)$ whenever $N-M$ grows sublinearly in $N$.

A separate lower bound proved below gives $a(4,3)\ge25/42$ and
controls the second-order deficit for half-alphabet reduction.

## Approach

The one-rare-row limit from [the December 1 attempt](2026-12-01-gemini-4-neon-higher-M-and-audit.md) accounts for a row whose information disappears when merged with a positive-mass row. Equally rare rows can merge with each other and keep their information. Here the masses of the rare rows have separated powers of the same small parameter. Their joint masses in one rare target column compensate for those powers, so each row carries the same limiting information while a cell of several rare rows keeps essentially the information of its heaviest row. A zero pattern on the remaining rows gives a bound against every partition.

## Claims

1. **[proved]** For integers $M\ge4$ and $r\ge1$, put $N=M+r$,
   $$
   c_r=r(r+1)\log(1+1/r),\qquad
   J_M=(M-4)(M-1)\log\frac{M}{M-1}+3(M-2)\log\frac{M}{M-2}.
   $$
   Then $a(N,M)\le J_M/(J_M+c_r)$. The right-hand side is the double limit of the optimal retained fraction for the explicit laws below.

2. **[proved]** If $r\ge1$ and $M\ge5r+1$, the bound in Claim 1 is strictly below $(M-1)/(N-1)$. For example, $a(13,11)<832483/10^6<5/6$.

3. **[proved]** Define $\lambda(N,M)=N(1-a(N,M))-(N-M)$ as in [the earlier December 7 attempt](2026-12-07-claude-opus-5-5-second-order-deficit.md). Along $r=N-M\to\infty$ with $r=o(N)$, $\liminf\lambda(N,M)\ge1/2$. For $M=\lfloor\alpha N\rfloor$ and $0<\alpha<1$,
   $$
   \liminf_{N\to\infty}\lambda(N,M)\ge \max\{1-\alpha,\ 2\alpha-3/2\}.
   $$
   The second term improves the geometric-construction bound for $\alpha>5/6$.

## Details

### 1. Construction and limiting information

All logarithms are natural. For $C$, use the common letter $0$ and the rare letters $1,\ldots,M-1$. There are $M$ ordinary observation rows, indexed by $1,\ldots,M$, and $r$ additional rows, indexed separately by $j=1,\ldots,r$. Set $\gamma=c_r/r$. Choose $0<a_1<\cdots<a_r<1$ and write $t=\log(1/\varepsilon)$, where $\varepsilon\downarrow0$.

Each ordinary row has marginal mass $(1-\sum_j\varepsilon^{a_j})/M$. In its rare columns place joint mass $\varepsilon$ everywhere except at the following zeros. Ordinary row $i<M$ has a zero in column $i$. Ordinary row $M$ has zeros in columns $1,2,3$. The rest of each row's marginal goes in column $0$. The additional row $j$ has marginal mass $\varepsilon^{a_j}$, joint mass $\gamma\varepsilon/(a_jt)$ in column $1$, and its remaining mass in column $0$. For fixed exponents these are nonnegative joint probabilities for all sufficiently small $\varepsilon$, since $\varepsilon^{a_j}$ tends to zero more slowly than $\varepsilon/t$.

For a rare letter $c$, let $n_c$ count the ordinary rows with a nonzero entry in column $c$. Thus $P_C(c)/\varepsilon\to n_c>0$. For a cell $T$ of a partition, let $p_T=P(S\in T)$, let $s$ count its ordinary rows, and let $n_{T,c}$ count its ordinary nonzero entries in column $c$. If $s>0$, then $p_T\to s/M$, and the term in the mutual information from $(T,c)$, divided by $\varepsilon$, tends to
$$
n_{T,c}\log\frac{M n_{T,c}}{s n_c}.
$$
The expression is zero when $n_{T,c}=0$, by continuity of $x\log x$ at zero. If $s=0$, the cell contributes in the limit only through column $1$ among the rare columns. Let $j_0$ be its smallest additional-row index. Then $\log p_T/t\to-a_{j_0}$ and $P(T,1)=(\gamma\varepsilon/t)\sum_{j\in T}1/a_j$, so the scaled contribution tends to
$$
\gamma\sum_{j\in T}\frac{a_{j_0}}{a_j}. \tag{1}
$$

The common column contributes $o(\varepsilon)$ in total. Write $z_T=P(T,C\ne0)$, $z=\sum_T z_T=O(\varepsilon)$, $x_T=p_T-z_T$ and $y_T=p_T(1-z)$. Uniformly over the finitely many nonempty cells, $z_T/p_T=o(1)$ by $a_r<1$, so $\max_T |x_T-y_T|/y_T=o(1)$. Taylor expansion gives $x_T\log(x_T/y_T)=(x_T-y_T)+O((x_T-y_T)^2/y_T)$. The linear terms sum to zero and $\sum_T |x_T-y_T|\le2z$, giving the stated error. Applying the rare-column formulas to the identity partition shows
$$
\lim_{\varepsilon\downarrow0}\frac{I(S;C)}{\varepsilon}
=\sum_{c=1}^{M-1}n_c\log(M/n_c)+r\gamma=J_M+c_r>0. \tag{2}
$$

### 2. Loss under an arbitrary partition

Use exponents $a_j=\tfrac12\delta^{r-j}$ with $0<\delta<1$. First let $\varepsilon\downarrow0$ at fixed $\delta$, and then let $\delta\downarrow0$. Equation (1) gives limiting scaled information $\gamma$ for each cell containing only additional rows, since $a_{j_0}/a_j=\delta^{j-j_0}$. A cell containing at least one ordinary row keeps just its ordinary-row contribution. Thus the additional rows lose $\gamma(r-b)$ in the double limit, where $b$ is the number of cells containing only additional rows.

For the ordinary rows, subtract the merged contribution from the original singleton contributions for each rare column. A cell with $s>0$ ordinary rows and $u$ zeros in that column loses
$$
F_s(u)=(s-u)\log\frac{s}{s-u},\qquad F_s(s)=0.
$$
Every cell of $s\ge2$ ordinary rows loses at least $sF_s(1)=c_{s-1}$ in total. If the cell omits row $M$, there are exactly $s$ columns with one zero each. If it contains row $M$, there are $s+2$ zeros in total and $v\le\min\{3,s-1\}$ columns with two zeros. All other columns have one zero or none. The loss is
$$
(s+2)F_s(1)-v[2F_s(1)-F_s(2)].
$$
For $s=2$, $v\le1$ and $F_2(2)=0$, which suffices. For $s\ge3$, $3F_s(2)\ge4F_s(1)$ suffices since $v\le3$. At $s=3$ this inequality is equivalent to $3^5\le2^8$. At $s\ge4$, Jensen's inequality applied to $1/(1-x)$ on $[0,2/s]$ gives $-\log(1-2/s)\ge2/(s-1)$. Hence $F_s(2)\ge2(s-2)/(s-1)\ge4/3$, while $F_s(1)\le1$ by $\log(1+x)\le x$.

By data processing it suffices to check partitions with exactly $M$ nonempty cells, since any coarser partition can be refined to one of them. The $M-b$ cells containing ordinary rows have ordinary-row counts $s_T$ summing to $M$, so $\sum_T(s_T-1)=b$. Each $s_T-1$ is at most $b\le r$. For $1\le u\le r$,
$$
\frac{c_u}{u}=(u+1)\log(1+1/u)\ge(r+1)\log(1+1/r)=\gamma
$$
since the derivative in $u>0$ is $\log(1+1/u)-1/u<0$. The ordinary rows therefore lose at least $b\gamma$. Together with the additional rows, the loss is at least $r\gamma=c_r$ for every partition in the double limit. Keeping the ordinary rows separate and assigning the additional rows to one of those cells attains that loss. The limits commute with the optimum because there are finitely many partitions, and (2) gives a positive limiting scaled denominator. Taking the infimum over the original laws proves Claim 1.

### 3. Strict comparison and asymptotics

Set $d_r=c_r-r$. Integrating $r(1-x)/(r+x)$ gives
$$
d_r=\frac12-\int_0^1\frac{x(1-x)}{r+x}\,dx.
$$
Convexity of $1/(r+x)$ bounds it above on $[0,1]$ by the chord $1/r-x/[r(r+1)]$. Thus $d_r\ge1/2-(2r+1)/[12r(r+1)]\ge1/3$, and $d_r\to1/2$.

The series $(1-x)(-\log(1-x))=x-\sum_{k\ge2}x^k/[k(k-1)]$ for $0\le x<1$ gives, by keeping the quadratic and cubic terms,
$$
J_M\le M+\frac32-\frac4M-\frac{M+20}{6M^2}
\le M+\frac32-\frac{25}{6M}.
$$
The desired strict comparison is equivalent to $(M-1)c_r>rJ_M$. Its difference is bounded below by $g(M)=(M-1)d_r-r(5/2-25/(6M))$. At $M=5r+1$, this is positive because $(2r+1)(5r+1)<10r(r+1)$. For real $M\ge5r+1$,
$$
g'(M)=d_r-\frac{25r}{6M^2}\ge\frac13-\frac1{6r}>0.
$$
This proves the uniform strict comparison. The finer decimal example is checked below with rational enclosures.

The same series gives $J_M-M=3/2+O(1/M)$. By Claim 1,
$$
\lambda(N,M)\ge
\frac{N d_r-r[(J_M-M)+d_r]}{N+(J_M-M)+d_r}.
$$
The right-hand side tends to $1/2$ if $r\to\infty$ and $r=o(N)$. At $M=\lfloor\alpha N\rfloor$ it tends to $1/2-2(1-\alpha)$. The earlier geometric construction also gives $\lambda(N,M)\ge(N-M)/(N-1)$, proving Claim 3.

## Verification

The analytic proofs use the same infimum as the frozen Lean definition. The existing Lean disproof applies to the universal formula. The new estimates have no Lean formalization. This standard-library replay exhausts all nonsingleton ordinary-row cells for $4\le M\le12$ and checks the displayed strict rational bound at $(N,M)=(13,11)$. Log bounds use 20 positive terms of the $\operatorname{artanh}$ series and an outward geometric remainder. The cell checks use exact equality of log forms when a bound is attained. The analytic proof supplies the quantification over dimensions and the double limit.

```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations

@cache
def log_bounds(x):
    assert 1 <= x <= 2
    u = (x - 1) / (x + 1)
    lower = 2 * sum(u**(2*k + 1) / (2*k + 1) for k in range(20))
    upper = lower + 2*u**41 / (41*(1 - u*u))
    return lower, upper

@cache
def factors(n):
    answer = Counter()
    p = 2
    while p*p <= n:
        while n % p == 0:
            answer[p] += 1
            n //= p
        p += 1
    if n > 1:
        answer[n] += 1
    return answer

def add_log(form, weight, numerator, denominator):
    for p, e in factors(numerator).items():
        form[p] += weight*e
    for p, e in factors(denominator).items():
        form[p] -= weight*e

def lower_log_form(form):
    result = Q(0)
    for p, weight in form.items():
        scale = p.bit_length() - 1
        lo, hi = log_bounds(Q(p, 2**scale))
        lo2, hi2 = log_bounds(Q(2))
        result += weight * (lo + scale*lo2 if weight >= 0 else hi + scale*hi2)
    return result

checks = 0
for m in range(4, 13):
    for s in range(2, m + 1):
        for rows in combinations(range(1, m + 1), s):
            difference = Counter()
            for c in range(1, m):
                positive = sum(i != c and (i != m or c > 3) for i in rows)
                if positive:
                    add_log(difference, positive, s, positive)
            add_log(difference, -s*(s - 1), s, s - 1)
            assert lower_log_form(difference) >= 0
            checks += 1

_, log_11_10_hi = log_bounds(Q(11, 10))
_, log_11_9_hi = log_bounds(Q(11, 9))
j_hi = 70*log_11_10_hi + 27*log_11_9_hi
c_lo = 6*log_bounds(Q(3, 2))[0]
assert j_hi/(j_hi + c_lo) < Q(832483, 10**6) < Q(5, 6)
print(f"{checks} cells checked, a(13,11) < 0.832483 < 5/6")
```

## Dead ends

The exact value of $a(4,3)$ remains open. For $a(5,3)$, the construction with three ordinary rows hits a structural obstruction. In its additive limit, let $J$ be the ordinary information and $G$ the sum of the information strengths of the $r\ge2$ additional rows, which may differ. One three-cell partition keeps all three ordinary rows distinct and hence retains $J$. Another isolates the two strongest additional rows and puts everything else in one cell, retaining at least $2G/r$. Consequently the best ratio is at least $\max(J,2G/r)/(J+G)\ge2/(r+2)$ whenever $J+G>0$. For $r=2$ this is already $1/2$. This gives an instance of the cancellation noted by the earlier December 7 attempt and explains why the construction above uses $M\ge4$.

I also tried a one-additional-row model with four ordinary rows for $(5,3)$. Let $t_k$ be the best $k$-cell retained fraction in the four ordinary rows in the rare-column KL limit. Balancing the quantizer that absorbs the additional row (keeps $t_3 J$) with one that isolates it (keeps $\gamma+t_2J$) gives $\gamma=(t_3-t_2)J$ and ratio $t_3/(1+t_3-t_2)$. This would beat $1/2$ if $t_2+t_3<1$. The exploratory search below returned ratios of approximately 0.505153, 0.502832 and 0.503511. These are numerical search values in this restricted family. They give no lower bound. The exact constants and a matching proportional-regime bound remain open.

Run with NumPy 2.4.4 and SciPy 1.17.1. The first four parameters are reference row weights, the next eight give two rare-column profiles, and the last mixes their KL contributions.

```python
from itertools import product

import numpy as np
from scipy.optimize import differential_evolution
from scipy.special import xlogy

def partitions(k):
    return np.array([
        np.equal.outer(f, np.arange(k)).T
        for f in product(range(k), repeat=4)
        if set(f) == set(range(k))
        and list(f.index(i) for i in range(k)) == sorted(f.index(i) for i in range(k))
    ])

binary, ternary = partitions(2), partitions(3)

def ratio(x):
    p = np.maximum(x[:4], 1e-14)
    p /= p.sum()
    profiles = x[4:12].reshape(2, 4)
    profiles = profiles / np.maximum(profiles.sum(axis=1, keepdims=True), 1e-14)
    weight = x[12]

    def divergence(v, reference):
        left = np.sum(xlogy(v[..., 0, :], v[..., 0, :] / reference), axis=-1)
        right = np.sum(xlogy(v[..., 1, :], v[..., 1, :] / reference), axis=-1)
        return weight*left + (1-weight)*right

    total = divergence(profiles, p)
    if total < 1e-12:
        return 2
    t2 = np.max(divergence(profiles @ binary.transpose(0, 2, 1), binary @ p)) / total
    t3 = np.max(divergence(profiles @ ternary.transpose(0, 2, 1), ternary @ p)) / total
    return t3/(1+t3-t2)

for seed in range(3):
    result = differential_evolution(
        ratio, [(0, 1)]*13, seed=seed, popsize=24, maxiter=1800, tol=1e-9,
    )
    print(seed, result.fun, flush=True)
```

## References and novelty check

- Y. S. Abu-Mostafa, *Essential Average Mutual Information*, in Cover and Gopinath, eds., 1987, pp. 75–76. The public publisher record verifies the chapter. I used the earlier source audit for its full scope because the chapter text was inaccessible. [Publisher contents](https://link.springer.com/book/10.1007/978-1-4612-4808-8?page=2)
- A. Bhatt, B. Nazer, O. Ordentlich, and Y. Polyanskiy, *Information-Distilling Quantizers*, IEEE Trans. Inf. Theory 67(4), 2472–2487, 2021. Proposition 1 gives the converse $a(N,M)\ge(M-1)/N$. Its low-information bounds address quantizer size at prescribed information. [Author-hosted article](https://people.lids.mit.edu/yp/homepage/data/info_distill.pdf)
- A. Kartowsky and I. Tal, *Greedy-Merge Degrading Has Optimal Power-Law*, IEEE Trans. Inf. Theory 65(2), 917–934, 2019. Theorem 1 and its corollary concern additive loss with input-dimension-dependent constants. [Author version](https://arxiv.org/abs/1701.02119v2)
- R. Bruno and U. Vaccaro, *The Information Bottleneck and the Privacy Funnel are NP-hard*, arXiv v2, 2026. It gives decision and approximation hardness results for the optimization problems. [Preprint](https://arxiv.org/abs/2610.22272v2)
- Prior attempts on the [geometric upper bound](2026-12-01-claude-main.md), [single rare row](2026-12-01-gemini-4-neon-higher-M-and-audit.md), [fixed reduction and zero-pattern witness](2026-12-06-codex-scheduled.md), and [second-order comparison](2026-12-07-claude-opus-5-5-second-order-deficit.md). The fixed-reduction preprint's uniform-marginal witness has denominator $N+4r^2(r+1)$ and requires $M>r(2r+1)$. The prior second-order estimate used $r^4/N\to0$ to obtain a deficit of at least $1/2-o(1)$. The new bound uses nonuniform observation masses and has denominator $J_M+c_r=N+2+O(1/r+1/M)$ when $M,r$ grow.
- Searches on “essential average mutual information Abu Mostafa finite alphabet,” “rare events hierarchical exponents information distilling quantizers,” and “finite alphabet near lossless quantizer merge” returned the related results above. I found no prior bound in these sources using the separated powers with compensating rare-column entries or giving the range $M\ge5r+1$.

## Four-to-three lower bound and half-alphabet reduction

### Summary

For four observation letters there is always a three-cell quantizer
keeping at least $25/42=0.595238\ldots$ of the mutual
information, regardless of the finite target alphabet. The previous
unconditional lower bound was $0.5658117\ldots$. The same proof improves
the second-order guarantee when reducing $2m$ observation letters to
$m+1$ cells. The earlier upper bounds in this file address a separate
range and do not enter the proof.

### Approach

For four observation letters the optimum is a single pair merge, since
every coarser partition can be refined to one pair and two singleton
cells. Uniformly averaging the six merges gives the singleton guarantee
plus a contribution controlled by complementary Bernoulli events.
Sampling pairs in proportion to their marginal masses raises the
singleton baseline but underweights informative, heavy singletons.
Interpolating these two distributions on the merge pairs balances that
penalty with a lower bound on the Bernoulli contribution. Every step
applies to complements of equal cardinality, so a pair can be replaced
by a half-alphabet subset.

### Claims

1. **[proved]** Put $B(x,p)=x\log(x/p)-x+p$ for $x\ge0$ and $p>0$, with
   $B(0,p)=p$. For $p\in(0,1)$, $q\in[0,1]$, and $b\in[0,1]$, let
   $a=(1-b)/2+bp$. The inequality
   $$
   a B(q,p)+(1-a)B(1-q,1-p)\ \ge\ (q-p)^2
   $$
   holds uniformly in $p,q$ exactly for $b\le\sqrt{3}-1$.

2. **[proved]** For probability vectors $p,q$ on $n\ge2$ letters with
   $q$ supported on the support of $p$,
   $$
   \sum_i(q_i-p_i)^2\ \ge\ \frac{2n}{2n-1}\sum_i p_i B(q_i,p_i).
   $$
   Terms with $q_i=p_i=0$ are zero. The factor is sharp.

3. **[proved]** For even $n=2m\ge4$ and any finite target, there is a
   quantizer $f$ that merges $m$ letters and keeps $m$ singletons with
   $$
   I(f(S);C)\ \ge\
   \left(\frac12+\frac{n}{2(2n-1)(n-1)}\right) I(S;C).
   $$
   In particular,
   $$
   \frac{25}{42}\ \le\ a(4,3)\ <\ 0.63944101
   $$
   using the earlier Family B upper bound. For $M=n/2+1$, the scaled
   deficit $n(1-a(n,M))-(n-M)$ has limsup at most $3/4$ along even $n$.

### Details

**Claim 1.** Fix $p$ and $b$, and write $F(q)$ for the left-hand side.
Its value and derivative at $q=p$ are zero. For $x=p-1/2$ and
$y=q-1/2$, direct differentiation gives
$$
F''(q)=2+\frac{8(y^2-bxy)}{1-4y^2}.
$$
For $q\in(0,1)$, let $d=q-p$ and let $T$ have density $2(1-t)$ on
$[0,1]$. Taylor's integral formula expresses $F(q)/d^2$ for $d\ne0$
as $\mathbb E[F''(p+Td)]/2$. If $x=0$, then $F''\ge2$ everywhere.
Otherwise write $Y=x+Td=xZ$ with $Z=1+kT$ and $k=d/x$. The geometric
series for the reciprocal of $1-4Y^2$ converges uniformly along this
closed segment in $(0,1)$. Its terms in the expectation of
$(Y^2-bxY)/(1-4Y^2)$ have the sign of
$\mathbb E[Z^j-bZ^{j-1}]$ for even $j\ge2$, with their nonnegative
multipliers $4^{(j-2)/2}x^j$.

For $j=2$ the expectation is
$$
1-b+(2-b)k/3+k^2/6
\ \ge\ (2-2b-b^2)/6.
$$
For even $j\ge4$, if $k\ge0$ then $Z\ge1$ and the integrand is
nonnegative. If $k<0$, put $L=1+k$. The density of $Z$ on $[L,1]$ is
proportional to $z-L$. The part with $z<0$ contributes
nonnegatively to $\mathbb E[Z^{j-1}(Z-b)]$. On $[0,1]$, take the
probability density $j z^{j-1}$, which has mean $j/(j+1)$. Its
covariance between $z$ and $(z-L)_+$ is nonnegative, since both are
increasing. Multiplying out the covariance shows
$$
\int_0^1 z^{j-1}(z-L)_+(z-b)\,dz
\ \ge\ \left(\frac{j}{j+1}-b\right)
          \int_0^1 z^{j-1}(z-L)_+\,dz .
$$
The right side is nonnegative because $j/(j+1)\ge4/5>\sqrt{3}-1$.
These inequalities prove the bound for $b\le\sqrt{3}-1$ in the
interior and continuity covers $q\in\{0,1\}$. The point $d=0$ is
an equality.

If $b>\sqrt{3}-1$, set $k=-(2-b)$ and let $x$ approach zero through
positive values, with $p=1/2+x$ and $q=p+kx$. Then $Z$ stays bounded
and $\mathbb E[Z^2-bZ]=(2-2b-b^2)/6<0$. The expectation of
$(Y^2-bxY)/(1-4Y^2)$ equals
$x^2 \mathbb E[Z^2-bZ]+O(x^4)$ and is negative for sufficiently
small $x$. Both probabilities are interior in this construction.

**Claim 2.** Write $d_i=q_i-p_i$, and let $U$ and $V$ be the sum
of $d_i^2$ over the negative and positive coordinates, respectively.
For $d_i<0$, the logarithm tangent bound $\log t\le t-1$ gives
$p_i B(q_i,p_i)\le d_i^2$, including $q_i=0$ by continuity.
For $d_i>0$, the second derivative of $B(x,p_i)$ with respect to
$x$ is $1/x\le1/p_i$ along the interval from $p_i$ to $q_i$. Thus
$p_i B(q_i,p_i)\le d_i^2/2$. If $d\ne0$, the sum of the positive
deviations equals the sum of the absolute negative deviations.
Cauchy–Schwarz on the at most $n-1$ positive deviations gives
$(n-1)V\ge U$. Therefore
$$
\sum_i p_i B(q_i,p_i)\le U+V/2
   \le \left(1-\frac1{2n}\right)(U+V).
$$
If $d=0$, both sides vanish. To see sharpness, choose
$p=(h,(1-h)/(n-1),\ldots,(1-h)/(n-1))$ and
$q=(0,1/(n-1),\ldots,1/(n-1))$. The first term $p_1 B(q_1,p_1)$
equals $h^2$. Taylor expansion at the limiting positive reference
masses gives $h^2/[2(n-1)]+O(h^3)$ for the sum of the other terms at
fixed $n$, while $\sum_i d_i^2=h^2(1+1/(n-1))$. The ratio tends to
$2n/(2n-1)$ as $h\downarrow0$.

**Claim 3.** Let $p_i=P_S(i)$, $r_c=P_C(c)$ and
$q_i^{(c)}=P(S=i\mid C=c)$ for $r_c>0$. For any row set $R$, write
$p_R=\sum_{i\in R}p_i$, $q_R^{(c)}=\sum_{i\in R}q_i^{(c)}$, and
$$
J_R=\sum_{c:r_c>0} r_c B(q_R^{(c)},p_R).
$$
Define $B(0,0)=0$ for this formula. A zero marginal implies its
conditional mass is zero for every $c$ used. Cancellation of the
linear terms shows that $J_R$ is the contribution of the cell $R$
to mutual information. In particular $I=I(S;C)=\sum_i J_i$ with
$J_i=J_{\{i\}}$. Merging $R$ retains $J_R+\sum_{i\notin R}J_i$.

Put $H=\binom{n}{m}$, $A=m/(n-1)$ and $b=n/(2n-1)$. Randomly
choose an $m$-set $R$ with probability
$$
w_R=\frac{(1-b)+2b p_R}{H}.
$$
These weights sum to one because $p_R+p_{R^c}=1$. The singleton
survival probability is
$$
\sum_{R:i\notin R} w_R=\frac{1-b}{2}+bA(1-p_i).
$$
Indeed, for distinct $i,j$ the probability that a uniform $m$-set
excludes $i$ and includes $j$ equals
$\binom{n-2}{m-1}/H=A/2$. The mean singleton contribution is
$[(1-b)/2+bA]I-bA\sum_i p_iJ_i$.

For a fixed $c$, let $d_i=q_i^{(c)}-p_i$ and
$d_R=\sum_{i\in R}d_i$. Pair each $R$ with $R^c$. Their two weighted
cell contributions at this $c$ equal $2/H$ times the left side of
Claim 1, with $p=p_R$ and $q=q_R^{(c)}$. Here $b\le4/7<\sqrt{3}-1$.
If $p_R=0$ or $1$, then $q_R^{(c)}=p_R$, so the contribution and
$d_R$ both vanish. Summing the lower bound from Claim 1 gives
$$
\sum_{R} w_R B(q_R^{(c)},p_R)
\ \ge\ \frac1H\sum_R d_R^2
\ =\ \frac{m(n-m)}{n(n-1)}\sum_i d_i^2 .
$$
The equality follows from the first and second inclusion probabilities
$m/n$ and $m(m-1)/(n(n-1))$ and $\sum_i d_i=0$. The coefficient is
$A/2$. Apply Claim 2 and average in $c$. The resulting lower bound
on the mean pooled contribution is $bA\sum_i p_iJ_i$, which
cancels the singleton penalty. The mean retained information is
therefore at least $[(1-b)/2+bA]I$. Some deterministic $R$ attains
at least that mean, and $[(1-b)/2+bA]=1/2+n/[2(2n-1)(n-1)]$.
The deficit bound follows by inserting the lower bound into
$n(1-a(n,n/2+1))-(n/2-1)$ and taking the limsup.

### Verification

The arguments above are analytic. The new bounds concern the same
infimum over positive-information laws as the frozen Lean definition.
They have no Lean formalization. The standard-library replay below
checks the scalar inequality on a rational grid using outward log
enclosures, exhibits a strict failure at $b=3/4$, and independently
checks the finite sampling coefficients. It also encloses the prior
upper bound at explicit rational Family B parameters. The grid is a finite
cross-check of the analytic inequalities.

```python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations

def log_unit(x):
    assert 1 <= x <= 2
    u = (x - 1)/(x + 1)
    lower = 2*sum(u**(2*j + 1)/(2*j + 1) for j in range(20))
    return lower, lower + 2*u**41/(41*(1 - u*u))

@cache
def log_bounds(x):
    if x < 1:
        lower, upper = log_bounds(1/x)
        return -upper, -lower
    scale = 0
    while x > 2:
        x /= 2
        scale += 1
    lower, upper = log_unit(x)
    lo2, hi2 = log_unit(Q(2))
    return lower + scale*lo2, upper + scale*hi2

def bregman(x, p):
    if x == 0:
        return p, p
    return tuple(x*z - x + p for z in log_bounds(x/p))

def mixed_bounds(p, q, b):
    a = (1-b)/2 + b*p
    return tuple(a*l + (1-a)*r
                 for l, r in zip(bregman(q, p), bregman(1-q, 1-p)))

b = Q(183, 250)
assert (1+b)**2 < 3
scalar_checks = 0
for i in range(1, 16):
    for j in range(17):
        p, q = Q(i, 16), Q(j, 16)
        lower, _ = mixed_bounds(p, q, b)
        assert lower >= (q-p)**2
        scalar_checks += 1
p, q = Q(51, 100), Q(199, 400)
assert mixed_bounds(p, q, Q(3, 4))[1] < (q-p)**2

sampling_checks = 0
for n in range(4, 13, 2):
    m = n//2
    subsets = tuple(combinations(range(n), m))
    A, b = Q(m, n-1), Q(n, 2*n-1)
    p = tuple(Q(i+1, n*(n+1)//2) for i in range(n))
    weights = tuple((1-b + 2*b*sum(p[i] for i in R))/len(subsets)
                    for R in subsets)
    assert sum(weights) == 1
    for i in range(n):
        assert sum(w for R, w in zip(subsets, weights) if i not in R) == (
            (1-b)/2 + b*A*(1-p[i]))
        sampling_checks += 1
    for i, j in combinations(range(n), 2):
        squares = sum((int(i in R) - int(j in R))**2 for R in subsets)
        assert Q(squares, len(subsets)) == A
        sampling_checks += 1
    assert (1-b)/2 + b*A == Q(1, 2) + Q(n, 2*(2*n-1)*(n-1))
assert Q(1, 2) + Q(4, 2*7*3) == Q(25, 42)
# Family B, with two opposite rare-column profiles on three ordinary rows.
t, v = Q(645674218, 10**10), Q(3474969372, 10**10)
w = (1-t)/2
total = tuple(2*((1-v)*l + v*r) for l, r in zip(
    log_bounds((1-v)/w), log_bounds(v/t)))
merged = tuple(v*l + (1-v)*r + s for l, r, s in zip(
    log_bounds(v/(w+t)), log_bounds((1-v)/w), log_bounds(1/(w+t))))
loss_lower = min(2*(1-v)*log_bounds(Q(2))[0], total[0]-merged[1])
assert loss_lower > 0
assert total[1]/(total[1]+loss_lower) < Q(63944101, 10**8)
print(f"{scalar_checks} scalar and {sampling_checks} sampling checks passed")
print("Family B upper bound is below 0.63944101")
```

### Dead ends

For fixed uniform merger weights, comparing only the pooled term to
$I(S;C)$ yields no positive universal coefficient. The earlier rare-row
law with one informative row of mass
$\epsilon$ has pooled information of order $\epsilon$ but total
information asymptotic to $\epsilon\log(1/\epsilon)$. This same law
shows that the lower bound for the mean under the chosen weights is
sharp. If
$p$ tends to $(0,1/3,1/3,1/3)$ with the rare row first, almost all the
information survives exactly when that row remains a singleton.
The mean tends to $(1-b)/2+2b/3$ by the computed survival probability.
The unrestricted law still has a better deterministic quantizer in
that example. The exact value of $a(4,3)$ and the second-order
constant for half-alphabet reduction remain open.

### References and novelty check

- The new lower bound extends the weighted-variance and complementary
  event estimates in
  [the December 3 attack](2026-12-03-codex-attack-essential-mi.md).
  Its Claim 2 gives the previous $0.5658117\ldots$ four-row bound.
  Its Claim 1 implies a limsup of $5/6$ for the half-alphabet
  deficit when using the complementary-pair coefficient. The
  [December 7 deficit analysis](2026-12-07-claude-opus-5-5-second-order-deficit.md)
  gives the general proportional-regime comparison. The
  [Family B construction and audit](2026-12-01-gemini-4-neon-higher-M-and-audit.md)
  give the upper endpoint for $a(4,3)$.
- Y. S. Abu-Mostafa, *Essential Average Mutual Information*, in Cover and
  Gopinath, eds., 1987, pp. 75–76. I checked the publisher record
  and relied on the
  [previous scope audit](2026-12-05-sol-lit-audit.md) for the chapter
  text. [Publisher contents](https://link.springer.com/book/10.1007/978-1-4612-4808-8?page=2)
- A. Bhatt, B. Nazer, O. Ordentlich, and Y. Polyanskiy,
  *Information-Distilling Quantizers*, IEEE Trans. Inf. Theory 67(4),
  2472–2487, 2021, Proposition 1. It supplies the singleton
  bound $(K-1)/n$, which is $1/2$ in both settings of Claim 3.
  [Author-hosted article](https://people.lids.mit.edu/yp/homepage/data/info_distill.pdf)
- A. Kartowsky and I. Tal, *Greedy-Merge Degrading Has Optimal Power-Law*,
  IEEE Trans. Inf. Theory 65(2), 917–934, 2019, Theorems 1–2.
  Their additive degradation guarantees do not give a uniform
  four-row relative loss when the original information tends to zero.
  [Author-hosted journal version](https://webee.technion.ac.il/people/idotal/papers/journal/DegradingUpgrading.pdf)
- Searches for “essential average mutual information quantization lower
  bound,” “finite alphabet information distillation pair merge,” and
  “sharp Jensen Shannon divergence pairwise generalized Jensen Shannon”
  returned those results and work on related additive bounds. I also
  checked Bruno and Vaccaro's recent information bottleneck paper.
  It cites Abu-Mostafa and studies computational complexity. I did
  not find the weighted complement inequality or the improved
  retention bounds in these sources.
  [Bruno and Vaccaro, arXiv v2](https://arxiv.org/abs/2610.22272v2)
