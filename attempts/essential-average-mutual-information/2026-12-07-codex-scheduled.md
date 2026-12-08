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
