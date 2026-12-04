---
problem: deletion-channel
date: 2026-12-03
attempter: codex-next-deletion
model: gpt-6
type: partial-result
status: unverified
---

## Summary

When the mean number of survivors $t=np$ is small, the gain of the optimal $n$-bit input over sending either constant word is of order $t^2 2^{-a_n/t}$, with constants uniform in $n\ge2$. The exponential constant $a_n$ equals 4 for even lengths and tends to 4 along odd lengths. This sharpens the earlier fixed-length estimate and locates the obstruction to a blockwise proof of capacity convexity on a scale that includes growing block lengths. I also checked the exact rational cells of the 2026 numerical capacity enclosure for a certificate-detectable failure of convexity.

## Approach

The prose asks for a capacity characterization and the frozen statement asks for convexity. For a direct attack on convexity I considered the visible-number-of-survivors decomposition of the finite-block objective. Although it is a binomial average of mutual informations of degraded channels, an input can earn information from a single survivor while extra survivors bring almost no further information. This can reverse the desired curvature. The proof below estimates how much optimizing the whole input law can repair the resulting gap in the joint limit $np\to0$.

## Claims

Write $p$ for survival probability, $J_n(p)$ for the maximum mutual information in bits of the $n$-bit channel, and $h=h_2$ for binary entropy. Define
$$
a_n=\min_{1\le j<n}\frac{h(j/n)}{(j/n)(1-j/n)}.
$$

1. **[proved]** There are absolute constants $c,C,t_0>0$ such that for every $n\ge2$ and $0<t=np\le t_0$,
   $$
   c t^2 2^{-a_n/t}\le J_n(p)-[1-(1-p)^n]\le C t^2 2^{-a_n/t}.
   \tag{1}
   $$
   The minimum in $a_n$ is attained by the most balanced available weights. In particular $a_n=4$ for even $n$ and $a_n=4+O(n^{-2})$ for odd $n$.
2. **[proved]** Uniformly over $n\ge2$, $J_n(t/n)/t\to1$ as $t\downarrow0$. Moreover, for all sufficiently small $t>0$, uniformly over $n\ge2$,
   $$
   2J_n(t/n)-J_n(2t/n)\ge t^2/4.
   \tag{2}
   $$
   Thus even when $n$ grows, keeping $np$ small gives a midpoint violation at survival probabilities $(0,p,2p)$. For each such $n,p$, continuity also gives a violation with all three probabilities interior.
3. **[proved]** Assuming the pointwise capacity enclosures in Papailiopoulos’s September 2026 certificate, the greatest Jensen defect that can be inferred by separately bounding the three function values is at most
   $$
   \frac{539815193113423}{27917560000000000}<0.01934.
   \tag{4}
   $$
   A continuous convex function satisfies every supplied enclosure simultaneously. Hence this enclosure alone cannot establish a convexity violation.

## Details

### 1. Finite-block exponential estimate

Put $K=|Y|$, $P_k=\Pr(K=k)$, and let $I_k$ be the mutual information conditional on $K=k$ for a fixed input law. The count is visible and independent of the input, so the objective is $\sum_k P_k I_k$. Conditional on the count, the mask is uniform among masks of that size. Write $A$ for the fraction of ones in the input word and $b=\mathbb E[A(1-A)]$. The two constant inputs equiprobably give $1-(1-p)^n$, denoted by $B$ below. For $K=1$,
$$
I_1\le 1-\mathbb E h(A)\le1-a_n b.
$$

For $k\ge2$ put $m_k=\Pr(Y\text{ contains both symbols}\mid K=k)$. A union bound over pairs of sampled locations gives
$$
m_k\le \frac{n}{n-1} k(k-1)b.
\tag{3}
$$
Here a specified pair of distinct uniformly sampled positions differs with probability $2nA(1-A)/(n-1)$ conditional on the input. The bound on the number of pairs is independent of their order. By entropy subadditivity at the split between constant and mixed output strings, $H(Y\mid K=k)\le1+h(m_k)+(k-1)m_k$. For $b>0$,
$$
h(m_k)\le m_k\log_2(1/b)+m_k\log_2 e+b/(e\ln 2),
$$
since $h(z)\le z\log_2(1/z)+z\log_2 e$ and $u\log_2(1/u)\le1/(e\ln 2)$ for $u=m_k/b$. Zero masses use the continuous extension. The case $b=0$ is supported on the constant words and contributes no positive excess.

By (3) and the binomial factorial moment, $\sum_{k\ge2}P_k m_k\le t^2 b$. Also $\sum P_k(k-1)m_k\le(t^2+t^3)b$ since $k(k-1)^2=k(k-1)(k-2)+k(k-1)$, and $\sum_{k\ge2}P_k\le t^2/2$. These bounds give an absolute $M$ for $t\le1/2$ such that
$$
\sum_kP_kI_k-B\le t^2 b\log_2(1/b)+[M t^2-a_nP_1]b.
$$
Here $P_1=t(1-p)^{n-1}\ge t(1-t)$. As $a_n$ is bounded, the right side is at most $t^2 b[\log_2(1/b)+M'-a_n/t]$ for an absolute $M'$. Maximizing over real $b\ge0$ gives $t^2 2^{M'-a_n/t}/(e\ln 2)$, proving the upper bound.

For the lower bound choose a word $x$ with a minimizing fraction $a$ of ones. With probability $1-\alpha$ send a fair constant word and with probability $\alpha$ send either $x$ or its complement equiprobably. Then $I_1=1-\alpha h(a)$. Put $g=2n a(1-a)/(n-1)$. At count 2 the output has mixed mass $\alpha g$ and, by complement symmetry, the conditional laws on constant and mixed outputs are both fair. As only the nonconstant inputs can have conditional row entropy,
$$
I_2\ge1+h(\alpha g)-2\alpha.
$$
For $k\ge3$, condition on the constant/nonconstant flag, which is a function of the input. The constant case carries one bit when $k\ge1$, so $I_k\ge1-\alpha$. Writing $u=\alpha g$ yields
$$
\sum_k P_k I_k-B\ge P_2[h(u)-v u],\qquad
v=\frac{P_1h(a)+2P_2+\Pr(K\ge3)}{P_2g}.
$$
The ratio $P_1h(a)/(P_2g)$ equals $(1-p)a_n/t$ exactly. The minimizing fraction is in $[1/3,2/3]$, so $g\ge4/9$ and
$$
P_2g=t^2 a(1-a)(1-p)^{n-2}\ge \tfrac29 t^2(1-t),\qquad \Pr(K\ge3)\le t^3/6.
$$
Thus $v\le a_n/t+M''$ for an absolute $M''$ when $t\le1/2$. Take $u=2^{-v-1}$, which is at most $g$ for sufficiently small $t$, uniformly in $n$, since $v\ge(1-p)a_n/t$. The inequality $h(u)\ge u\log_2(1/u)$ gives a lower bound of $P_2u\ge c t^2 2^{-a_n/t}$ for an absolute $c>0$.

For the minimizing fraction, set $s=|2a-1|$ and $r_j=[2j(2j-1)]^{-1}$. Expanding the logarithms gives
$$
\frac{h((1-s)/2)}{1-s^2}
=\frac{1}{\ln 2}\sum_{j\ge1} r_j \sum_{i=0}^{j-1}s^{2i}\qquad(0\le s<1),
$$
where $\sum_j r_j=\ln 2$. The ratio strictly increases in $s$, equals 1 at zero, and is analytic and even near zero. Multiplying by 4 proves the claims about $a_n$, including $4\le a_n\le 9/2$.

### 2. The obstruction persists on growing blocks

The constant-word rate satisfies $B=t-(n-1)t^2/(2n)+O(t^3)$ with a uniform remainder. One can obtain this directly from Taylor's theorem applied to $(1-t/n)^n$, whose third derivative in magnitude is at most 1 on $0\le t\le1$ for $n\ge3$. For $n=2$ the expression is quadratic. Combining with (1) gives the first assertion of Claim 2. The constant-word midpoint defect $2B(t)-B(2t)$ is $(n-1)t^2/n+O(t^3)$. The total possible correction to this lower bound from the optimized value at $2t$ is $O(t^2 2^{-2/t})$. Since $(n-1)/n\ge1/2$, this proves (2). Finite-block mutual information is jointly continuous in the input law and the survival parameter, so its maximum over the compact input simplex is continuous. Moving zero a sufficiently small distance inward and moving the midpoint by half that distance preserves the strict inequality.

### 3. Exact convex-envelope test for the 2026 capacity enclosure

The author's data give both an upper affine function and a lower affine function on each of 4,931 closed deletion-parameter intervals. At a partition endpoint both adjacent interval constraints apply, as do the exact channel capacities at zero and one. Construct the lower convex hull of all endpoint upper values, using the minimum of any duplicates. Let $G$ be its piecewise-linear graph. Any convex admissible curve is at most $G$, since it is bounded above by every intervening chord of the upper data. As the hull has vertices only at partition endpoints, its restriction to each cell is affine. The exact rational computation checks that $G$ dominates the maximum of the lower endpoint values at all endpoints, including $G(0)=1$ and $G(1)=0$. Therefore $G$ lies in every supplied interval at every parameter and is itself a compatible convex curve.

To bound the defect of the true function, construct the lower convex hull $H$ of the pointwise *smallest* lower value at each partition endpoint. By linearity inside every cell, $H(d)\le C(d)$ for all $d$. For any weighted midpoint $d=ud_1+(1-u)d_2$, convexity of $H$ gives $uC(d_1)+(1-u)C(d_2)\ge H(d)$. The upper endpoint bound minus $H$ is affine inside each cell and has its supremum at an endpoint on that cell. Take the maximum of the upper values of all cells touching each endpoint for this upper-bound calculation. The exact maximum across all endpoints is (4), at $d=213/400$. This uses all real parameters in the cells. It is a bound on a possible defect, not a witness of positive defect.

## Verification

The argument is analytic. I checked the visible-survivor formulation against the frozen definition and the calculations against the explicit length-two optimization in the earlier finite-block baseline. At $n=2$ the exact objective is $2p-p^2+p^2\log_2(1+2^{-2(1-p)/p})$, which has the scale in (1) with $a_2=4$ and $t=2p$.

I read Dalai's published ISIT paper, in particular Section IV on the nonconvexity of fixed-block approximations, the published Rahmati–Duman fragmentation paper, and the online preprints of Papailiopoulos and Aghajan–Duman. Searches included “binary deletion channel capacity convexity finite block”, “deletion channel fixed-block constant words small survival asymptotics”, and “ordered Poisson samples binary waveform capacity small duration”. Dalai shows that the finite-block approximation is nonconvex near total deletion for a fixed block length. The earlier fixed-block attempt proves a bound with an unspecified exponent $c_n$ for each fixed $n$. Equation (1) gives the exact exponential scale and two-sided absolute multiplicative constants simultaneously for all $n$.

For Claim 3, download the author's `data/cells.csv` at release commit `f1ed8bcfb7219f45b4b56768794c537b46a4bdec` [3] and run `python3 attempts/deletion-channel/code/audit_convexity_enclosure.py /path/to/cells.csv`. The script checks the hash, all 4,931 cells, the consistency slack, and the exact defect fraction. The upper and lower hulls have 332 and 2,222 vertices, respectively. This calculation takes the original numerical leaf inequalities as premises. The full external replay requires separately archived inputs and a Linux/CUDA environment.

## Dead ends

- **Direct Jensen inequality via the survivor-count decomposition.** Degradation imposes $I_{k+1}\ge I_k$, which does not imply convexity of its binomial average. The two constant inputs give $I_k=1$ for every $k\ge1$, and (2) shows that optimizing over all inputs still leaves a uniform midpoint violation at this scale. The operational limit instead fixes $p>0$ and then sends $n$ to infinity. No claim about its curvature or its exact value follows from (2).
- **Fragmentation near equal branch parameters.** The published interleaving charge and the prior run-count deduction both leave a positive upper allowance as the branch parameters coalesce. They cannot establish a zero Jensen defect by taking the coalescing limit.

## References

- M. Dalai, “A New Bound on the Capacity of the Deletion Channel with High Deletion Probabilities,” Proc. IEEE ISIT, pp. 499–502, 2011. [Author copy](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf).
- M. Rahmati and T. M. Duman, “Upper Bounds on the Capacity of Deletion Channels Using Channel Fragmentation,” IEEE Trans. Inf. Theory 61(1), 146–156, 2015. [Published author copy](https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf).
- [3] D. Papailiopoulos, “Binary Deletion Channel Capacity to Within One Hundredth of a Bit,” 2026. [arXiv:2609.19412v1](https://arxiv.org/html/2609.19412v1), [pinned cell data](https://github.com/anadim/binary-deletion-channel-capacity/blob/f1ed8bcfb7219f45b4b56768794c537b46a4bdec/data/cells.csv).
- A. Aghajan and T. M. Duman, “Lower Bounds on Deletion Channel Capacity in the High-Deletion Regime via Channel Composition,” 2026. [arXiv:2611.36585v1](https://arxiv.org/html/2611.36585v1).
- Earlier attempts consulted [finite-block baseline](2026-07-19-claude-fable-5-finite-n-baseline.md), [Markov inputs](2026-07-21-claude-scheduled.md), [input boundary ambiguity](2026-12-02-codex-cat-sync.md), [fixed-length curvature](2026-12-02-codex-open-entropy.md), [finite-block nonattainment](2026-12-02-codex-solve-wave3.md), and [trace-run fragmentation](2026-12-03-codex-attack-deletion.md).
