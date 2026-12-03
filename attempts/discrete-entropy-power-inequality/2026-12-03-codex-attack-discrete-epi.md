---
problem: discrete-entropy-power-inequality
date: 2026-12-03
attempter: codex-attack-discrete-epi
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A single sequence of high-entropy integer laws asymptotically attains the conjectured Gaussian entropy increment at every fixed order $n\ge2$, even though every nonzero translation of the input is nearly disjoint from the input law. The second and higher convolutions become Gaussian at their lattice scale. Thus higher-order near equality cannot force an approximate translation period of the input, even if the period may depend on the law.

## Approach

I checked the finite-support and fixed-order quantifiers of Liu's proof claim against the statement. I tried to replace its convolution-period step by a regularity statement on the input law. The sparse-support construction below rules out such a statement even for laws that asymptotically minimize the increment. It uses the same random retained set in both factors of the convolution, so the diagonal and reversed pair terms need separate treatment.

## Claims

1. **[proved]** There are finitely supported laws $p_m$ on $\mathbb Z$ with $H(p_m)\to\infty$ such that
   $$
   \inf_{r\in\mathbb Z\setminus\{0\}}
    \operatorname{TV}(p_m,p_m(\,\cdot-r))\longrightarrow1,
   $$
   and, for every fixed integer $k\ge2$,
   $$
   H(p_m^{*k})=\ln m+\tfrac12\ln(2\pi e k)+o(1).
   $$
   In particular this one sequence gives the sharp Gaussian increment simultaneously at every fixed order $n\ge2$ in Tao's problem.
2. **[proved]** For these laws $H(p_m)=\tfrac78\ln m+\tfrac12\ln(2\pi e)+o(1)$. Therefore $H(p_m^{*2})-H(p_m)$ diverges. The obstruction concerns stability of higher-order increments.

## Details

Use natural logarithms. Let $m$ be an integer tending to infinity, $L=\lceil m\ln m\rceil$, and $g$ the discrete Gaussian with weights $e^{-x^2/(2m^2)}$ restricted and renormalized to $|x|\le L$. Then $\|g\|_\infty=O(1/m)$ and $\sum_x g(x)^2=O(1/m)$. Let $q=m^{-1/8}$ and retain each point independently with probability $q$. With Bernoulli retention indicators $A_x$, write $w_x=g(x) A_x/q$ and $Z=\sum_x w_x$. Eventually we select a realization with $Z>0$ and put $p=w/Z$.

### The second and third convolutions

For a fixed sum $s$, off-diagonal pairs in $(w*w)(s)$ group into unordered pairs $\{x,s-x\}$ of distinct points. Different unordered pairs at that sum are disjoint, so their indicator products are independent. The off-diagonal part has the same expectation as for $g*g$. Its variance is at most $2q^{-2}\sum_x g(x)^2g(s-x)^2$, since each unordered pair contributes twice. Summing over $s$ gives $O(q^{-2}m^{-2})$. With at most $4L+1$ sum coordinates, Cauchy–Schwarz bounds the expected $\ell^1$ discrepancy of the off-diagonal part by $O(q^{-1}m^{-1/2}\sqrt{\ln m})$. The diagonal has total expected absolute discrepancy at most $(1+q^{-1})\sum_x g(x)^2$. Consequently
$$
\mathbb E\|w*w-g*g\|_1=O(q^{-1}m^{-1/2}\sqrt{\ln m}).
$$
For the third convolution, first compare $g*g*w$ to $g^{*3}$. Its centered $s$-coordinate is a sum over independent $A_x$ with weights $g(x)(g*g)(s-x)/q$. The sum over $s$ of the coordinate variances is $O(q^{-1}m^{-2})$, using $\|g*g\|_2\le\|g\|_2$. Thus its expected $\ell^1$ norm is $O(q^{-1/2}m^{-1/2}\sqrt{\ln m})$. Markov's inequality gives both discrepancies at most $m^{-1/4}$ with probability tending to one. The first then implies $|Z^2-1|\le m^{-1/4}$. Normalizing, using contraction of $\ell^1$ under convolution with a probability law, and inserting $g*g*p$ between $p^{*3}$ and $g^{*3}$ give $\|p^{*k}-g^{*k}\|_1=O(m^{-1/4})$ for $k=2,3$. Every fixed $k\ge2$ is a sum of 2s and 3s. Telescoping the corresponding factors gives $O_k(m^{-1/4})$ for that $k$ on the same event. Entropy continuity on the $2kL+1$ possible output coordinates now gives $H(p^{*k})-H(g^{*k})=o(1)$.

For completeness, the unrestricted lattice Gaussian with scale $m$ has $k$th convolution equal to the lattice Gaussian with scale $m\sqrt{k}$ up to a uniform pointwise factor $1+O_k(1/m)$. For two Gaussian scales $m\sqrt j$ and $m$ this follows by completing the square in the sum for convolution. The residual sum is a translated unnormalized Gaussian of scale $m\sqrt{j/(j+1)}$, whose mass differs from its integral by at most its total variation as a function on the real line, namely 2. The normalizing constants have the same integral approximation. Iterating the two-scale estimate proves the pointwise factor. Direct Riemann sums for the Gaussian normalization and second moment give entropy $\ln m+\tfrac12\ln(2\pi e k)+o(1)$ for scale $m\sqrt{k}$. Multiplicative error $O_k(1/m)$ changes that entropy by $O_k((1+\ln m)/m)$. Restricting the base law to $[-L,L]$ changes the entropy of each fixed convolution by $o(1)$. To justify this on the infinite alphabet, condition the $k$-tuple on all components being in that interval. The tuple's tail entropy, summed on its complement, is at most $k$ times the one-coordinate tail entropy plus $k(k-1)$ times the one-coordinate tail mass times its whole entropy. Both vanish by the Gaussian tail at $L/m\ge\ln m$. The same bound applies to the sum's entropy on the omitted branch by data processing, while the flag contributes a binary entropy tending to zero.

### No nonzero input period

Let $T_r=\sum_x g(x)A_x A_{x-r}$ with terms outside $[-L,L]$ omitted. For a fixed nonzero $r$ the pairs $(x,x-r)$ form paths, and their edges split into two matchings. Within each matching the product indicators are independent. For either matching, the sum of squares of the weights is at most $C/m$ and its terms are bounded in intervals of lengths given by those weights. Hoeffding bounds the probability of a deviation above its mean by $q^2/2$ by $\exp(-c m q^4)$ for an absolute $c>0$. The two means together are at most $q^2$. A union bound over $0<|r|\le2L$ therefore gives $T_r\le2q^2$ simultaneously, with probability tending to one. The other shifts have disjoint supports. On the intersection with the convolution event, the common mass of $p$ and its translate is at most $T_r/(qZ)\le 3q$ for large $m$. This proves the translation assertion uniformly.

### Input entropy

Put $B=\sum_x w_x\ln(mg(x))$ on the support of $g$. Its expectation is $\ln m-H(g)$ and its variance is $O((mq)^{-1})$. For the latter, the independent variance sum is at most $q^{-1}\sum g(x)^2\ln^2(mg(x))$, which is $O(1/(mq))$ by the Gaussian moment bounds and $\ln(mg(x))=O(1)-x^2/(2m^2)$. Thus $B=\ln m-H(g)+o(1)$ on an additional event of probability tending to one. An identity using $p=w/Z$ on retained points gives $H(p)=\ln(mqZ)-B/Z$. The Gaussian entropy estimate and $Z\to1$ yield Claim 2. Since all three events have probability tending to one, choose one retained set for each sufficiently large $m$ satisfying them all. The estimates at orders 2 and 3 make this choice independent of the target fixed convolution order.

## Verification

The construction is an existence proof with independent Bernoulli retention. The variance calculation for the squared law only uses independence across disjoint unordered pairs at a fixed sum, and the translation calculation only uses independence within the two matchings for a fixed shift. Neither calculation assumes independence across different output sums or shifts. The result has no Lean certificate.

## Dead ends

The finite-support part of Liu's claimed theorem applies after the entropy convergence argument in the scheduled attempt. I did not obtain a kernel proof of its inverse-structure and hybrid monotonicity steps. The tempting shortcut of forcing the summand itself to have an approximate translation period from a near-extremal higher-order increment is impossible by Claim 1. The higher convolutions of the example do have such a period, so the example does not obstruct the corresponding output statement.

## References

- T. Tao, [Sumset and inverse sumset theory for Shannon entropy](https://arxiv.org/abs/0906.4387), *Combin. Probab. Comput.*, 2010, display (21).
- Z. Liu, [Shannon's problem on the monotonicity of entropy and a Conjecture of Tao](https://arxiv.org/html/2609.00399v1), arXiv:2609.00399v1, Theorems 1.2, 1.7 and 8.5.
- L. Gavalakis and I. Kontoyiannis, [Conditions for equality and stability in Shannon's and Tao's entropy power inequalities](https://arxiv.org/abs/2509.14021), arXiv:2509.14021, quantitative discrete stability under log-concavity.
- Earlier attempts: [uniform jitter and translation overlap](2026-12-02-codex-open-entropy.md) and [approximate-period bound for a higher convolution](2026-12-02-codex-scheduled.md).

I searched for sparse integer near-extremizers of the fixed-order entropy increment, random support restrictions of discrete Gaussians, and approximate input periods in discrete EPI stability. Liu and the earlier quantitative attempt establish a period of a convolution power under a small increment. The construction gives a limitation on replacing that conclusion by a period of the input. It does not claim an improved uniform entropy threshold.
