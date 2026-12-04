---
problem: gaussian-multiple-descriptions-3
date: 2026-12-03
attempter: codex-attack-gaussian-md
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The kernel-checked three-description counterexample can be sharpened by using the finite rate of every subset of descriptions to constrain the projection of the sum of individual reconstructions. Combining those constraints with Gaussian bounds on total correlation gives an explicit converse for any number of descriptions. The optimized Tian–Mohajer–Diggavi family has a strict gap for every number of descriptions at a family of strictly ordered distortion targets.

## Approach

The frozen equation is already disproved in Lean. I checked the existing proof and the operating scope of the Gaussian remote-source family. The previous converse uses Gaussian exponential moments of pairs of conditional means. I retain the squared norm of each subset's conditional mean in the projection inequality, and use the joint entropy for each distortion level to bound the total correlation of its messages.

## Claims

Let $m\ge3$ and let $0<D_m\le\cdots\le D_1\le1$ be the symmetric quadratic-Gaussian distortion targets. Each description has rate $R$ bits per source coordinate. For $R>0$ write $u=1-D_1$, $v_k(R)=1-2^{-2kR}$ and
$$
c(R)=\max_{2\le k\le m}\frac{k u^2/v_k(R)-u}{k-1}.
$$

1. **[proved]** Every operationally achievable positive rate satisfies, for all $2\le j\le m$ and $0<t<1/(j-1)$,
   $$
   jR\ln 2\ge \tfrac12\ln(1/D_j)
      +t\binom j2 c(R)+\tfrac12\ln\big[(1-(j-1)t)(1+t)^{j-1}\big].
   $$
   If $R=(2j)^{-1}\log_2(1/D_j)>0$, then $D_1\ge1-(1-D_j^{m/j})/m$.
2. **[proved]** For every $m\ge3$, take $D_1=17/32$, $D_2=1/16$ and $1/20\le D_m\le\cdots\le D_3\le D_2$. The optimized symmetric Tian–Mohajer–Diggavi remote-source converse equals one bit per description, while the operational infimum exceeds $1+1/282$ bits. All $m$ distortion targets may be strictly ordered. The lower bound of the earlier pairwise argument without subset projection is strictly below $1+1/282$ at this same three-description witness, even when its Gaussian test parameter is optimized.

## Details

### Subset projection and total correlation

For a finite code, symmetrize by concatenating independent source blocks for all permutations of the $m$ description indices. In each block use the permuted encoders and decoders. The per-description rate bound and every distortion bound are preserved. For the resulting code write $n$ for its total blocklength, $A_i=\mathbb E[X^n\mid M_i]$ for its individual posterior means, and $A_K=\mathbb E[X^n\mid (M_i)_{i\in K}]$ for a subset. Independence of source blocks makes the combined posterior means concatenate blockwise. In particular the normalized energies $u_0=\mathbb E\|A_i\|^2/n$ are the same for all $i$, and the normalized inner products $c_0=\mathbb E[A_i\cdot A_j]/n$ are the same for all distinct $i,j$. A singleton decoder's error bound $d_1$ gives $u_0\ge1-d_1$ by orthogonal projection.

If $|K|=k$ and each alphabet has cardinality at most $2^{nr}$, then the posterior mean $A_K$ has error at least $2^{-2kr}$ by the point-to-point Gaussian rate-distortion converse. Equivalently it has energy at most $n v_k(r)$. The inner product of $X^n$ with $\sum_{i\in K}A_i$ equals that of $A_K$ with the same sum in expectation, since the sum is a function of $M_K$. Therefore Cauchy–Schwarz gives
$$
(k u_0)^2 \le v_k(r)[k u_0+k(k-1)c_0].
$$
If $k(1-d_1)\ge v_k(r)/2$, the function $x\mapsto kx^2/v_k(r)-x$ is nondecreasing for $x\ge1-d_1$, so this lower bounds $c_0$ by the expression using $u=1-d_1$. For the other case, the same replacement need not hold term by term. The claimed inequality remains valid as follows. If $c(r)>0$, any maximizing $k$ has $k(1-d_1)>v_k(r)$, so the replacement holds for that $k$. If $c(r)\le0$, the claimed right-hand side after the first term is nonpositive: the logarithm is the logarithm of the determinant of a positive-definite correlation matrix and is at most zero. Then the ordinary level-$j$ Gaussian rate-distortion converse suffices.

For a set $J$ of $j$ distinct indices, compare the joint message law with the product of their marginals. Under this product take independent standard Gaussian inputs $X_i^n$ producing the respective messages. Then $\sum_{i<i',\ i,i'\in J} A_i\cdot A_{i'}$ is the conditional mean of the corresponding sum for the independent inputs. Conditional Jensen and the Gaussian quadratic moment give
$$
\mathbb E_{\rm prod}\exp\left(t\sum_{i<i',\ i,i'\in J}A_i\cdot A_{i'}\right)
\le[(1-(j-1)t)(1+t)^{j-1}]^{-n/2}.
$$
For one coordinate, the quadratic exponent is $t/2$ times the matrix with zero diagonal and all off-diagonal entries one. Its eigenvalues before the common $t$ factor are $j-1$ and $-1$ with multiplicity $j-1$. An orthogonal change of variables and the scalar chi-square moment give the determinant expression, then independence gives the $n$th power. The variational inequality for relative entropy lower bounds the normalized total correlation of $M_J$ by
$$
t\binom j2 c_0+\tfrac12\ln[(1-(j-1)t)(1+t)^{j-1}].
$$
Its upper bound is $jr\ln2-\tfrac12\ln(1/d_j)$, since the joint entropy is at least the point-to-point Gaussian rate at the level-$j$ distortion $d_j$. The preceding rate-distortion bounds apply to measurable finite encoders, including conditional means set to zero on null cells. They follow either from the Gaussian maximum-entropy proof or the finite-cell likelihood comparison in [the previous disproof](2026-12-03-codex-wave-gaussian-md.md). Apply the finite inequalities at the operational rate and distortion plus slack, and let slack tend to zero. The right side of the claimed inequality is continuous at $R>0$. If rate meets the level-$j$ point-to-point converse exactly and $c(R)>0$, sufficiently small positive $t$ gives a contradiction because the determinant term has zero derivative at zero. Using the $k=m$ term in $c(R)\le0$ yields the stated threshold, also valid when $u=0$.

### An explicit numerical gap and the multi-level optimization

At $D_1=17/32$, $u=15/32$. If $R\le1+1/282$, then $2^{6R}<65$, hence $v_3(R)<64/65$. Consequently the $k=3$ term gives $c(R)\ge13155/131072$. Take $j=2$ and $t=1/10$. Since $\ln(1-z)\ge-z/(1-z)$ and $\ln2<7/10$,
$$
t c(R)+\tfrac12\ln(1-t^2)\ge \frac{13155}{1310720}-\frac1{198}
>\frac{2(7/10)}{282}.
$$
Together with $D_2=1/16$ this contradicts Claim 1, including at $R=1+1/282$. The strict margin persists on an open real interval around that rate by continuity, so the infimum is also strictly larger. The unprojected pair bound has $c_0$ replaced by the fixed $195/2048$ (Claim 1 of the earlier attempt). Its maximal gain is at most $(195/2048)^2/(4\ln2)<1/282$ by $\ln(1-t^2)\le-t^2$.

For the remote-source comparison take $L_D(x)=D+(1-D)x$. The $m$-description symmetric TMD bound, Theorem 5.4, is the supremum of
$$
\sum_{j=1}^m\frac1{2j}\log_2\frac{L_{D_j}(a_{j-1})}{L_{D_j}(a_j)},
\qquad 1=a_0\ge a_1\ge\cdots\ge a_m=0 .
$$
This follows by substituting $a_j=d_j/(1+d_j)$ in their Gaussian noise expression, using continuity to close the domain. For $j\ge3$ the log ratio for a fixed ordered pair is nonincreasing in $D_j$, as follows by differentiating, and is nonnegative. Replacing those distortions by $1/20$ and their coefficients by $1/6$ bounds their sum by $\frac16\log_2[L_{1/20}(a_2)/(1/20)]$ after telescoping. Adding the first two terms gives the optimized three-level expression evaluated at $(a,b)=(a_1,a_2)$ and $(D_1,D_2,D_3)=(17/32,1/16,1/20)$. For this expression, the $a$ part is nonpositive since $L_{17/32}(a)=[1+L_{1/16}(a)]/2\ge\sqrt{L_{1/16}(a)}$. The $b$ part relative to its value at zero is nonpositive since $(1+15b)^3-(1+19b)^2=7b+314b^2+3375b^3\ge0$. Thus the bound is at most one. Set $a_1=1$, $a_2=\cdots=a_m=0$ to attain one. Arbitrarily many strictly decreasing values can be selected in $[1/20,1/16)$. This comparison concerns the optimized symmetric remote-source family, not all possible converses.

## Verification

I checked the frozen operational definition, the TMD parameter substitution in Sections 3.1.2 and 5.3 of the author-hosted article, and the previous Lean statement. The new bound is mathematical. On December 3, an independent agent checked the subset projection, total-correlation bound, and rational gap, and matched the all-level optimization to equation (82) of the published paper. The numerical improvement uses these exact comparisons.

```python
from fractions import Fraction as F
s = F(45, 32)
c = (s*s/F(64,65)-s)/6
assert (F(65,64))**282 > 64
assert c == F(13155, 131072)
assert c/10 - F(1,198) > F(14,2820)
assert 1 + F(7,10) + F(7,10)**2/2 + F(7,10)**3/6 > 2
assert 2*(F(1,3)+F(1,3)**3/3) > F(69,100)
assert F(195,2048)**2 / (4 * F(69,100)) < F(1,282)
```

## Dead ends

For a finite code, the variance-constrained projection expression is not generally monotone in singleton energy when that energy is close to zero. Replacing it everywhere with the minimum energy could introduce a false inequality. The nonpositive-case separation in the proof leaves that regime to the classical rate-distortion bound. Optimizing the remote noise parameters alone gives no improvement on these distortion vectors, because their supremum already has the exact endpoint value.

## References

- C. Tian, S. Mohajer, and S. N. Diggavi, [Approximating the Gaussian Multiple Description Rate Region Under Symmetric Distortion Constraints](https://arxiv.org/pdf/0810.3631), IEEE Trans. Inf. Theory, 2009, Sections 3.1.2 and 5.3.
- L. Song, S. Shao, and J. Chen, [A lower bound on the sum rate of multiple description coding with symmetric distortion constraints](https://www.ece.mcmaster.ca/~junchen/IT_SMDC_published.pdf), IEEE Trans. Inf. Theory, 2014.
- Earlier attempts. [Achievable scheme comparison](2026-11-26-gemini-4-neon.md), [the remote-source optimizer](2026-12-02-codex-open-network.md) and [the Gaussian pair-moment disproof](2026-12-03-codex-wave-gaussian-md.md).
- I searched for symmetric Gaussian multiple-description converses using pairwise information, subset projections, or Gaussian moments of reconstruction Gram matrices. The pair moment and the projection at pairwise no-excess rate are prior ingredients. The simultaneous subset-rate projection, total-correlation bound for every level and the quantitative improvements above are the additions here.
