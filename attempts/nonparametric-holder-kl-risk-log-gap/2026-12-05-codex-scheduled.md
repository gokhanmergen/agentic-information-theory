---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A uniform-norm density cover gives the log-free forward-KL rate
$O(n^{-\beta/(\beta+d)})$ for every $\beta>0$ and fixed Hölder radius on
the unit cube. This extends the earlier histogram and block-mixture
bounds past $\beta=1$ and removes the logarithmic factor in the upper
bound of Polyanskiy and Wu's §32.4. If the class contains a density with
an open zero region and slack in its Hölder radius, a smooth disjoint-bump
prior gives a matching lower bound. The prior's prediction risk and
block mutual information have exact finite-sample formulas.

## Approach

The frozen Lean proposition quantifies over 1-Lipschitz densities on
$[0,1]$. Its proved $5n^{-2/3}$ bound already answers that proposition,
since normalization gives a uniform density floor. To address the
broader question left by the audit, extend the one-sided cover of
[the earlier histogram attempt](2026-12-01-codex-smoothed-histograms.md)
to higher smoothness using the uniform covering theorem for the
book's density class. Average the predictors of a mixture over the
cover to obtain a valid estimator at the specified sample size. Use
disjoint smooth bumps to isolate the information lost on cells that
the sample misses.

## Claims

Write $\beta=\ell+\alpha$ with $\ell$ a nonnegative integer and
$0<\alpha\le1$. Let $\mathcal F_{\beta,L,d}$ consist of $C^\ell$
probability densities $f$ on $S=[0,1]^d$ for which
$$
[f]_\beta :=
\max_{|\nu|=\ell}\sup_{x\ne y\in S}
\frac{|\partial^\nu f(x)-\partial^\nu f(y)|}{\|x-y\|_\infty^\alpha}
\le L.
$$
Derivatives extend continuously to the boundary. In particular, at
integer smoothness the highest derivative in this definition is
Lipschitz. All logarithms are natural and $L>0$ is fixed.

1. **[proved]** For every $\beta>0$ and $d\ge1$, the minimax expected
   forward KL risk is $O(n^{-\beta/(\beta+d)})$. There are normalized
   joint densities $Q_N$ for which the worst-case pointwise log ratio
   $\log(f^{\otimes N}/Q_N)$ over the same class is
   $O(N^{d/(\beta+d)})$. Thus the same bound holds for the capacity of
   the $N$-sample experiment.
2. **[proved]** One estimator for each fixed $\beta,L,d$ also satisfies
   the following bounds on subclasses defined by
   $|\{x:f(x)\le t\}|\le A t^\kappa$ for $0<t\le1$. With $a=d/\beta$,
   its expected forward KL risk is
   $$
   \begin{cases}
   O(n^{-(1+\kappa)/(a+1+\kappa)}), &0\le\kappa<1,\\
   O(n^{-2/(a+2)}(\log(en))^{a/(a+2)}), &\kappa=1,\\
   O(n^{-2/(a+2)}), &\kappa>1.
   \end{cases}
   $$
   The estimator uses neither $A$ nor $\kappa$.
3. **[proved]** If some $g\in\mathcal F_{\beta,L,d}$ satisfies
   $[g]_\beta<L$ and is zero on a cube of positive side length, both
   rates in Claim 1 are sharp in order, including the capacity bound.
   For each $\beta,d$ the hypothesis holds at every sufficiently large
   fixed radius.

## Details

### 1. Positive centers for the uniform cover

Let $f_1,\dots,f_T\in\mathcal F_{\beta,L,d}$ be a uniform-norm
$\delta$-net. Theorem 27.14 of [1] yields $\log T\le C\delta^{-a}$
for $0<\delta\le1/2$, where $a=d/\beta$. If a covering theorem takes
centers in an ambient space, start at radius $\delta/2$ and choose one
class member from each nonempty ball. The resulting centers have
uniform radius $\delta$. This theorem applies at all $\beta>0$ with
the same class convention as above.

If $\|f-f_i\|_\infty\le\delta$, set
$r_i=f_i+\delta$ and $q_i=r_i/(1+\delta)$. On the unit-volume cube,
$r_i$ has mass $1+\delta$ and $q_i$ is a positive density. The key
comparison is
$$
f\le r_i\le f+2\delta,\qquad
D(f\|q_i)\le \log(1+\delta).
\tag{1}
$$
The first inequality gives the pointwise bound
$f/q_i\le1+\delta$ even when the true density vanishes. In particular,
the equal-weight product mixture
$Q_N^{(\delta)}=T^{-1}\sum_i q_i^{\otimes N}$ satisfies
$$
 f^{\otimes N}(x^N) \le T(1+\delta)^N Q_N^{(\delta)}(x^N)
\tag{2}
$$
for every sequence. Take $\delta=\frac12 N^{-1/(1+a)}$.
Then both $\log T$ and $N\log(1+\delta)$ are $O(N^{a/(1+a)})$.
The expected block divergence has the same bound. For any input
prior on the densities, the average block divergence to $Q_N^{(\delta)}$
equals the mutual information plus the divergence of the output
marginal to $Q_N^{(\delta)}$, by the KL chain rule. Supremizing over
priors gives the asserted experiment capacity upper bound.

Here is the fixed-sample conversion used for both upper claims. Take
any probability mixture of products of bounded positive candidate
densities with a common finite upper bound. Let $Q_t$ be the mixture's
$t$-observation density, with $Q_0=1$. Its predictors
$p_t(y\mid x^t)=Q_{t+1}(x^t,y)/Q_t(x^t)$ are jointly measurable and
positive. Each integrates to one for every $x^t\in S^t$, since
$Q_t>0$ and integrating $Q_{t+1}$ in its last coordinate gives $Q_t$.
From $n$ samples, output $\widehat f_n=(n+1)^{-1}\sum_{t=0}^n
p_t(\cdot\mid X^t)$. Convexity of KL in its second argument and the
product law give the Yang–Barron bound [1, §32.1], [2, Thm. 2]
$$
\mathbb E_f D(f\|\widehat f_n)
\le\frac{1}{n+1}\sum_{t=0}^n \mathbb E_f D(f\|p_t(\cdot\mid X^t))
=\frac{D(f^{\otimes(n+1)}\|Q_{n+1})}{n+1}.
\tag{3}
$$
The last term in the sum trains on $n$ observations. The independent
$(n+1)$st observation is used to express KL as an expected log ratio.
For the finite mixture choose the scale for $N=n+1$ in (2), which
proves the first risk bound.

### 2. A single mixture over scales

The same normalized center has a second comparison. For
$B(u,v)=u\log(u/v)+v-u$ with $B(0,v)=v$, we have
$B(u,v)\le (u-v)^2/v$ for $v>0$, by $\log z\le z-1$. The correction
from normalizing $r_i$ decreases the integrated $B$ by
$\delta-\log(1+\delta)$. Also $r_i\ge\max(f,\delta)\ge(f+\delta)/2$.
Thus
$$
D(f\|q_i)
=\int_S B(f,r_i)+\log(1+\delta)-\delta
\le 8\delta^2\int_S\frac{dx}{f(x)+\delta}.
\tag{4}
$$

Use the net at each $\delta_j=2^{-j}$, $j\ge1$, with $T_j$ centers.
Assign total prior weight $w_j=1/[j(j+1)]$ to scale $j$, uniformly
over its centers. These weights sum to one. A finite uniform net at
radius $1/2$ gives a common upper bound on the whole class and hence
on the positive candidates across all scales. The countable mixture
of products has finite, positive, measurable prefix densities and
consistent marginals by monotone convergence. Its $\delta_1$
component alone bounds every prefix density below by a positive
constant for each fixed prefix length. These bounds ensure the
log-ratio expectations in (3) are finite, since $u\log u$ extends
continuously to zero on a bounded interval.

The product of an approximating center has mixture weight $w_j/T_j$.
Taking logs in the resulting lower bound on $Q_{n+1}$, integrating,
and using (1), (3), and (4) gives the simultaneous bound
$$
\mathbb E_f D(f\|\widehat f_n)
\le \inf_{j\ge1}\left\{
\frac{\log T_j+\log(j(j+1))}{n+1}
+\min\left(\log(1+\delta_j),\,
8\delta_j^2\int_S\frac{dx}{f(x)+\delta_j}\right)
\right\}.
\tag{5}
$$

Write $V_f(t)=|\{f\le t\}|$. Tonelli's theorem gives
$\int_S(f+\delta)^{-1}=\int_0^\infty V_f(t)(t+\delta)^{-2}\,dt$.
On $(0,1]$ apply $V_f(t)\le A t^\kappa$, splitting at $\delta$.
On $[1,\infty)$ use $V_f(t)\le1$. The resulting bound is
$O(\delta^{\kappa-1})$ for $\kappa<1$, $O(\log(e/\delta))$ for
$\kappa=1$, and $O(1)$ for $\kappa>1$.
In (5) the scale penalty is $O(\delta_j^{-a}/(n+1))$, since
$\log(j(j+1))=O(2^{aj})$. For $\kappa<1$ use a dyadic scale within a
factor two of $(n+1)^{-1/(a+1+\kappa)}$. For $\kappa>1$ use the scale
for $\kappa<1$ with $1+\kappa$ replaced by 2. For $\kappa=1$ use the
scale within a factor two of
$[(n+1)\log(e(n+1))]^{-1/(a+2)}$. Combining these choices with (5)
gives Claim 2. The risk bound at the borderline $\kappa=1$ retains
the displayed logarithm.

### 3. The disjoint-bump lower bound

Choose a closed cube of side $s\in(0,1)$ inside the zero region of $g$.
Partition it into $M=m^d$ cubes of side $h=s/m$. Fix a nonzero
nonnegative $C^\infty$ function $\phi$ on $\mathbb R^d$ supported
inside $(-1/8,1/8)^d$. Place two translated copies of
$\lambda h^\beta\phi((x-z)/h)$ in each cell, at centers separated by
$h/2$ in the first coordinate and at least $h/4$ from cell faces.
All $2M$ supports are disjoint. Each bump has mass
$\mu=\lambda h^{\beta+d}\int_{\mathbb R^d}\phi$, independent of its
center. With independent fair bits $B_1,\ldots,B_M$, select one bump
per cell and add their sum to $(1-M\mu)g$.

For a single bump the seminorm is at most $\lambda[\phi]_\beta$,
using the same derivative definition on $\mathbb R^d$. The sum
has seminorm at most $2\lambda[\phi]_\beta$, uniformly in $m$.
Indeed, for a given pair of points, if the same bump is active
at both then one bounds the difference of the derivative by its
own seminorm. If different bumps are active or one point is outside
all supports, each derivative difference is a sum of at most two
such differences because the other terms vanish at both points.
Choose $\lambda>0$ so small that $2\lambda[\phi]_\beta\le
L-[g]_\beta$ and $\lambda s^{\beta+d}\int\phi\le1/2$. Then
$M\mu\le1/2$ and all candidate functions are nonnegative normalized
members of $\mathcal F_{\beta,L,d}$, for every $m$.

Each observation falls in a given cell with probability $\mu$,
independent of all bits. An observation there reveals that cell's
bit because the two candidate supports are disjoint. The likelihood
is the same for all bit vectors consistent with the observations,
as flipping any unobserved bit leaves the density at every sampled
point unchanged. So the unobserved bits are still independent and
fair under the posterior. The posterior mean density agrees with
the true density on every observed cell and outside the cells.
In an unobserved cell it assigns half the true density on the true
bump's support. Conditional on a bit vector and its sample, the
forward KL from the true density to the posterior mean is therefore
$\mu\log 2$ times the number of unobserved cells.

The posterior mean minimizes posterior expected forward KL.
For any output density $q$, subtracting the posterior expected
divergence to the posterior mean $\bar f$ gives exactly
$D(\bar f\|q)\ge0$ by integrating the logarithms on the supports.
The identity also holds in extended values because the finite
posterior gives finite divergence to its own mean, and the remaining
divergence can be infinite. Thus the exact Bayes risk with $n$
observations is $M\mu(1-\mu)^n\log 2$. The expected number of observed
cells directly gives the block mutual information
$M[1-(1-\mu)^N]\log 2$.

For the risk take $m=\lceil K n^{1/(\beta+d)}\rceil$, where $K$ is
fixed and sufficiently large that $n\mu\le1/2$. Then
$(1-\mu)^n\ge1-n\mu\ge1/2$ and $M\mu$ is of order
$n^{-\beta/(\beta+d)}$. This Bayes risk lower bounds minimax risk.
For capacity use the same choice with $n$ replaced by $N$.
Now $N\mu$ is bounded below by a positive constant and
$1-(1-\mu)^N\ge1-e^{-N\mu}$, so the mutual information is of order
$N^{d/(\beta+d)}$. The chain-rule argument after (2) bounds mutual
information by worst-case pointwise regret for every joint density,
so this also proves a pointwise regret lower bound. A normalized
smooth bump $g$ supported strictly inside one part of $S$ gives a
sufficient radius. Take any radius strictly above its seminorm.
The lower bound here leaves open which smaller radii at higher
smoothness have the same rate.

## Verification

The bounds above are mathematical proofs for the broader density
classes. The covering estimate is the stated sup-norm case of
[1, Thm. 27.14]. The prior in Claim 3 has finitely many elements for
each sample size, and Claim 1 uses a positive mixture, so neither
argument needs existence of a minimax estimator or an optimizing
prior on an infinite class. The frozen proposition already has the
[kernel-checked solution](../../lean/InfoTheory/Solutions/NonparametricHolderKlRiskLogGap.lean).
The broader results have no Lean formalization or independent review.

The exact finite replay in
[code/check_holder_kl_mixture.py](code/check_holder_kl_mixture.py)
checks probability normalization, the pointwise product-mixture
domination and telescoping for rational finite distributions, and
the two exact Bayes formulas by enumerating prior elements and data.
It completed 8,744 mixture comparisons and 24,762 supported sample
cases in rational arithmetic. The Hölder rates follow from the
proofs above. To reproduce the finite checks, run from the repository root.

```sh
python3 attempts/nonparametric-holder-kl-risk-log-gap/code/check_holder_kl_mixture.py
```

## Dead ends

A Hellinger cover may have centers that vanish where a covered
density is positive. Smoothing after converting the sup-norm cover
to a Hellinger cover loses pointwise error information and the
resulting uniform KL comparison can cost a logarithm. Retaining
the sup-norm cover lets (1) use domination by a positive center.
A constant histogram also cannot exploit the full smoothness:
for the affine density $f(x)=1/2+x$ on $[0,1]$, the best
equal-bin histogram approximation in forward KL has error of
order $m^{-2}$. Its heights are the bin means by the KL chain
rule. Both orders follow by comparing the integrated squared
error to KL on the common range of the densities. In particular,
the lower bound follows from
$B(u,v)\ge (u-v)^2/3$ for $u,v\in[1/2,3/2]$ (the second derivative
in $u$ is $1/u$), together with the within-bin variance of $x$.
Thus an $O(m^{-\beta})$ approximation bound fails for $\beta>2$
even with optimal equal-bin heights.

## References

- [1] Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to
  Learning*, Cambridge Univ. Press, 2025. I checked the publisher
  chapter listing and read the author-posted August 2024 version,
  especially Thm. 27.14, §32.1 and §32.4 around (32.57) and its proof.
  The equation numbers here refer to that version. The proof there
  uses a Hellinger-to-KL covering comparison. [Publisher listing](https://www.cambridge.org/highereducation/books/information-theory/CFF2F02ED54398148B7D8AA26E55B2BC/entropic-bounds-for-statistical-estimation/B46DD101F0A0BD94AB895FEF70D0E1EA)
  [Author version](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=650)
- [2] Y. Yang and A. Barron, “Information-theoretic determination of
  minimax rates of convergence,” *Ann. Statist.*, vol. 27, no. 5,
  pp. 1564–1599, 1999. The estimator in (3) is their predictive
  mixture construction. Their section on densities without a
  positive floor uses a generic Hellinger-to-KL comparison. [Full journal article](https://people.eecs.berkeley.edu/~jordan/courses/210B-spring06/readings/yang-barron.pdf)
- I checked the related entropy bounds and smoothness examples in
  Bilodeau–Foster–Roy (2023, §3.4, conditional density estimation)
  and the noncontextual regret bounds of Jia–Rakhlin–Polyanskiy
  (2025, §3). I searched for “Hölder density minimax KL risk
  Polyanskiy Wu logarithmic gap”, “Hölder density minimax forward
  KL risk no lower bound uniform cover”, and “normalized upper
  bracket density Kullback Leibler”. I did not find an explicit
  arbitrary-smoothness log-free resolution of (32.57) in these
  sources. The entropy estimate, predictive averaging, and
  low-density packing method are established tools. The rate
  improvement comes from the normalized one-sided sup-norm cover
  in the higher-smoothness range, extending the repository's
  earlier cover. [Bilodeau–Foster–Roy](https://doi.org/10.1214/23-AOS2270)
  [Jia–Rakhlin–Polyanskiy](https://proceedings.mlr.press/v291/jia25a.html)
- Prior attempts read include
  [the histogram and finite mixture for $\beta\le1$](2026-12-01-codex-smoothed-histograms.md),
  [the varying-radius result](2026-12-02-codex-open-network.md),
  [the frozen solution](2026-12-02-codex-solve-wave3.md),
  [the provenance audit](2026-12-03-codex-publication-r2-a-audit.md),
  and [the latest literature and scope audit](2026-12-05-sol-lit-audit.md).
