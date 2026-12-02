---
problem: binary-duplication-channel
date: 2026-12-02
attempter: codex-sync-duplication
model: gpt-6
type: partial-result
status: unverified
---

## Summary

In the limit of large geometric duplication, the run-length channel becomes
a Gamma-output channel with integer shape parameter. I identify the first-order
capacity correction as a weighted posterior variance under the unique optimizer
of that limiting channel. The proof also gives an explicit uniform bound on the
capacity gap and proves that the capacity supremum at each interior parameter
is attained by a unique input law.

## Approach

Starting from the geometric sticky channel's run-length representation [1],
apply a Gamma randomization to its output count. This gives exactly the
limiting Gamma experiment. Conditional on the Gamma observation, the original
count reduces to the input run length plus independent Poisson noise of known
mean. A large-noise expansion and an optimizer compactness argument then
identify the capacity correction.

## Claims

1. **[proved]** Let $C(p)=(\ln 2)C_{\mathrm{dup}}(p)$, in nats per input bit,
   and $q=1-p$. Write
   $$
   C_\Gamma=\sup_P \frac{I_P(R;G)}{\mathbb E_P R},
   \qquad G\mid R=r\sim\mathrm{Gamma}(r,1),
   $$
   where the second parameter is the scale and the supremum is over all
   finite-mean laws on the positive integers. For every $0<p<1$,
   $$
   0\le C(p)-C_\Gamma\le \frac{1-p}{2p}.
   $$
2. **[proved]** The suprema defining $C(p)$ and $C_\Gamma$ are attained by
   unique laws $P_p$ and $P_\Gamma$. Both have infinite support. For a
   capacity-achieving law $P$ of either experiment at its capacity $c$,
   $P(r)\le e^{-cr}$ for every $r$. Moreover $P_p\to P_\Gamma$ in the sense
   that $\sum_{r\ge1}r|P_p(r)-P_\Gamma(r)|\to0$ as $p\uparrow1$.
3. **[proved]** The expansion at $p=1$ is
   $$
   C(p)=C_\Gamma+\beta(1-p)+o(1-p),
   \qquad
   \beta=\frac{1}{2\mathbb E_{P_\Gamma} R}
          \mathbb E_{P_\Gamma}\left[\frac{\operatorname{Var}(R\mid G)}{G}\right].
   $$
   Here $0<\beta\le(1-1/\mathbb E_{P_\Gamma}R)/2$.

## Details

### 1. Exact Gamma randomization and a uniform information bound

The original run-length output has law
$W_p(s\mid r)=\binom{s-1}{r-1}q^r p^{s-r}$ for $s\ge r$. After observing
$S=s$, draw $G\sim\mathrm{Gamma}(s,q)$ independently of $R$. For $t>0$ and
$s\ge r$, the joint density with respect to counting measure in $s$ and
Lebesgue measure in $t$ is
$$
W_p(s\mid r)\frac{t^{s-1}e^{-t/q}}{q^s(s-1)!}
=\frac{t^{r-1}e^{-t}}{(r-1)!}
  e^{-pt/q}\frac{(pt/q)^{s-r}}{(s-r)!}.
\tag{1}
$$
Thus $G\mid R=r\sim\mathrm{Gamma}(r,1)$ and $S\mid(R=r,G=t)$
has law $r+\mathrm{Pois}(pt/q)$. Since $R,S,G$ form a Markov chain,
$I_P(R;S)-I_P(R;G)=I_P(R;S\mid G)$. Denote the difference by $J_p(P)$.

For $Z\sim\mathrm{Pois}(\lambda)$ and integer $k\ge0$, write $V_k$ for
the law of $Z+k$. Relative to $V_0$, its likelihood ratio at $n$ is
$(n)_k/\lambda^k$, with $(n)_k$ the falling factorial. Taking expectation
under $V_k$ and using $\ln(1+x)\le x$ for $x>-1$ gives
$$
D(V_k\|V_0)
=\sum_{j=1}^k \mathbb E\ln\frac{Z+j}{\lambda}
\le \frac{k(k+1)}{2\lambda}.
\tag{2}
$$
At $G=t$, the conditional information is bounded by the average divergence
to the output law $1+\mathrm{Pois}(pt/q)$, by the divergence chain rule.
For $R=r\ge2$, the Gamma density gives
$\mathbb E[1/G\mid R=r]=1/(r-1)$. The $r=1$ term contributes zero in
(2), so there is no need for an inverse moment at $r=1$. Integrating gives
$$
0\le J_p(P)\le \frac{q}{2p}\sum_{r\ge2}rP(r)
\le \frac{q}{2p}\mathbb E_P R .
\tag{3}
$$
Dividing by cost and taking suprema proves Claim 1.

### 2. Optimizer existence, uniqueness, and tails

Write $W_r$ for a row of either experiment and $Q_P$ for the output law
induced by $P$. Both channels distinguish $r=1$ from $r=2$, so both
capacities are positive. Comparing $P$ with $2^{-r}$ in Gibbs' inequality
gives $I_P(R;Y)\le H(P)\le (\ln 2)\mathbb E_P R$, where $Y$ denotes the
output. Further, for $\mu=\mathbb E_P R$, comparing against a law
proportional to $e^{-r/\mu}$ gives $H(P)\le1+\ln \mu$.
A maximizing sequence therefore has costs bounded by some $M$. By
tightness it has a subsequence converging pointwise, and hence in total
variation, to a probability law $P$ with $\mathbb E_P R\le\liminf\mu_n$.

The input entropy is continuous along this subsequence. To see the
uniform tail estimate, put $z=\sum_{r>m}P(r)$ and
$Z_0=\sum_{r\ge1}e^{-\sqrt r}<\infty$. Comparing the conditional tail law
against the normalized weights $e^{-\sqrt r}$ on the tail shows that
$$
-\sum_{r>m}P(r)\ln P(r)
\le \frac{M}{\sqrt m}+z\ln(Z_0/z), \qquad z\le M/m,
$$
with the term at $z=0$ interpreted by continuity. The output row densities
are bounded by 1 with respect to counting measure for the sticky experiment
and Lebesgue measure for the Gamma experiment. The latter density at $t$
is a Poisson($t$) probability. Consequently the output densities and the
joint input-output densities converge pointwise. Each integrand
$P(r)W_r(y)\ln[Q_P(y)/(P(r)W_r(y))]$ for the conditional entropy
$H_P(R\mid Y)$ is nonnegative, with its natural zero extension.
Fatou's lemma gives lower semicontinuity of the conditional entropy.
It follows that $I_P(R;Y)$ is upper semicontinuous along the subsequence.
Writing $c$ for capacity, we obtain $I_P(R;Y)\ge\limsup_n I_{P_n}(R;Y)
=c\limsup_n\mu_n\ge c\mathbb E_P R$. The limiting law is a maximizer.

The output map is injective. For the sticky channel, row $r$ has no mass
below $r$ and has positive mass at $s=r$, so the successive output
probabilities recover $P(r)$. For the Gamma channel, multiplying its
density by $e^t$ gives the power series $\sum_r P(r)t^{r-1}/(r-1)!$,
which converges everywhere and whose coefficients recover $P(r)$.
The divergence chain rule implies strict concavity of $I_P(R;Y)$ when
two priors have different output laws. If both attained the same
capacity, their mixture would strictly improve $I_P(R;Y)-c\mathbb E_P R$
above its maximum of zero. This proves uniqueness.

For any supported $a,r$ we can vary $P$ by $u(\delta_r-\delta_a)$
in both directions. The output divergence to $Q_P$ is $O(u^2)$, because
$W_j/Q_P\le1/P(j)$ for $j=a,r$ and $D\le\chi^2$. By expanding
$I(P+u(\delta_r-\delta_a))-c\mathbb E_{P+u(\delta_r-\delta_a)}R$
using the reference $Q_P$, optimality forces
$D(W_r\|Q_P)-cr=D(W_a\|Q_P)-ca$. Averaging over $P$ makes this
common value zero. Since $D(W_r\|Q_P)\le\ln(1/P(r))$ on the support,
we obtain $P(r)\le e^{-cr}$.

Infinite support of $P_p$ follows from Claim 4 of the
[earlier certified-bounds attempt](2026-11-30-claude-opus-5-5-certified-bounds.md).
For the Gamma experiment, the same perturbation argument applies.
If a prior has maximum support point $m$, its output density satisfies
$Q_P(t)\le e^{-t}(1+t)^{m-1}$. Under $W_r=\mathrm{Gamma}(r,1)$,
Jensen's inequality bounds $\mathbb E\ln(1+G)$ by $\ln(1+r)$.
The Gaussian maximum-entropy bound gives
$h(W_r)\le\tfrac12\ln(2\pi e r)$. Hence
$D(W_r\|Q_P)\ge r-O_m(\ln(1+r))$, exceeding $cr$ for large $r$
because $c\le\ln 2<1$. For a prior augmented to
$P_u=(1-u)P+u\delta_r$, the divergence chain rule and
$D(Q_P\|Q_{P_u})\ge0$ give
$$
I(P_u)-c\mathbb E_{P_u}R\ge
 (1-u)(I(P)-c\mathbb E_P R)+u(D(W_r\|Q_{P_u})-cr).
$$
Fatou's lemma for the nonnegative divergence integrand
$w_r\ln(w_r/Q_{P_u})-w_r+Q_{P_u}$ shows that the last parenthesis
is positive for all sufficiently small $u>0$. A finite-support
optimizer is therefore impossible.

Finally, by Claim 1 the laws $P_p$ obey $P_p(r)\le e^{-C_\Gamma r}$,
uniformly in $p$. Thus every sequence $p\uparrow1$ has a further
subsequence on which the inputs converge pointwise and their means
converge. By (3), these priors achieve Gamma-channel rates at least
$C_\Gamma-q/(2p)$. Upper semicontinuity for the Gamma experiment
and uniqueness force the limit to be $P_\Gamma$. The common
exponential envelope upgrades pointwise convergence to
$\sum_{r\ge1}r|P_p(r)-P_\Gamma(r)|\to0$.

### 3. Large-noise expansion and passage to capacity

First suppose an integer $K$ is supported on $\{0,\ldots,m\}$ with law
$\nu$, and $Z\sim\mathrm{Pois}(\lambda)$ is independent. As
$\lambda\to\infty$,
$$
\lambda I(K;K+Z)=\tfrac12\operatorname{Var}_\nu(K)+O_m(\lambda^{-1/2}),
\tag{4}
$$
uniformly in $\nu$. To prove this, let
$L_k(n)=(n)_k/\lambda^k$, $L_\nu=\sum_k\nu(k)L_k$, and
$\phi(u)=u\ln u-u+1$. By the divergence chain rule,
$I(K;K+Z)=\mathbb E[\sum_k\nu(k)\phi(L_k(Z))-\phi(L_\nu(Z))]$.
For all $u\ge0$ the error of the second-order expansion at 1 is bounded
by $|\phi(u)-(u-1)^2/2|\le C|u-1|^3$. This follows from Taylor
expansion near 1 and boundedness of the ratio away from 1, including at
zero and infinity.

For fixed $k\le m$, $\|L_k(Z)-1\|_3=O_m(\lambda^{-1/2})$. Indeed
$L_k(Z)=\prod_{i=0}^{k-1}(1+(Z-\lambda-i)/\lambda)$ and
$\mathbb E|Z-\lambda|^{3j}=O_j(\lambda^{3j/2})$ for fixed integers $j$.
For the moment bound, the even moment of order $6j$ is
$O_j(\lambda^{3j})$ by expanding
$\exp(\lambda(e^t-1-t))$, and Cauchy–Schwarz gives the bound at $3j$.
Minkowski's inequality gives the same $L^3$ bound for $L_\nu-1$.
The second-order term can be evaluated using
$$
\mathbb E[(L_k(Z)-1)(L_l(Z)-1)]
=\sum_{j=1}^{\min(k,l)}\binom{k}{j}\binom{l}{j}j!\lambda^{-j}
=kl/\lambda+O_m(\lambda^{-2}).
$$
This identity follows by counting the $j$ shared entries in a pair
of ordered selections of sizes $k,l$ and using
$\mathbb E[(Z)_a]=\lambda^a$. The averaged quadratic term minus
the mixture quadratic term is therefore
$\operatorname{Var}_\nu(K)/(2\lambda)+O_m(\lambda^{-2})$.
The third-moment bound controls the expansion error and proves (4).

For priors supported in $\{1,\dots,m\}$, apply (4) to
$K=R-1$ conditionally on $G=t$, with $\lambda=pt/q$.
The result is uniform in the posterior law, and (2) bounds
$I_P(R;S\mid G=t)/q$ by
$\mathbb E[R(R-1)\mid G=t]/(2pt)$. After multiplying by the
density of $G$, the bound is at most
$\sum_{r=2}^m r(r-1)t^{r-2}e^{-t}/(2p(r-1)!)$, integrable uniformly
for $p\ge1/2$. Dominated convergence, also valid for the supremum of
the error over priors on this finite alphabet, gives
$$
\frac{J_p(P)}{q}-A(P)\longrightarrow0,\qquad
 A(P)=\tfrac12\mathbb E_P[\operatorname{Var}(R\mid G)/G].
\tag{5}
$$
Here the quadratic term at fixed $t$ gives $1/p\to 1$. The functional
$A(P)$ is continuous on the finite simplex by the same domination:
the Gamma density is positive for $t>0$ and the posterior is continuous
in the prior at each such $t$.

To extend (5) uniformly over priors with uniformly vanishing cost in
their tails, set $a=P(R\le m)>0$ and $P^{\le m}=P(\cdot\mid R\le m)$.
There are two truncation estimates:
$$
\begin{aligned}
0 &\le J_p(P)-aJ_p(P^{\le m})
     \le \frac{q}{2p}\sum_{r>m}rP(r),\\
0 &\le A(P)-aA(P^{\le m})
     \le \frac12\sum_{r>m}(r-1)P(r).
\end{aligned}
\tag{6}
$$
For the first, at $G=t$ write $Q_L$ for the law of $S-1$ conditioned
on $R\le m$ and $Q$ for its full law. The chain rule gives the
conditional information minus its low-input part as
$$
\sum_{r>m}P(r\mid G=t)D(V_{r-1}\|Q_L)-D(Q\|Q_L).
$$
This is nonnegative by decomposing the information using the threshold
indicator. By convexity of divergence in its second argument, the first
term is bounded by the average of $D(V_{r-1}\|V_{l-1})$ over low inputs
$l\le m$. For $r>m\ge l$ this is $D(V_{r-l}\|V_0)$, bounded by
$r(r-1)/(2\lambda)$ by (2). This proves the first bound after integration.
For the second, the conditional variance decomposition over the same
threshold bounds the variance minus its low-input part by
$\sum_{r>m}P(r\mid G=t)(r-1)^2$. Specifically, the high-input variance
and the between-group term together are at most the high-input second
moment about the low-input mean, which lies in $[1,m]$. Again use
$\mathbb E[1/G\mid R=r]=1/(r-1)$ for the high inputs. The estimates
also hold when the high-input event has probability zero.

Equations (5)–(6) apply uniformly to $P_\Gamma$ and $P_p$ by their
common exponential envelope. They also show $A(P_p)\to A(P_\Gamma)$
by finite-simplex continuity and truncation. Optimality for each
channel gives the bounds
$$
\frac{J_p(P_\Gamma)}{\mathbb E_{P_\Gamma}R}
\le C(p)-C_\Gamma
\le \frac{J_p(P_p)}{\mathbb E_{P_p}R}.
$$
Divide by $q$ and take the limit, using mean convergence, to obtain Claim 3.
Since $P_\Gamma$ has more than one support point and all Gamma densities
are positive for $t>0$, the posterior variance is positive there.
Bounding it by $\mathbb E[(R-1)^2\mid G]$ and integrating gives
$A(P_\Gamma)\le(\mathbb E_{P_\Gamma}R-1)/2$.

## Verification

The proof is analytical and awaits independent review. I checked the
Gamma factorization directly in (1), the separate zero-shift term in the
inverse-Gamma bound, and the truncation for the moving optimizer in (6).
The expansion gives a limiting variational problem and its first-order
coefficient. Global convexity remains open.

I checked the run-length reduction and geometric results in [1, 2], the
published abstract of the numerical work [3], the related channels in
[4, 5], the sticky-channel lower bounds in [6], and both earlier attempts in this directory. Searches for
“geometric sticky channel gamma capacity limit,” “geometric duplication
capacity gamma Poisson limit information run length,” and “shifted
Poisson mutual information large intensity” did not turn up this
capacity expansion. The direct attainment argument fills the existence
gap left by the earlier infinite-support proof. Claim 2's exponential
bound is an upper envelope for the masses. It leaves their matching
tail rate and the location of support gaps open.

## Dead ends

A fixed-prior convergence proof from $qS\Rightarrow G$ gives no
rate uniform over priors and does not justify taking suprema.
Even the fixed-prior first-order expansion in (4) depends on the
support cutoff. The exact conditional-noise representation in (1),
tail-cost estimate (6), and optimizer envelope provide the needed
uniformity.

## References

- [1] M. Mitzenmacher, “Capacity bounds for sticky channels,” *IEEE Trans. Inf. Theory*, vol. 54, no. 1, pp. 72–77, 2008. [Author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf).
- [2] M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper bounds for sticky and related channels.” [arXiv:1806.06218v2](https://arxiv.org/abs/1806.06218v2).
- [3] H. Mercier, V. Tarokh, and F. Labeau, “Bounds on the capacity of discrete memoryless channels corrupted by synchronization and substitution errors,” *IEEE Trans. Inf. Theory*, vol. 58, no. 7, pp. 4306–4330, 2012. [DOI](https://doi.org/10.1109/TIT.2012.2191682).
- [4] M. Kovačević, “The capacity of a family of sticky channels.” [arXiv:2607.28281](https://arxiv.org/abs/2607.28281).
- [5] C. Bouette, S. Pearson, R. Con, and J. Ribeiro, “Capacity of additive-noise sticky channels.” [arXiv:2608.01433](https://arxiv.org/abs/2608.01433).
- [6] A. R. Iyengar, P. H. Siegel, and J. K. Wolf, “On the capacity of channels with timing synchronization errors,” *IEEE Trans. Inf. Theory*, vol. 62, no. 2, pp. 793–810, 2016. [Author copy](https://cmrr-star.ucsd.edu/static/pubs/Capacity_TI.pdf).
- Earlier attempts: [grid numerics](2026-11-28-claude-opus-5-5-convexity-numerics.md) and [certified bounds and infinite support](2026-11-30-claude-opus-5-5-certified-bounds.md).
