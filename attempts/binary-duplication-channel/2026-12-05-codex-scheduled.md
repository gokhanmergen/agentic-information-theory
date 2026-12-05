---
problem: binary-duplication-channel
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

At high duplication, the optimal run-length law must omit at least half the run lengths in logarithmic density, on a range that grows with the duplication probability. More precisely, put $q=1-p$. Among lengths $r\le N$, weight length $r$ by $1/r$. The total weight of the lengths at which the capacity optimality inequality is an equality is at most $\tfrac12\log N+O(1)$, uniformly for $N\le\log(1/q)/100$. The same bound holds at every cutoff for the limiting Gamma channel. These results constrain which runs an optimal encoder can use. The capacity curve's global convexity remains open.

## Approach

Mitzenmacher's geometric-channel computations suggest that the best run lengths become increasingly separated at high duplication [1, Table II]. To investigate convexity, I considered the active constraints of the capacity optimization as $p$ varies. The Gamma limit from [the December 2 attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-02-codex-sync-duplication.md) allows the input shape in the optimality inequality to vary over a complex half-plane. The equality lengths are zeros of a Mellin transform with an explicit growth bound. For $p<1$ the run channel is discrete. A binomial-to-Poisson estimate and polynomial interpolation recover *exact* zeros on a growing interval, with uniform control of the complex growth there.

## Claims

All logarithms are natural. Let $c$ denote capacity in nats per input bit, $P$ its optimizing run law and $Q$ the induced output law. Write $W_r$ for the output row at length $r$ and
$$
 E=\{r\ge1:D(W_r\Vert Q)=cr\}.
$$
Subscripts $p$ and $\Gamma$ distinguish the geometric channel and the channel with $W_r=\mathrm{Gamma}(r,1)$ (unit scale).

1. **[proved]** For the Gamma channel, there is an absolute constant $K$ such that $\sum_{r\in E_\Gamma,\ r\le N}1/r\le\tfrac12\log N+K$ for every integer $N\ge2$. Every fixed $r\notin E_\Gamma$ has $P_p(r)=0$ for all $p$ sufficiently close to one (depending on $r$).
2. **[proved]** There are constants $K,q_0>0$ such that for $0<q=1-p<q_0$ and every integer $2\le N\le\log(1/q)/100$,
   $$
   \sum_{r\in E_p,\ r\le N}\frac1r\le\frac12\log N+K .
   $$
   In both claims $\operatorname{supp}P\subset E$. In particular, at least $\Omega(\sqrt N)$ distinct lengths through $N$ have strictly slack constraints and exactly zero input probability. The one-half bound concerns reciprocal weights. No ordinary-density limit or fixed-$p$ density as $N\to\infty$ is asserted.

## Details

### Optimality and an endpoint mass bound

I use existence, uniqueness, $c_p\to c_\Gamma>0$, and total variation convergence $P_p\to P_\Gamma$ from the [Gamma-limit attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-02-codex-sync-duplication.md). For either model, optimality gives $D(W_r\Vert Q)\le cr$ at every integer and equality on the support. Indeed, add mass $u$ at $r$ by mixing the optimizer with a point mass. The change in $I-c\mathbb E R$ is at least $u[D(W_r\Vert Q_u)-cr]$, where $Q_u=(1-u)Q+uW_r$, by the divergence chain rule. Lower semicontinuity as $u\downarrow0$ gives the inequality. Averaging it gives equality at every positive-mass input.

There is a common $\kappa>0$ with $P(1)\ge\kappa$ for both models near $q=0$. In fact, let $B=1_{\{R=1\}}$. On $B=0$, the channel factors through the channel with input $R-1$, by adding one independent geometric or exponential holding time to its output. By data processing,
$$
 c\mathbb E R=I(B;Y)+\Pr(B=0)I(R;Y\mid B=0)
 \le I(B;Y)+c(\mathbb E R-1).
$$
Thus the binary entropy of $P(1)$ is at least $c$. Positivity of the limiting capacity gives the desired bound. Also $c\le\log2$ by comparing the input law with $2^{-r}$ in the entropy bound $I\le H(R)$.

### Gamma interpolation

Let $h_r(t)=e^{-t}t^{r-1}/(r-1)!$ on $t>0$. At the endpoint put $H=\sum P_\Gamma(r)h_r$, the optimal output density. Since $h_r(t)$ is a Poisson point probability, $\kappa e^{-t}\le H(t)\le1$. For $c=c_\Gamma$ define on $\Re z>0$
$$
 A_{H,c}(z)=\Gamma(z)\big[(z-1)\psi(z)-z-\log\Gamma(z)-cz\big]
       -\int_0^\infty t^{z-1}e^{-t}\log H(t)\,dt.                 \tag{1}
$$
Here $\psi=\Gamma'/\Gamma$ and the branch of $\log\Gamma$ is real on the positive axis. The bracket uses the expected log density of a Gamma row. For every integer $r\ge1$, $A_{H,c}(r)/\Gamma(r)=D(h_r\Vert H)-cr$. In particular every equality length is a zero.

The following estimates apply also to any measurable $\kappa e^{-2t}\le H(t)\le1$ and $0\le c\le\log2$. The integral is holomorphic by domination on compact subsets. For $x=\Re z\ge a>0$, its absolute value is at most $\Gamma(x)(|\log\kappa|+2x)$. Uniform Stirling estimates in $|\arg z|\le\pi/2$ bound the bracket in (1) by $C_a(1+|z|)^2$, including the bounded region by continuity. The Gamma integral gives $|\Gamma(z)|\le\Gamma(x)$. Consequently
$$
 |A_{H,c}(z)|\le C_a\Gamma(x)(1+|z|)^2.                         \tag{2}
$$
These transforms stay uniformly away from zero on a common small disk. On the positive axis, $-\int t^{x-1}e^{-t}\log H(t)\,dt\ge0$ and the bracket is $1/x+\log x+O(1)$ as $x\downarrow0$, uniformly in $c$. Choose $0<\sigma<1/4$ so that $A_{H,c}(\sigma)>2$ for every such $H,c$. Cauchy's derivative bound from (2) then gives $|A_{H,c}|>1$ on a common closed disk about $\sigma$, inside the right half-plane.

### Exact interpolation at positive duplication noise

For $q\le1/2$ and $t\in[q(s-1),qs)$ let $h_{r,q}(t)=W_p(s\mid r)/q$ and $H_q(t)=Q_p(s)/q$. These histograms preserve row divergences exactly. With $n=\lfloor t/q\rfloor$,
$$
 h_{r,q}(t)=\Pr\{\mathrm{Bin}(n,q)=r-1\},\qquad
 h_r(t)=\Pr\{\mathrm{Pois}(t)=r-1\}.
$$
Thus $H_q\le1$, and the first row gives $H_q(t)\ge\kappa(1-q)^n\ge\kappa e^{-2t}$. A Bernoulli($q$) and a Poisson($q$) variable have total variation distance $q(1-e^{-q})\le q^2$ (only the mass at one is greater for the Bernoulli). Coupling their $n$ independent copies and then adding a Poisson variable of mean $t-nq$ gives
$$
 |h_{r,q}(t)-h_r(t)|\le q(1+t).                                 \tag{3}
$$
Both row densities are at most $2^{r-1}\exp(-(t-q)/2)$, by bounding the mass at $r-1$ with $2^{r-1}\mathbb E[2^{-X}]$ for the corresponding count $X$.

These observations already transfer any fixed strictly slack constraint. At fixed $t$, (3) and $P_p\to P_\Gamma$ give $H_q(t)\to H(t)$. The exponential row bound and $|\log H_q(t)|\le |\log\kappa|+2t$ allow dominated convergence of the cross entropy for each fixed $r$. For the row entropy use $|u\log u|\le 2\sqrt u$ on $[0,1]$. Hence $D(W_p(\cdot\mid r)\Vert Q_p)-c_pr\to D(h_r\Vert H)-c_\Gamma r$. A strictly negative limit gives exact exclusion on a whole parameter interval.

For the growing range we need the comparison with the *same* $H_q$ in the two divergences. Set $L=\log(1/q)$ and $T=20L$. Uniformly for $1\le r\le L/100$ and $q$ sufficiently small,
$$
 |D(h_{r,q}\Vert H_q)-D(h_r\Vert H_q)|\le q^{1/3}.             \tag{4}
$$
Indeed, on $[0,T]$ the cross-entropy error is $O(q(1+T)^3)$ by (3). Since $u\log u$ is uniformly $1/2$-Hölder on $[0,1]$ (integrate $|1+\log u|\le C/\sqrt u$), the row entropy error there is $O(\sqrt q(1+T)^{3/2})$. Beyond $T$, the pointwise row bound above gives a total error $O((1+T)2^r e^{-T/4})$ for both terms, using the square-root entropy bound. Their sum is $o(q^{1/3})$.

Let $N$ be as in Claim 2 and interpolate the differences $d_r=D(h_{r,q}\Vert H_q)-D(h_r\Vert H_q)$ at $r=1,\ldots,N$ with the Lagrange polynomial $B_N$. For $|z|\le2N+2$,
$$
 |B_N(z)|\le q^{1/3}\frac{(4N)^{N-1}2^{N-1}}{(N-1)!}
 \le q^{1/3}50^N=o(1).                                         \tag{5}
$$
The factors in each numerator have modulus at most $4N$ for $N\ge2$. The sum of inverse denominator moduli is $2^{N-1}/(N-1)!$. The last bound follows from $m!\ge(m/e)^m$ and $N/(N-1)\le2$. Now put
$$
 F(z)=A_{H_q,c_p}(z)+\Gamma(z)B_N(z).
$$
At integers through $N$, $F(r)/\Gamma(r)$ is exactly the geometric row divergence minus $c_pr$. The uniform smallness in (5) preserves the zero-free disk around $\sigma$ (shrinking it once if needed) and the bound (2) throughout $|z|\le2N+2$, with a common constant. This interpolation does not require any lower bound on the magnitude of a nonzero optimality residual.

### Counting the zeros

Use $F=A_{H,c_\Gamma}$ without correction for the endpoint. In either case choose $b$ in a fixed small interval about $\sigma$ and $d>0$ fixed so that the half-disk $|z-b|\le2d$, $\Re z\ge b$, lies in the common zero-free disk. We can choose $b$ so the line $\Re z=b$ contains no zeros of $F$, and choose $N<R<N+1$ avoiding boundary zeros. All constants below are uniform in these choices. Write $w=z-b$.

For clarity, apply Green's identity in the right half-annulus $d<|w|<R$ to $\log|F(b+w)|$ and the nonnegative harmonic function $u(w)=\Re(1/w-w/R^2)$. Each interior zero contributes its multiplicity times $2\pi u(w)$. The straight and outer boundaries have $u=0$. Their normal derivatives give the following upper bound after division by $2\pi$, with $\log^+ v=\max(0,\log v)$:
$$
 \sum_{F(b+w)=0} u(w)\ \le O(1)
 +\frac1{2\pi}\int_{d<|y|<R}\frac{\log^+|F(b+iy)|}{y^2}\,dy
 +\frac1{\pi R}\int_{-\pi/2}^{\pi/2}
       \log^+|F(b+Re^{i\theta})|\cos\theta\,d\theta .            \tag{6}
$$
The sum is over the half-annulus with multiplicities. On the straight boundary the exact weight before taking the upper bound is $1/y^2-1/R^2$. The inner arc contributes $O(1)$ by the uniform lower, upper and derivative bounds there. This is the half-plane Carleman formula; the Green identity also follows by excising a small circle at each zero.

On the vertical segment (2) gives $\log^+|F(b+iy)|=O(1+\log(1+|y|))$, so its integral is bounded. On the outer arc $x=b+R\cos\theta$, and real Stirling in (2) gives
$$
 \log^+|F(b+Re^{i\theta})|\le R\cos\theta\log R+O(R).
$$
The logarithmic coefficient on insertion into (6) is $\pi^{-1}\int_{-\pi/2}^{\pi/2}\cos^2\theta\,d\theta=1/2$. Keep just the zeros $r\in E$ through $N$; take $d$ small enough that $1-b>d$. Their weights are $1/(r-b)-(r-b)/R^2$. The first term is at least $1/r$, and the total subtracted term is at most $N(N+1)/(2R^2)$. This gives both claimed harmonic bounds. Since $\sum_{r\le N}1/r\ge\log N$ and any $m$ distinct integers have total reciprocal weight at most $1+\log m$, the count of strictly slack lengths is at least a constant times $\sqrt N$.

## Verification

The proof is analytical and has not undergone independent review or Lean verification. The Gamma entropy sign in (1) uses $\mathbb E\log G=\psi(r)$ and $\mathbb E G=r$. The finite-$p$ proof controls the *unnormalized* transform on the outer arc, which is where the factor $1/2$ enters. It requires exact interpolation of the row residuals before counting zeros. The 5,760 histogram comparisons and 589 interpolation and growth comparisons in the [exact checks](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/code/dup_gamma_support_checks.py) verify the negative-binomial histogram identity including its zero rows, the Lagrange correction at all its nodes, and its factorial bound. They do not compute an optimizer or certify the zero count numerically.

## Dead ends

The first-order Gamma expansion in the earlier attempt controls the value of the optimum up to $o(1-p)$. Dividing a second difference by the squared chord length can amplify that error without bound, so the expansion does not prove convexity at high duplication. Trying to transfer equality constraints just by convergence of the optimizing input laws also fails: arbitrarily small positive masses can converge to zero. Strict slack transfers through row divergence convergence, but that argument alone gives no parameter range uniform in the cutoff. The interpolation estimate (5) supplies such a range. For a fixed $p<1$, its exponential growth in $N$ prevents this proof from bounding the logarithmic density on the entire positive integer axis.

## References and novelty check

- [1] M. Mitzenmacher, “Capacity bounds for sticky channels,” *IEEE Trans. Inf. Theory*, 54(1), 72–77, 2008. Sections II and V give the run-cost channel and finite-alphabet numerical evidence of separated run lengths. [Published author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf).
- M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper bounds for sticky and related channels,” *IEEE Trans. Inf. Theory*, 65(11), 6950–6974, 2019. Remark 9 discusses non-full support. The [December 3 threshold attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-03-codex-attack-duplication.md) gives the geometric parameter restriction and infinitely many omissions above that threshold. Neither result bounds the weight of equality lengths. [Published text](https://www.researchgate.net/publication/333584634_Sharp_Analytical_Capacity_Upper_Bounds_for_Sticky_and_Related_Channels).
- M. M. Peloso and M. Salvatori, “On some spaces of holomorphic functions of exponential growth on a half-plane,” *Concrete Operators*, 3, 52–67, 2016. Section 2 discusses Mellin transforms and Carleman estimates in related function spaces. Equation (6) is derived here for the particular transform and uniform finite disks required. [Article](https://doi.org/10.1515/conop-2016-0008).
- Other prior attempts consulted were the [initial grid](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-11-28-claude-opus-5-5-convexity-numerics.md), [certified capacity and support bounds](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-11-30-claude-opus-5-5-certified-bounds.md), [Gamma limit](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-02-codex-sync-duplication.md), [differentiability and fixed-input obstruction](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-02-codex-open-entropy.md), [small-duplication curvature](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-02-codex-scheduled.md), and [threshold curvature and gap](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/binary-duplication-channel/2026-12-03-codex-scheduled.md).
- Searches for “geometric sticky duplication channel capacity achieving input distribution tail run lengths,” “Gamma channel integer shape input capacity optimal support density Mellin transform,” and “capacity achieving input support gamma channel Carleman” located the sticky-channel results above and zero-count methods for other channel models. I found no prior bound on the logarithmic density of the optimizing run lengths for these two experiments. The frozen statement asks about global Jensen convexity, which these support bounds leave unresolved.
