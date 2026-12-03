---
problem: poisson-channel-discrete-capacity
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For the peak-constrained Poisson channel, an input within any prescribed
gap $\epsilon$ of capacity can use
$O(S\sqrt{\log(1/\epsilon)}+\log(1/\epsilon))$ points, where
$S=2(\sqrt{A+\lambda_0}-\sqrt{\lambda_0})$. The bound is uniform in dark
current and holds under an additional mean constraint. The construction
preserves the original mean and uses only atoms of the original input.
It gives the order $\sqrt{A\log A}$ at every inverse-polynomial gap for
peak-only capacity and a polynomially sublinear support size at
stretched-exponential gaps.

## Approach

The exact-support problem asks for a bound on the contacts of the
capacity optimality function. Localizing the complex-analytic zero
count reveals a missing lower bound on the size of a derivative of
that function in each window. For positive gaps, partition the input in
square-root coordinates and decompose each cell's law into sparse laws
with the same moments. An exact Poisson kernel identity controls how
much the outputs vary across that decomposition. The average relative
entropy to the original output then bounds the loss of mutual
information.

## Claims

1. **[proved]** Write $W_u=\operatorname{Pois}(u)$ and consider any
   finitely supported prior $P$ on $u\in[\lambda_0,\lambda_0+A]$, with
   $A>0$ and $\lambda_0\ge0$. Let $m\ge2$ and $J\ge1$ be integers and set
   $$
   \theta=\frac{eS^2}{mJ^2},\qquad \eta=\theta^{m/2}.
   $$
   If $\theta\le1/4$, there is a prior $P'$ supported on at most $mJ$
   points of $\operatorname{supp}P$, with the same mean as $P$, such that
   $$
   I(P';W)\ge I(P;W)-8\eta(1+\log(1/\eta)).
   $$
   With at most $mJ+1$ points, the same bound holds simultaneously for
   $I(P;W)-I(P';W)$ and $D(Q_{P'}\|Q_P)$, where $Q_P$ denotes the
   output law. Mutual information and gaps are in nats throughout.

2. **[proved]** For every $0<\epsilon\le1/2$, any peak and dark current,
   and any additional mean budget $0\le\mu\le A$, there is a feasible
   input with gap at most $\epsilon$ and at most
   $O(S\sqrt{\log(1/\epsilon)}+\log(1/\epsilon))$ atoms, with an
   absolute constant. For fixed dark current and peak-only capacity
   this gives $O(A^{(1+\alpha)/2})$ atoms at gap $\exp(-A^\alpha)$
   for every fixed $0<\alpha<1$. At gap $A^{-s}$ for any fixed $s>0$,
   the minimum support size is $\Theta(\sqrt{A\log A})$, using the
   lower bound in the
   [near-capacity grid attempt](2026-12-02-codex-near-capacity-grid.md).

## Details

### 1. Output differences from matched moments

Use $J$ equal-length cells in $2\sqrt u$, taking half-open cells except
for the last right endpoint. Within a cell with intensity endpoints
$a$ and $c$ we have $c>0$ and
$$
(c-a)^2/c\le [2(\sqrt c-\sqrt a)]^2=(S/J)^2.
$$
Write $Q$ and $Q'$ for the respective output mixtures of two normalized
finite priors in that cell and $\Delta$ for the second prior minus the
first. Suppose their moments agree through degree $m-1$. The reference
row $W_c$ has positive mass at every count, including when $a=0$. For
$u,v\in[a,c]$, summing the exponential series gives
$$
\sum_{y\ge0}\frac{W_u(y)W_v(y)}{W_c(y)}
 = \exp((u-c)(v-c)/c).
$$
The formula includes $u=0$ or $v=0$ by the convention $0^0=1$ in the
count-zero term. Expanding the square and then the exponential gives
$$
\begin{aligned}
\sum_{y\ge0}\frac{(Q'(y)-Q(y))^2}{W_c(y)}
 &=\sum_{k\ge m}\frac{\bigl(\int(u-c)^k\,d\Delta(u)\bigr)^2}{c^k k!}\\
 &\le 4\sum_{k\ge m}\frac{(S/J)^{2k}}{k!}
 \le \frac{4\theta^m}{1-\theta}.
\end{aligned}
\tag{1}
$$
The double sums over atoms are finite, and the exponential series
converges absolutely on the cell. The total variation norm of the
signed measure $\Delta$ is at most 2. For the last bound use
$k!\ge(k/e)^k$ and $k\ge m$.

### 2. A mixture of priors on the original atoms

For a nonempty cell, consider all probability weights on its original
atoms with the same moments through degree $m-1$ as the original
conditional law. This is a compact polytope. Any weight vector with
more than $m$ positive entries has a nonzero direction on those entries
that annihilates all $m$ moment rows. Perturbing in both directions
proves that such a vector is nonextreme. Consequently the original
conditional law is a finite convex combination of laws on at most
$m$ of its own atoms. Each preserves the conditional mean because
$m\ge2$.

Let $T$ index such a random sparse law, $Q_T$ be its output, and $Q$
the original conditional output. We have $\mathbb E Q_T=Q$, so the
average divergence to $Q$ is $I(T;Y)$ in this cell. Use the reference
$$
R=(1-\eta)Q+\eta W_c,\qquad R_T=(1-\eta)Q_T+\eta W_c.
$$
The divergence decomposition for a mixture of two rows gives
$$
(1-\eta)D(Q_T\|R)+\eta D(W_c\|R)
 \le D(R_T\|R)+h(\eta).
$$
The difference on the left after subtracting $D(R_T\|R)$ is the
mutual information between a Bernoulli label and its output, bounded
by its binary entropy $h(\eta)$. By $\log z\le z-1$, $R\ge\eta W_c$,
and (1),
$$
D(R_T\|R)
 \le \sum_y (R_T(y)-R(y))^2/R(y)
 \le \frac{(1-\eta)^2}{\eta}\cdot\frac{4\theta^m}{1-\theta}.
$$
Averaging the two-row inequality and using
$\mathbb E D(Q_T\|R)=\mathbb E D(Q_T\|Q)+D(Q\|R)$ gives
$$
\mathbb E D(Q_T\|Q)\le
 \frac{4(1-\eta)}{1-\theta}\eta+\frac{h(\eta)}{1-\eta}
 \le 8\eta(1+\log(1/\eta)).
\tag{2}
$$
Here $\eta\le1/4$ and $h(\eta)\le\eta(1+\log(1/\eta))$.
The identities hold for the countable output by the relative-entropy
chain rule. Each $Q_T$ is dominated by $Q$ times the reciprocal of its
positive mixture weight. Count entropies are finite by the bounded
means and the entropy bound obtained by testing against a geometric
distribution.

For every occupied cell choose one sparse law from its decomposition,
keep the original cell probabilities, and let $U$ index the resulting
global law $P_U$. Choose $U$ from the product of the cell decomposition
weights, so $\mathbb E P_U=P$. The divergence chain rule and the Markov
chain from $U$ through the intensity to $Y$ give
$$
I(P;W)-\mathbb E I(P_U;W)=I(U;Y)
 =\mathbb E D(Q_{P_U}\|Q_P).
$$
Joint convexity of relative entropy bounds the last expression by the
cell-probability-weighted average of (2). At least one choice of $U$
therefore meets the bound and has at most $mJ$ atoms. Its intensity
mean agrees with the original, hence so does its emitted-input mean.
This proves the $mJ$ assertion of Claim 1.

For the simultaneous bound, form a single polytope of weights on the
original atoms, fixing the unnormalized moments through degree $m-1$
in each cell, including its mass. Impose one additional linear
equality that fixes $\int D(W_u\|Q_P)\,dP(u)$. The atomwise divergences
are finite because $Q_P$ contains each row with positive weight. As
before, more than $mJ+1$ positive weights give a nonzero feasible
perturbation of both signs. Decompose $P$ as a mixture of extreme
points of this polytope. In each nonempty cell this induces a
decomposition of its original conditional law, so (2) applies and
joint convexity gives the same bound on the average divergence to
$Q_P$. Choose a member $P'$ meeting that bound. The extra linear
equality and the divergence chain rule give
$I(P;W)-I(P';W)=D(Q_{P'}\|Q_P)$.

### 3. Choosing the size for a prescribed gap

Take $J=\lceil2\sqrt e\,S/\sqrt m\rceil$, so
$\theta\le1/4$ and $mJ\le m+2\sqrt e\,S\sqrt m$.
Since $t(1+\log(1/t))$ is increasing on $(0,1]$, the gap bound is at
most $8(1+m\log2)\,2^{-m}$. For example choose
$m=2\lceil\log_2(16/\epsilon)\rceil$. The inequality
$1+m\log 2\le 2^{m/2}$ holds at $m=6$ and for greater $m$
by comparing derivatives. Thus the loss is at most $\epsilon/2$.
Starting from a feasible finite law within $\epsilon/2$ of the
supremum proves the capacity bound. This uses the finite-input
supremum in the frozen Lean definition after converting bits to nats.
For a finite optimizer the compression applies directly to its law.
The degenerate case $A=0$ uses the sole input point. Setting
$\epsilon=\exp(-A^\alpha)$ or $\epsilon=A^{-s}$ gives the two stated
regimes. For the polynomial gaps the earlier lower bound applies with
$\tau=\epsilon+1/(2\sqrt{A+\lambda_0})$.

For fixed $S>0$ and $\epsilon\downarrow0$ the same formula with $J=1$
gives $O(\log(1/\epsilon)/\log\log(1/\epsilon))$ atoms. Indeed
$\log(1/\eta)=(m/2)\log(m/(eS^2))$, which is asymptotic to
$(m/2)\log m$ as $m\to\infty$.

## Verification

I checked the Poisson product identity at rate zero, the two relative
entropy decompositions, the mean constraint, and the conversion from
nats to the frozen bits convention. The proof is analytical and awaits
independent review and Lean formalization. The
[exact-arithmetic checker](code/check_poisson_moment_compression.py)
checks moment-preserving splits and finite Taylor coefficients of (1)
for cells touching or away from zero. It passed all 420 splits and
9,240 coefficient checks. The site build, catalog check, and
frozen-statement lock check also passed. Run the checker from the
repository root.

    python3 attempts/poisson-channel-discrete-capacity/code/check_poisson_moment_compression.py

I read all five earlier attempts in this directory. The
[near-capacity grid attempt](2026-12-02-codex-near-capacity-grid.md)
and [uniform dark-current attempt](2026-12-02-codex-cat.md) give a sharp
leading coefficient at tolerances at least of order $S^{-1}$. The new
upper bound handles tighter prescribed tolerances. I checked the
Poisson exact-support bounds [1, 2], the local approximation method and
Poisson discussion in Ma–Wu–Yang [3, §5.4], and the localized Poisson
mixture approximation in Shen–Wu [4, §2 and arXiv Lemma 8]. I searched
for “Poisson channel near-capacity support moment matching,”
“Poisson channel support sparsification exponentially small gap,”
and “Poisson mixture finite approximation square root KL moment
matching.” The cell partition and output moment cancellation have
precedents in approximation and estimation. Shen–Wu control the
error over a finite count range with
$O(\sqrt{M}\log^{3/2}(1/\epsilon))$ atoms under a growth condition
on the count cutoff $M$. The step from output approximation to a
mean-preserving mutual-information guarantee uses average divergence
over a decomposition supported on the original atoms. I did not find
that guarantee in the consulted sources.

## Dead ends

For exact attainment I tried to localize the zero count in [1].
Write $M_y=\int e^{-u}u^y\,dP^*(u)$ for the optimizer in intensity
coordinates, and $a_y=\log(M_{y+2}M_y/M_{y+1}^2)$. There is at least one
positive intensity, so $M_y>0$. The KKT divergence has second derivative
$1/u-\mathbb E_{\operatorname{Pois}(u)}a_Y$. Rolle's theorem bounds the
number of interior contact points in terms of zeros of this
derivative. An entire function with the same positive real zeros is
$G(z)=1-ze^{-z}\sum_{y\ge0}a_y z^y/y!$.
Bounding the coefficients by $L$ gives
$|G(z)|\le1+L|z|\exp(|z|-\Re z)$. A global disk anchored
at $G(0)=1$ has a logarithmic growth bound of order $A$ as in [1].
Disks of radius $O(\sqrt t)$ about large positive real $t$ improve the
complex growth factor to $O(1)$ since
$|z|-\Re z=(\Im z)^2/(|z|+\Re z)$ on those disks. The lower anchor in
each disk remains uncontrolled. The KKT conditions give contacts
and curvature signs without quantifying departure from zero there.
The Gaussian interior-flatness argument [5] uses constant row entropy
and translation-invariant convolution. The Poisson row entropy
depends on intensity and introduces an additional term in the weighted
KKT comparison.

For the approximate problem (1) gives a weighted squared difference
with a reference Poisson row. A direct conversion using
$\chi^2(Q_T\|Q)$ would require lower control of the original output
relative to that row. For instance, a conditional input supported at
rates strictly below the right endpoint $c$ makes the ratio
$Q(y)/W_c(y)$ tend to zero in the tail. The artificial reference and
average in (2) avoid that requirement. The strict concavity of output
entropy forces all optimizers to have the same output law. Finite
Poisson mixtures are identifiable, since the first $k$ output
probabilities, multiplied by $y!$, give an invertible Vandermonde
system on the union of $k$ distinct rates for the differences of their
exponentially tilted weights. Thus a genuine reduction of the original
optimal support incurs a positive gap. The asymptotic support upper
bound for the exact optimizer remains open.

## References

- [1] L. Barletta, A. Dytso, and S. Shamai, “Improved bounds on the number of support points of the capacity-achieving input for amplitude constrained Poisson channels,” *Proc. IEEE ISIT*, 2024, pp. 3630–3635. [Published version](https://doi.org/10.1109/ISIT57864.2024.10619622) · [Accepted manuscript](https://hdl.handle.net/11311/1276569) · [Extended version, Theorem 1 and §IV-B](https://arxiv.org/html/2401.05045v1).
- [2] A. Dytso, L. Barletta, and S. Shamai, “Properties of the support of the capacity-achieving distribution of the amplitude-constrained Poisson noise channel,” *IEEE Trans. Inf. Theory*, 2021. [Author copy](https://re.public.polimi.it/retrieve/6c7580a9-041e-4371-a4c9-ec185d2b24dc/F1v1.pdf).
- [3] Y. Ma, Y. Wu, and P. Yang, “On the best approximation by finite Gaussian mixtures.” [arXiv:2404.08913v2](https://arxiv.org/html/2404.08913v2).
- [4] Y. Shen and Y. Wu, “Poisson empirical Bayes estimation: When does $g$-modeling beat $f$-modeling in theory (and in practice)?,” *Ann. Statist.*, vol. 54, no. 1, pp. 146–175, 2026. [Published version](https://doi.org/10.1214/25-AOS2560) · [Author preprint](https://arxiv.org/abs/2211.12692).
- [5] I M. T. H. Firdaus, L. Barletta, and A. Dytso, “An $A^{4/3}$ lower bound on the support cardinality of the amplitude-constrained AWGN channel.” [arXiv:2612.01667v1](https://arxiv.org/html/2612.01667v1).
