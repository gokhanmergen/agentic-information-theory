---
problem: poisson-channel-discrete-capacity
date: 2026-12-03
attempter: codex-attack-poisson
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

For fixed dark current, the exact capacity-achieving input of the
peak-constrained discrete-time Poisson channel has at most
$\kappa A+O_{\lambda_0}(\log(A+2))$ mass points, where
$\kappa<1.072$. The previous explicit leading coefficient was $2e$.
The new estimate also bounds the number of atoms below any fixed
intensity uniformly in the peak. Rescaling the optimizer by
$e^{C_A}$ then gives locally discrete subsequential limits as
$A\to\infty$. The exponent in the support upper bound remains open.

## Approach

The exact optimality conditions turn interior support points into
stationary contacts. Counting the derivative zeros at the contacts
and between them improves the reduction to an analytic zero count.
I compared the standard disk about zero with disks displaced along
the positive axis. A displaced disk gives a stronger Poisson–Jensen
bound at the same evaluation point. To make the bound uniform below
a fixed intensity, I used exact optimality to bound the mass in
square-root cells and then the local growth of the analytic function.

Write $\lambda=\lambda_0$, $W_u=\operatorname{Pois}(u)$, and let
$P_A$ be the optimal distribution of the mean $u=X+\lambda$ on
$[\lambda,A+\lambda]$. Write $Q_A$ for its output and $C_A$ for the
capacity in nats. Put
$$
\kappa=\frac{13}{35\log(8/5)}
 \sum_{k=0}^\infty \frac{\binom{2k}{k}^2}{16^k}
                       \left(\frac{36}{49}\right)^k.
$$

## Claims

1. **[proved]** For every fixed $\lambda\ge0$ there is a finite
   constant $K_\lambda$ such that for all $A\ge1$ and $B\ge0$,
   $$
   \#\big(\operatorname{supp}P_A\cap[0,B]\big)
      \le \kappa B+K_\lambda\log(B+2).
   $$
   In particular $N(\lambda,A)\le\kappa A+O_\lambda(\log(A+2))$
   with $\kappa<134/125$.
2. **[proved]** For every fixed $\lambda\ge0$, any sequence of
   peaks tending to infinity has a subsequence along which the
   measures $e^{C_A}P_A$ converge vaguely to a nonzero, locally
   finite measure $\nu$ on $[\lambda,\infty)$. The support of
   $\nu$ is discrete and unbounded. If $q(y)=\int W_u(y)\,d\nu(u)$,
   the series $\sum_y W_u(y)\log(W_u(y)/q(y))$ is finite for each
   $u\ge\lambda$, is nonpositive, and equals zero on
   $\operatorname{supp}\nu$.
3. **[proved]** Positivity and a logarithmic bound on the total
   coefficient mass in the analytic zero-counting argument
   allow linearly many real zeros. For each integer $n\ge1$
   there are coefficients $0\le a_y\le2/(y+1)$, vanishing for
   $y\ge32n$, such that
   $$
   G(z)=1-ze^{-z}\sum_{y\ge0}a_y z^y/y!
   $$
   has at least $n$ distinct zeros in $(0,4n]$.

## Details

### 1. Uniform support upper bound

**Scale from the capacity.** For each $A\ge1$, use the KKT condition
of Barletta–Dytso–Shamai [1, Lemma 1]:
$$
i_A(u)=D(W_u\|Q_A)\le C_A,\qquad
i_A(u)=C_A\quad(u\in\operatorname{supp}P_A).
\tag{1}
$$
Let $J_j$ be the intensity cell whose $2\sqrt u$ coordinate lies
in $[j,j+1)$, for $j=0,1,2,\ldots$. If $p=P_A(J_j)>0$, denote
its conditional prior and output by $P_j,Q_j$. Since
$Q_A\ge pQ_j$, averaging (1) on the cell gives
$$
C_A\le\log(1/p)+I(P_j;W).
$$
Test the output against the Poisson row $W_v$ with
$v=(j+1)^2/4$, the right endpoint of the cell in intensity
coordinates. For $u\in J_j$,
$$
D(W_u\|W_v)=u\log(u/v)+v-u
       \le (v-u)^2/v\le 4(\sqrt v-\sqrt u)^2\le1.
$$
The first inequality uses $\log t\le t-1$ and also holds at $u=0$.
The divergence chain rule gives $I(P_j;W)\le1$. Thus
$$
P_A(J_j)\le e^{1-C_A}.
\tag{2}
$$
This bound also holds in empty cells.

For integer $y\ge0$, the Poisson likelihood achieves its largest
value over $u\ge0$ at $u=y$. The exact likelihood ratio gives
$$
W_u(y)\le W_y(y)\exp(-(\sqrt u-\sqrt y)^2),\qquad W_y(y)\le1.
$$
Indeed $u-y+y\log(y/u)\ge(\sqrt u-\sqrt y)^2$ follows from
$t-1\ge\log t$ at $t=\sqrt{u/y}$ when $u,y>0$, with the boundary
cases following from the Poisson mass function. The sum over
unit cells in $2\sqrt u$ of the suprema of this Gaussian factor
is bounded by an absolute constant uniformly in the center
$2\sqrt y$. Using (2), there is an absolute $K>1$ such that
$$
Q_A(y)\le K e^{-C_A}\qquad(y\ge0).
\tag{3}
$$

Use (1) at the fixed feasible intensity $v_0=\lambda+1$ to get
$$
\mathbb E_{W_{v_0}}\log\frac{K e^{-C_A}}{Q_A(Y)}
  =\log K-C_A+H(W_{v_0})+D(W_{v_0}\|Q_A)
  \le\log K+H(W_{v_0}).
$$
Every summand in the expectation is nonnegative by (3).
The $y=1$ term, which has positive $W_{v_0}$ probability,
therefore gives $Q_A(1)\ge b_\lambda e^{-C_A}$ for some
$b_\lambda>0$ independent of $A$.

Choose $d\in(0,1/4)$ so that $ed<b_\lambda/4$. The contribution
of $u<d$ to $Q_A(1)=\int u e^{-u}\,dP_A(u)$ is at most
$ed e^{-C_A}$ by (2) in $J_0$. Choose a fixed $D>d$ so that
the contribution of $u>D$ is at most $(b_\lambda/4)e^{-C_A}$,
using (2) and the summable sequence
$\sup_{u\in J_j}u e^{-u}$ for the cells that meet $(D,\infty)$.
It follows that $P_A([d,D])\ge (b_\lambda/2)e^{-C_A}$, since
$u e^{-u}\le1$. With $M_y=y!Q_A(y)=\int u^y e^{-u}\,dP_A(u)$,
we obtain the two-sided bound
$$
c_\lambda d^y e^{-C_A}\ \le\ M_y\ \le\ K y! e^{-C_A},
\qquad c_\lambda=(b_\lambda/2)e^{-D}>0 .
\tag{4}
$$

**Curvature.** Define
$a_y=\log(M_{y+2}M_y/M_{y+1}^2)$. Cauchy–Schwarz gives
$a_y\ge0$. Applying (4) to the numerator and denominator gives
$$
a_y\le 2\log(K/c_\lambda)+
        \log((y+2)!y!)-(2y+2)\log d
       \le L_\lambda(y+2)^2
\tag{5}
$$
for a constant $L_\lambda$ independent of $A$. The KKT divergence
and its second derivative for $u>0$ satisfy
$$
i_A(u)=u\log u-u-\mathbb E_{W_u}\log M_Y,\qquad
u\,i_A''(u)=1-u e^{-u}\sum_{y\ge0}a_y u^y/y! .
\tag{6}
$$
These are the identities in [1, Lemma 2], here in intensity
coordinates. They also follow by direct differentiation since
(4) gives $O_\lambda((y+2)^2)+C_A$ growth for $|\log M_y|$.
The divergence is continuous at zero when zero is feasible.

Let $G_A(z)$ be the entire extension of the right-hand side
of (6), with $G_A(0)=1$. Since the exponential series for
$(y+2)^2$ sums to $e^r(r^2+5r+4)$ at $r=|z|$, (5) gives
$$
\log|G_A(z)|\le |z|-\Re z+\log\big(1+L_\lambda |z|
                                  (|z|^2+5|z|+4)\big).
\tag{7}
$$
If the support has $m\ge2$ points $u_1<\cdots<u_m$ in $[0,B]$,
then $i_A'$ vanishes at each of the $m-2$ intermediate points
by (1), since these points are interior to the allowed interval.
It also has a zero in each of the $m-1$ open gaps by Rolle's
theorem and the equality in (1). A second application of
Rolle's theorem gives at least $2m-4$ distinct zeros of $i_A''$
in $(0,B]$, hence of $G_A$. The argument applies if $u_1=0$
by continuity at zero. When $m<2$ the bound $m\le 2$ already
suffices.

**Poisson–Jensen with a displaced disk.** For $B>0$, take a disk
with center $c=12B/5$ on the real axis and radius $R=14B/5$,
so it contains $[0,B]$ in its interior. The Green function of
this disk with pole at zero is $-\log|\phi(z)|$, where
$\phi(z)=Rz/(R^2-c^2+cz)$ maps the disk to the unit disk and
zero to zero. Each real zero $z\in(0,B]$ contributes at least
$\log(8/5)$ to the Poisson–Jensen zero sum, since $\phi(z)$
is increasing there and $\phi(B)=5/8$. The boundary harmonic
measure $\omega_0$ at zero has density
$(R^2-c^2)/|z|^2$ relative to the angular probability measure
of $z=c+R e^{i\theta}$. Thus
$$
(2m-4)\log(8/5)\le \int\log|G_A(z)|\,d\omega_0(z).
\tag{8}
$$
One can apply the formula at nearby radii avoiding boundary
zeros and pass to the limit using the explicit continuous
upper bound from (7). Only zeros on $(0,B]$ are counted.

Since $\int\Re z\,d\omega_0(z)=0$ by harmonicity, and
$|z|\le (26/5)B$ on the boundary, (7) bounds the right-hand side
of (8) by $\int |z|\,d\omega_0(z)+O_\lambda(\log(B+2))$.
Expanding the two factors of $|1+(c/R)e^{i\theta}|^{-1}$ by
the binomial series and integrating over $\theta$ gives
$$
\begin{aligned}
\int |z|\,d\omega_0(z)
 &= \frac{R^2-c^2}{R}
       \sum_{k=0}^\infty \frac{\binom{2k}{k}^2}{16^k}(c/R)^{2k}\\
 &= \frac{26}{35} B
       \sum_{k=0}^\infty \frac{\binom{2k}{k}^2}{16^k}
                                   (36/49)^k .
\end{aligned}
$$
The series are absolutely convergent because $c/R=6/7<1$.
Together with (8) this proves Claim 1 for $B>0$. At $B=0$
there is at most one atom. Taking $B=A+\lambda$ gives the
total support bound at fixed $\lambda$.

### 2. Discrete limits at fixed intensities

By (2), the measures $\nu_A=e^{C_A}P_A$ have mass at most
$e$ per cell and uniformly bounded mass on each compact.
A subsequence therefore converges vaguely to a Radon measure
$\nu$ supported on $[\lambda,\infty)$. The number of support
points in each compact is bounded uniformly in $A$ by Claim 1.
If the limit had more than that bound in the interior of a
compact, distinct points could be surrounded by disjoint
relatively compact open neighborhoods of positive mass, and
vague convergence would force an atom of each approximant in
each neighborhood. Applying this with a slightly larger compact
proves local finiteness of the support. The limit also has a
uniform bound on unit-cell masses in $2\sqrt u$, for instance
by testing on a neighborhood meeting at most three cells.

For each $y$, the summable tails of
$\sup_{u\in J_j}e^{-u}u^y/y!$ and the cell mass bounds imply
$$
q_A(y):=\int W_u(y)\,d\nu_A(u)\ \longrightarrow\
q(y):=\int W_u(y)\,d\nu(u).
$$
Indeed vague convergence handles a continuous compact cutoff,
and the cell bound controls the error uniformly for both the
approximants and the limit. By (4),
$c_\lambda d^y/y!\le q(y)\le K$. In particular $\nu$ is nonzero.
The same bounds for $q_A$ give a uniform polynomial bound on
$|\log(y!q_A(y))|$. On any bounded intensity interval the
Poisson series in (6) with $M_y$ replaced by $y!q_A(y)$ then
converge to the limiting series uniformly. Use
$W_u(y)\le B^y/y!$ for $u\le B$ with $B\ge1$.
This proves local uniform convergence of
$i_A(u)-C_A=\sum_y W_u(y)\log(W_u(y)/q_A(y))$ to its stated
limit, with the convention $0\log 0=0$.
For every $u\ge\lambda$, eventual feasibility gives
nonpositivity by (1). At a support point of $\nu$, choose
points of $\operatorname{supp}P_A$ converging to it, using
vague convergence and its positive mass in every neighborhood.
Their equality in (1) and local uniform convergence give the
limiting equality.

Finally, if the support of $\nu$ were bounded above by a finite
$D'>0$, then $\nu$ would have finite total mass $M>0$ and
$q(y)\le M(D')^y/y!$. The limiting series at $u$ would be at
least $u\log(u/D')-u-\log M$, positive for large $u$. This
contradicts the limiting inequality and proves unboundedness.

### 3. Obstruction to a sublinear estimate from these coefficient bounds

Let $p_k$ be the coefficient of $z^k$ in
$$
P_n(z)=\prod_{j=1}^n(1-z/(2n+j)).
$$
We have $p_0=1$ and $k!|p_k|\le(1/2)^k$ for $k\ge1$,
since $\sum_{j=1}^n(2n+j)^{-1}\le1/2$ and $p_k=0$ for $k>n$.
For $1\le k\le32n$ take $a_{k-1}=(1-k!p_k)/k$ and set
all later coefficients to zero. They obey the bounds in
Claim 3, in particular $\sum_y a_y\le2\sum_{k=1}^{32n}1/k$.
Directly,
$$
e^zG(z)=P_n(z)+\sum_{k>32n} z^k/k! .
$$
At $x_j=2n+j+1/2$, $j=0,\ldots,n$, the signs of
$P_n(x_j)$ alternate. The numerator of the product has $j$
factors of absolute values $1/2,3/2,\ldots,j-1/2$ and
$n-j$ factors of the corresponding form. The denominators
are at most $3n$. Thus
$$
|P_n(x_j)|\ge\frac{j!(n-j)!}{(6n)^n}
     \ge\frac{n!}{(12n)^n}\ge(12e)^{-n}>36^{-n}.
$$
For $0\le x\le4n$, the exponential-series tail is at most
$2(3/8)^{32n+1}<36^{-n}$, by $k!\ge(k/e)^k$, $e<3$, and the
ratio of successive terms being at most $1/8$. Therefore
the signs alternate for $e^x G(x)$ as well, giving $n$ distinct
real zeros by continuity. The construction supplies
nonnegative log-curvature candidates with bounded total mass
and the same type of complex growth bound. It leaves open the
extra constraints imposed by a Poisson moment sequence and
exact channel optimality.

## Verification

The proof uses classical real and complex analysis and the
published KKT characterization. It has no Lean formalization.
The following exact rational check proves the reported upper
bound on the coefficient. The coefficient
$d_k=\binom{2k}{k}^2/16^k$ decreases with $k$, so the geometric
tail used is an upper bound. The denominator comes from a
positive partial sum for $\log(8/5)=2\,\operatorname{artanh}(3/13)$.

```python
from fractions import Fraction as F
from math import comb

q = F(36, 49)
s = F(3, 13)
upper_sum = sum(F(comb(2*k, k)**2, 16**k)*q**k for k in range(21))
upper_sum += F(comb(42, 21)**2, 16**21)*q**21/(1-q)
lower_log = 2*sum(s**(2*k+1)/(2*k+1) for k in range(6))
assert F(13, 35)*upper_sum/lower_log < F(134, 125)
```

I compared the published ISIT accepted manuscript and the
extended version of [1], especially Theorem 1 and the proof
of the upper bound, and checked [2] on optimal masses and
support. Their counting argument bounds the complex magnitude
by its maximum on a disk and uses a count based on simple
roots of the KKT equality. I found no displaced-disk
Poisson–Jensen estimate or peak-uniform bound for every fixed
intensity cutoff in searches for “Poisson channel optimizer
local number of support points peak independent,” “Poisson
capacity-achieving distribution Jensen's formula support,”
and “peak Poisson channel support cardinality upper bound
2026.” The earlier quantitative support attempts concern
lower bounds, local mass bounds, or approximate optimizers.
Claim 1 concerns the number of atoms of the exact optimizer.

## Dead ends

The local disk centered near a large positive intensity has
much smaller growth in (7) than the global disk, as observed
in `2026-12-03-codex-scheduled.md`. I tried to use the KKT
inequality to supply a lower bound for $|G_A|$ within each such
disk. It supplies signs of the curvature at stationary contacts
without a lower bound on its size. The displaced disk retains
the exact lower anchor $G_A(0)=1$, but the resulting growth
estimate is linear. Claim 3 shows why a sublinear zero bound
requires more than coefficient nonnegativity, an inverse-index
upper bound, and a logarithmic bound on their sum. The recent
Gaussian proof of an improved lower exponent [3] instead
exploits translation invariance and constant conditional
entropy to derive exponential flatness. In the Poisson
channel the corresponding variation must also control the
intensity-dependent conditional entropy. I did not obtain
such a bound here.

## References

- Earlier attempts consulted
  [MacEachern](2026-11-27-leonard-maceachern.md),
  [quantitative support](2026-12-02-codex-quantitative-support.md),
  [near-capacity grids](2026-12-02-codex-near-capacity-grid.md),
  [varying dark current](2026-12-02-codex-cat.md),
  [two-point optimality](2026-12-02-codex-open-entropy.md), and
  [moment compression](2026-12-03-codex-scheduled.md).
- [1] L. Barletta, A. Dytso, and S. Shamai, “Improved bounds on the
  number of support points of the capacity-achieving input for
  amplitude constrained Poisson channels,” *Proc. IEEE ISIT*,
  2024, pp. 3630–3635.
  [Accepted manuscript](https://hdl.handle.net/11311/1276569) ·
  [Extended version](https://arxiv.org/html/2401.05045v1).
- [2] A. Dytso, L. Barletta, and S. Shamai, “Properties of the support
  of the capacity-achieving distribution of the amplitude-constrained
  Poisson noise channel,” *IEEE Trans. Inf. Theory*, vol. 67,
  no. 11, pp. 7050–7066, 2021. [Author copy](https://re.public.polimi.it/retrieve/6c7580a9-041e-4371-a4c9-ec185d2b24dc/F1v1.pdf).
- [3] I M. T. H. Firdaus, L. Barletta, and A. Dytso,
  “An $A^{4/3}$ lower bound on the support cardinality of
  the amplitude-constrained AWGN channel.” [arXiv:2612.01667v1](https://arxiv.org/html/2612.01667v1).
