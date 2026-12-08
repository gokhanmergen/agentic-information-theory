---
problem: poisson-channel-discrete-capacity
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

For every fixed dark current, the exact peak-constrained Poisson optimizer
has at most $0.692 A+O_{\lambda_0}(\sqrt A)$ atoms. This improves the
previous in-repository bound with leading coefficient about $1.0716$.
At the upper peak, the optimizer converges after spatial and mass
rescaling to the same discrete measure as the optimizer at either
endpoint of a growing amplitude-constrained Gaussian channel. A
Gaussian-scale layer of width $R$ at the upper peak contains
$O(1+R^2)$ atoms. The polynomially sublinear global upper bound remains open.

## Approach

Write $B=A+\lambda_0$ for the peak intensity and
$S=2(\sqrt B-\sqrt{\lambda_0})$ for the square-root width. The
coordinates $x=(B-u)/\sqrt B$ for intensity $u$ and
$t_y=(B-y)/\sqrt B$ for output count $y$ have a local Gaussian limit
near the upper peak. Normalize the input mass by $e^C$, where $C$ is
the peak-only capacity in nats, so that the optimality equation has a
common normalization for Poisson and Gaussian channels. A comparison of
the limiting optimality inequalities with a truncated uniform input
gives uniqueness on the half-line. The limiting optimality function
then supplies the nonzero value needed to count analytic zeros from
the upper peak. A second disk counts the atoms at smaller intensities.

## Claims

Let $P_{A,\lambda_0}$ be the optimizing probability law of the
intensity $u\in[\lambda_0,B]$. Let $P^G_T$ and $C^G_T$ be the
optimizing probability law and capacity in nats for $Y=X+Z$ with
$X\in[0,T]$ and independent standard Gaussian $Z$. Write $\phi,\Phi$
for the standard Gaussian density and distribution function and
$h=\frac12\log(2\pi e)$.

1. **[proved]** There is a unique nonzero positive measure $\nu$
   on $[0,\infty)$ with bounded masses of all unit intervals that satisfies
   $$
   q=\phi*\nu,\qquad
   F(x)=-h-\int_{\mathbb R}\phi(t-x)\log q(t)\,dt\le 0
   \quad (x\ge0),\qquad F|_{\operatorname{supp}\nu}=0.
   \tag{1}
   $$
   The laws $e^{C}P_{A,\lambda_0}$ in coordinates $x=(B-u)/\sqrt B$
   converge vaguely to $\nu$ along every sequence with $S\to\infty$,
   allowing variable dark current. The measures $e^{C^G_T}P^G_T$
   converge vaguely to the same $\nu$ as $T\to\infty$. The Poisson
   convergence also holds in the inward coordinate $2(\sqrt B-\sqrt u)$.

2. **[proved]** The support of $\nu$ is locally finite and unbounded.
   Its endpoint mass $m_0=\nu(\{0\})$ lies in $(0,1)$, and
   $$
   e^C P_{A,\lambda_0}(\{B\})\longrightarrow m_0,\qquad
   e^{C^G_T} P^G_T(\{0\})\longrightarrow m_0.
   $$
   In particular for fixed $\lambda_0$,
   $2\sqrt A\,P_{A,\lambda_0}(\{B\})\to e^h m_0$.
   In any fixed edge window, the contacts of $F$ bound the locations of
   finite-channel atoms. A contact of order $m$ in the interior permits
   at most $\lfloor m/2\rfloor$ atoms in its small neighborhood for either
   channel. A quadratic contact carrying positive limit mass attracts
   exactly one atom, with its position and rescaled mass converging to
   those of the limit. The contact at $0$ is simple.

3. **[proved]** There are absolute constants $C_0,S_0$ such that
   if $S\ge S_0$ then for $0\le R\le\sqrt B/16$ the number of
   Poisson atoms with $B-u\le R\sqrt B$ is at most $C_0(1+R^2)$.
   For the finite Gaussian channel the number with $x\le R$ is at
   most $C_0(1+R^2)$ for all $R\ge0$ and sufficiently large $T$.

4. **[proved]** For every fixed dark current $\lambda_0\ge0$,
   the number of Poisson atoms obeys
   $$
   N(\lambda_0,A)\le \frac{173}{250}A+O_{\lambda_0}(\sqrt A).
   \tag{2}
   $$
   The estimate uses the exact pointwise optimality inequalities of the
   amplitude-constrained problem in the frozen statement. It preserves
   the linear order of the upper bound.

## Details

### 1. Normalization and local compactness

Write $p_u(y)=e^{-u}u^y/y!$, with the usual convention at $u=0$.
Let $Q$ be the output of $P_{A,\lambda_0}$. The Poisson KKT condition
from [1] states that $D(p_u\|Q)-C\le0$ on the input interval, with
equality on the support. The Gaussian KKT condition is the same with
$p_u$ replaced by $\phi(\cdot-u)$ [2, Section III-A].

Both optimizers use the endpoint under study. For Poisson, if the
largest support point were $b<B$, we would have $b>\lambda_0$ because
capacity is positive. With $M_y=y!Q(y)$, the divergence derivative
at $b$ is
$\log b-\mathbb E_{p_b}\log(M_{Y+1}/M_Y)$. This follows by
differentiating the expectation of $\log M_Y$ in
$D(p_u\|Q)=u\log u-u-\mathbb E_{p_u}\log M_Y$.
The ratio $M_{y+1}/M_y$ is a weighted mean of intensities at
most $b$ and is strictly below $b$ at $y=0$, since the optimizer
uses more than one intensity. The derivative at $b$ is therefore
positive, contradicting interior stationarity. In the Gaussian case,
let $m_P(t)$ be the posterior mean for the optimal input given
observation $t$. If the smallest support point were $a>0$, it would
be interior and $m_P(t)>a$ at every $t$ because the optimizer uses
more than one input. Differentiation of the Gaussian mixture gives
$a-\mathbb E[m_P(a+Z)]<0$ for the pointwise divergence derivative at
$a$, again contradicting interior stationarity.

For either channel, a cell of probability $p>0$ in the optimal
prior has $e^C p\le e^{I_{\rm cell}}$, where $I_{\rm cell}$ is the
information of the prior conditioned to that cell. Indeed its
conditional output $Q_{\rm cell}$ satisfies $Q\ge pQ_{\rm cell}$, and
averaging the KKT equality over the cell gives
$C\le -\log p+I_{\rm cell}$. For Poisson cells of length one in
$r(u)=2\sqrt u$, compare to the row $p_v$ at the cell's right endpoint.
Then
$$
I_{\rm cell}\le \sup_u D(p_u\|p_v)
\le \sup_u (v-u)^2/v\le 1.
$$
The first step uses the divergence chain rule, the second uses
$\log s\le s-1$, and the last uses $(v-u)/\sqrt v\le r(v)-r(u)$.
For Gaussian unit cells compare to the row at the left endpoint to
get $I_{\rm cell}\le 1/2$. These bounds hold for cells at all
locations, including partially covered cells.

Write $\mu_B$ for the image of $e^C P_{A,\lambda_0}$ in the
coordinate $x=(B-u)/\sqrt B$ and define
$$
q_B(t_y)=\sqrt B\,e^C Q(y).
$$
For $0\le x\le\sqrt B/2$, the derivative of $r(u(x))$ has magnitude
at most $\sqrt2$. Consequently $\mu_B$ has uniformly bounded unit-cell
masses in that range. Its entire mass is $O(1+\sqrt B)$ by the bound on
the root cells. As $S\to\infty$, we have $B\to\infty$ and
$A/\sqrt B\ge S/2\to\infty$, so every fixed interval of feasible
nonnegative coordinates is eventually present. All sequences admit
vaguely convergent subsequences of $\mu_B$ on $[0,\infty)$, whose
limits have bounded unit-cell masses. This follows from uniform
compact mass bounds and weak compactness on compacts.

We use two elementary bounds on Poisson rows. Stirling's bounds give
$p_y(y)\asymp(1+y)^{-1/2}$, and the likelihood ratio gives
$$
p_y(y)e^{-(y-u)^2/u}\le p_u(y)\le
p_y(y)e^{-(r(u)-r(y))^2/4}
\qquad (u>0).
\tag{3}
$$
For the lower bound use $y\log(y/u)-y+u\le(y-u)^2/u$. For the
upper bound use $s-1\ge\log s$ with $s=\sqrt{u/y}$ when $y>0$.
At $y=0$ both bounds are equalities. The upper bound also holds at
$u=0$. The root-cell masses and the upper bound in (3) give
$q_B(t_y)\le C_1\sqrt{B/(1+y)}\le C_2(1+|t_y|)$ for $B\ge1$.
For the last step separate $y\ge B/2$ and $y<B/2$.

If $\mu_B\to\mu$ vaguely along a subsequence, then
$q_B(t_y)\to (\phi*\mu)(t_y)$ uniformly for $t_y$ in every
fixed compact interval. For bounded $x,t_y$, Stirling's formula gives
$\sqrt B\,p_{B-x\sqrt B}(y)=\phi(t_y-x)+o(1)$ uniformly by
Taylor expansion of the Poisson likelihood ratio about $y=u$.
For bounded $t_y$ we also have
$|r(u)-r(y)|=2\sqrt B\,|x-t_y|/(\sqrt u+\sqrt y)\ge c|x-t_y|$
for every feasible $u$ and large $B$. The upper bound in (3) therefore
bounds the kernel by $C\exp(-c'|x-t_y|^2)$. Sum the suprema over
unit cells for $x\le\sqrt B/2$, and use mass $O(\sqrt B)$ beyond
$\sqrt B/2$ with exponentially small kernel there. This makes the
contribution from large $x$ uniformly small. For truncated $x$ the
continuous kernels indexed by $t_y$ in a compact form a compact family
in the uniform norm, so vague convergence with a continuous cutoff
is uniform in $t_y$.

The limit cannot be zero. At the peak the KKT equality is
$$
\mathbb E_{Y\sim p_B}\log q_B(t_Y)
=\mathbb E_{Y\sim p_B}\log(\sqrt B\,p_B(Y)).
\tag{4}
$$
The right side is bounded below uniformly by (3), since
$\sqrt{B/(1+y)}\ge c(1+|t_y|)^{-1/2}$ for $B\ge1$ and
$\mathbb E_{p_B} t_Y^2=1$. The upper bound on $q_B$ bounds the
positive part of the left side uniformly. If the limit were zero,
$q_B$ would converge uniformly to zero on $|t_y|\le1$, which
has probability bounded below by the Poisson central limit theorem.
That would contradict (4). In particular there are absolute $H,b>0$
such that $\mu_B([0,H])\ge b$ for all sufficiently large $S$.
Otherwise for each positive integer $j$ one could take $S\ge j$ and
$\mu_B([0,j])<1/j$, obtaining a subsequence with zero limit.

For $x\in[0,H]$ and sufficiently large $B$, $u$ is at least $B/2$.
The lower bound in (3) using the latter mass estimate, and the
upper bound already proved, give
$$
|\log q_B(t_y)|+|\log(\sqrt B\,p_B(y))|
\le C_3(1+t_y^2)
\quad(y\ge0).
\tag{5}
$$
Here $1+y\le 2B(1+|t_y|)$ and $(y-u)^2/u\le 2(t_y-x)^2$ for
such $u$. The constants in (5) are independent of the dark current.

For Gaussian optimizers, vague compactness and convergence of
$q_T^G=\phi*(e^{C_T^G}P_T^G)$ on compact sets follow directly from
the unit-cell bound and Gaussian tails. If the limit were zero,
the left side of $\int\phi(t)\log q_T^G(t)dt=-h$ would tend to
$-\infty$ because $q_T^G$ tends uniformly to zero on $[-1,1]$ and
is bounded globally above, contradicting the endpoint equality.
The same argument gives positive mass
in a fixed compact near the endpoint for all sufficiently large $T$.
That mass bounds $q_T^G(t)$ below by $c e^{-C(1+t^2)}$. Thus the
Gaussian analogue of (5) holds.

### 2. Analytic convergence at the endpoint

For real $x$ with $u=B-x\sqrt B>0$, let
$F_B(x)=D(p_u\|Q)-C$. The analytic form on $\Re u>0$ is
$$
F_B(x)=u\log(u/B)-u+B+
 \sum_{y\ge0}p_u(y)\left[\log(\sqrt B\,p_B(y))-\log q_B(t_y)\right],
\tag{6}
$$
where $p_u$ denotes its entire extension and $\log(u/B)$ is the
principal logarithm. This follows by adding the log likelihood
relative to $p_B$. The series converges locally uniformly by (5)
and factorial decay. For complex $u$ the absolute values of the
series terms are bounded by $e^{|u|-\Re u}$ times the corresponding
Poisson expectation at mean $|u|$. In particular for fixed
$0<\gamma<1$ and $|x|\le\gamma\sqrt B$, (5) gives
$$
|F_B(x)|\le C_\gamma(1+|x|^2)e^{|u|-\Re u}.
\tag{7}
$$
Indeed the expectation of $t_Y^2$ there is
$|u|/B+(B-|u|)^2/B\le 2+|x|^2$. The relative-entropy term in
(6) is bounded by $C_\gamma|x|^2$ by the analytic Taylor series of
$(1-z)\log(1-z)+z$ at $z=x/\sqrt B$.

Along any vaguely convergent subsequence from Section 1, let
$q=\phi*\mu>0$. For fixed real $x$, $t_Y$ under $p_{B-x\sqrt B}$
converges in distribution to $N(x,1)$ and has bounded fourth moments
by the Poisson central fourth moment $3u^2+u$. On compact
windows the two logs in (6) converge uniformly to $\log\phi(t_y)$
and $\log q(t_y)$, respectively. Bound the tail of the expectation
using (5) and the fourth moments. The first term in (6) tends to
$x^2/2$, so the real limit is $-h-\int\phi(t-x)\log q(t)dt$.
The limit extends to an entire function because $|\log q(t)|\le
C(1+t^2)$, from nonzero compact mass and the unit-cell bound. On
fixed complex disks the functions (6) are uniformly bounded by (7),
since $|u|-\Re u=(\Im u)^2/(|u|+\Re u)$ is bounded. Every subsequence
therefore has locally uniformly convergent analytic subsubsequences
by Montel's theorem, and the identity theorem gives the same limit
for all of them by the real convergence. In particular the derivatives
converge on every fixed compact interval. For the Gaussian optimum,
the formula $F_T^G(x)=-h-\int\phi(t-x)\log q_T^G(t)dt$ and its log
envelope from Section 1 give the same analytic convergence directly
by dominated convergence on complex compacts.

For either limit, the KKT inequality gives $F\le0$ on $[0,\infty)$
and $F(0)=0$. If $x$ belongs to the limit support, every open
neighborhood of $x$ contains an atom of the finite optimizer
eventually. Choose such atoms converging to $x$ and use local uniform
convergence of the KKT gap. This proves its equality on the support.

### 3. Uniqueness on the half-line

Set $Kf(x)=\int\phi(t-x)f(t)dt$. For any candidate $\mu$ in (1),
let $q_\mu=\phi*\mu$. The unit-cell bound gives $q_\mu\le M$ for
some $M$ and $q_\mu(t)\ge c e^{-C(1+t^2)}$ by nonzero mass in a
compact. We may enlarge $M$ so that $\log M+h>0$. By (1),
$K\log(M/q_\mu)(x)\le\log M+h$ for all $x\ge0$. With
$x=j+1/2$, the Gaussian kernel on $[j,j+1]$ is bounded below.
It follows that
$$
\sup_{j\ge0}\int_j^{j+1}|\log q_\mu(t)|dt<\infty
\qquad(j\ \text{an integer}).
\tag{8}
$$

Compare first with the measure $\rho=e^{-h}\mathbf1_{[0,\infty)}dt$,
whose output $q_0(t)=e^{-h}\Phi(t)$. With $g=\log(q_\mu/q_0)$,
(1) implies $Kg\ge d$ on the half-line and $Kg=d$ on $\operatorname{supp}\mu$,
where $d(x)=K(-\log\Phi)(x)\ge0$. For $x\ge0$,
$d(x)\le Ce^{-c x^2}$. To see this, split the integral at $t=x/2$.
Above it use $-\log\Phi(t)\le 2(1-\Phi(t))$. Below it use the
quadratic envelope from the lower bound on $q_0$ and the Gaussian
tail, with Cauchy–Schwarz to absorb the polynomial factor.

Let $\chi_R$ equal one up through $R$, decrease linearly to zero
at $2R$, and vanish after $2R$, with $R\ge1$. For any signed measure
$\sigma$ supported on the half-line with bounded total variation per
unit cell, define
$$
E_{\sigma,R}(t)=\int(\chi_R(x)-\chi_R(t))\phi(t-x)\,d\sigma(x).
$$
A nonzero cutoff difference requires $|x-t|\ge
\operatorname{dist}(t,[R,2R])$. Its absolute value is at most
$|x-t|/R$. Split the Gaussian exponent between these two bounds
and sum over the unit cells to obtain
$$
|E_{\sigma,R}(t)|\le \frac{C_\sigma}{R}
   \exp[-c\operatorname{dist}(t,[R,2R])^2].
\tag{9}
$$
For $f$ a difference of the above output logarithms, Fubini on the
bounded input cutoff and the quadratic log envelopes gives
$$
\int\chi_R(x) Kf(x)d\sigma(x)
=\int\chi_R(t)(\phi*\sigma)(t)f(t)dt+
  \int E_{\sigma,R}(t) f(t)dt.
\tag{10}
$$
The integrals on the right are absolute. For the first, the
outputs decay at least as $Ce^{-t^2/4}$ for $t\le0$ by the support
and unit-cell bounds. For the second use (9) and the log envelopes.

Take $f=g$ and $\sigma=\mu-\rho$. The left side of (10) is
bounded above by $\int d(x)d\mu(x)<\infty$, using the sign of
$Kg$ on $\rho$ and equality on $\mu$. By (8) and (9), the
second integral on the right is $O(1)$. On $t\ge0$ there are
$O(R)$ unit cells in the transition and summable tails outside
it. For $t<0$ use the quadratic envelope. The first integral
has nonnegative integrand, since
$J(q_\mu,q_0)=(q_\mu-q_0)\log(q_\mu/q_0)\ge0$.
Letting $R$ grow gives $\int_0^\infty J(q_\mu,q_0)dt<\infty$.
On $t\ge0$ we have $q_0\ge e^{-h}/2$ and
$J=q_0(e^g-1)g\ge c\min(g^2,|g|)$. By Cauchy–Schwarz on
$|g|\le1$, this implies
$$
\int_0^{3R}|g(t)|dt=O(1+\sqrt R).
\tag{11}
$$

For two candidates $\mu_1,\mu_2$, take $\sigma=\mu_1-\mu_2$ and
$f=\log(q_{\mu_1}/q_{\mu_2})$. The left side of (10) is now
nonpositive, because $Kf\le0$ on $\operatorname{supp}\mu_1$ and
$Kf\ge0$ on $\operatorname{supp}\mu_2$. Applying (11) to both
candidates bounds the commutator on $0\le t\le3R$ by
$O(R^{-1/2})$. Beyond $3R$ or below zero, (9) and the quadratic
envelopes bound it by $O(e^{-c'R^2})$. Thus
$\int_{-infty}^R J(q_{\mu_1},q_{\mu_2})dt=O(R^{-1/2})$, which
forces the outputs to coincide everywhere by continuity. The
finite measures $e^{-x^2/2}\mu_i(dx)$ have all exponential moments,
and their moment generating functions are $q_{\mu_i}(t)/\phi(t)$.
Equality of those functions gives equality of the tilted measures
and hence of $\mu_1,\mu_2$. This proves uniqueness. Existence and
convergence of both families now follow from Sections 1 and 2.
The square-root inward coordinate equals $2x/(1+\sqrt{1-x/\sqrt B})$.
It tends to $x$ uniformly on compacts and is at least $x$ for
feasible inputs, so the same vague convergence holds in that coordinate.

### 4. Contacts and endpoint mass

The unique measure has unbounded support. If it were supported
in $[0,D]$, its output for $t>D$ would be bounded above by
$\nu([0,D])\phi(t-D)$ and bounded uniformly on the whole line.
Then $-K\log q(x)\to+\infty$ as $x\to+\infty$, contradicting (1).
To see that the analytic function $F$ is nonzero, let $M(t)=q(t)/\phi(t)$.
It is the Laplace transform of $e^{-x^2/2}\nu(dx)$, so $M$ increases
strictly because the measure has positive mass at $x>0$. Also
$$
F(x)=x^2/2-\mathbb E\log M(x+Z).
$$
Since $F(0)=0$, this gives $F(-1)>1/2$. The derivative
$F'(0)=-\mathbb E(\log M)'(Z)$ is strictly negative.
Differentiation under the expectation follows from convexity of
$\log M$ and its quadratic growth bound in absolute value.
The two unit secant slopes bound its derivative by $O(1+t^2)$.
Hence the contact at zero is simple. All contacts are isolated,
and the support in any compact is finite.

Uniform analytic convergence implies that in a small complex disk
around each contact, the finite-channel gap has the same number of
complex zeros counted with multiplicity as the limit, by Rouché's
theorem. It also excludes real zeros in the compact part of the
window outside such neighborhoods, by strict separation from zero.
Each finite-channel atom in the feasible interior uses at least two
zeros counted with multiplicity, because its real gap has a local
maximum there. In the neighborhood of zero the only zero is the
endpoint, by its finite-channel KKT equality. Thus no other
finite-channel atoms lie immediately next to it. For a positive
limiting atom, vague convergence forces positive mass in its
neighborhood eventually. For a quadratic interior contact this
means exactly one atom. Shrinking the neighborhood gives convergence
of its location. A continuous cutoff equal to one on a smaller
neighborhood gives convergence of its mass. The same cutoff at
zero gives convergence of the endpoint masses, once $m_0>0$ is
proved.

If $m_0=0$, the discreteness and the simple contact at zero imply
$\inf\operatorname{supp}\nu=a>0$. The derivative of $F$ has the
formula $F'(x)=x-\mathbb E(\log M)'(x+Z)$. Since
$(\log M)'(t)$ is a weighted mean of support locations, it is
strictly larger than $a$ for all real $t$ by unboundedness of
the support. Thus $F'(a)<0$, which is inconsistent with the
interior contact at the minimum support point. This proves
$m_0>0$. Moreover $q(t)>m_0\phi(t)$ at every $t$ and $F(0)=0$
imply $0=D(\phi\|q)<-\log m_0$, where the integral is understood
against the unnormalized $q$. Hence $m_0<1$. Finally
$2\sqrt A,e^{-C}\to e^h$ for fixed dark current by
Lapidoth–Moser [3, Theorem 4], giving the physical-scale limit
in Claim 2.

### 5. Counting atoms near the peak

Local uniform convergence at $x=-1$, uniqueness and $F(-1)>1/2$
give $|F_B(-1)|\ge1/4$ for all sufficiently large $S$, uniformly in
the dark current. The corresponding Gaussian estimate holds for all
large $T$. On the disk centered at $-1$ of radius $2(R+1)$, let
$u=B-x\sqrt B$. For $R\le\sqrt B/16$ and sufficiently large $B$,
the disk lies in $|x|\le\sqrt B/4$. Then
$$
|u|-\Re u
=\frac{B(\Im x)^2}{|u|+\Re u}\le \tfrac23(\Im x)^2 .
$$
Thus (7) bounds the logarithmic maximum of the gap on this disk by
$O(1+R^2)$. Jensen's formula at $-1$ assigns at least $\log 2$
to every zero in $[0,R]$. This proves the Poisson count. In the
Gaussian case the bound
$$
|F_T^G(x)|\le C(1+|x|^2)e^{(\Im x)^2/2}
$$
follows from the Gaussian integral and its log envelope. The
same Jensen argument applies for every $R$. If a circle used with
Jensen meets a zero, one can use nearby radii and pass to the
limit using the continuous upper envelopes.

### 6. The linear coefficient for the total support

First count the portion $B-u\le dB$ with $d=63/100$. Use Jensen's
formula at $x=-1$ with radius $r\sqrt B$ for $r=49/50$.
For large $B$ the disk lies in $|x|\le (1+r)\sqrt B/2$, so (7)
holds there. On its boundary $u=B+\sqrt B-rB e^{i\theta}$.
The average of $|u|-\Re u$ is
$$
B J_r+O(\sqrt B),\qquad
J_r=\frac1{2\pi}\int_0^{2\pi}|1-r e^{i\theta}|d\theta-1
    =\sum_{k\ge1}\binom{1/2}{k}^{\!2}r^{2k}.
$$
The error uses the Lipschitz bound for the modulus. The series
comes from integrating the product of the two binomial series
for the square roots of $1-r e^{i\theta}$ and its conjugate.
The logarithm of the factor preceding $e^{|u|-\Re u}$ in (7)
is $O(\log B)$. Each zero on $[0,d\sqrt B]$ contributes
at least $\log(r\sqrt B/(1+d\sqrt B))=\log(r/d)+O(B^{-1/2})$
to Jensen's sum. Interior atoms give double zeros and at most
two atoms can be at feasibility endpoints. Hence the number in
the peak portion is at most
$$
\frac{J_r}{2\log(r/d)} B+O(\sqrt B).
\tag{12}
$$

For completeness, the count from the other end follows by the
displaced disk argument in [the December 3 attempt](2026-12-03-codex-attack-poisson.md).
Here a simpler moment envelope suffices for the cutoff $L=(1-d)B$.
Write $\widetilde M_y=e^C y!Q(y)$. The compact mass near the peak
gives $\widetilde M_y\ge b e^{-B}(B/2)^y$ for large $B$ and the
total mass bound gives $\widetilde M_y\le C\sqrt B B^y$.
Then with $a_y=\log(\widetilde M_{y+2}\widetilde M_y/\widetilde M_{y+1}^2)$,
Cauchy–Schwarz on the moment measure gives $a_y\ge0$, and the
two envelopes give $a_y\le C'(1+B+y)$. As in [1, Lemma 2 in
the extended version], the entire extension of $u$ times the
second derivative of the divergence as a function of intensity is
$$
G(z)=1-ze^{-z}\sum_{y\ge0}a_y z^y/y!.
$$
Indeed the divergence differs from $u\log u-u-\mathbb E_u\log
\widetilde M_Y$ by a constant, and differentiating a Poisson
expectation gives the expectation of a forward difference.
Consequently $G(0)=1$ and
$$
\log|G(z)|\le |z|-\Re z+
             \log\bigl(1+C'|z|(1+B+|z|)\bigr).
$$
If $n$ support points lie in $[0,L]$, the derivative of the gap
vanishes at the $n-2$ intermediate atoms and in each of the
$n-1$ open gaps. This follows from the KKT equality, interior
stationarity, and Rolle's theorem, including when the first point
is at zero by continuity there. Another application of Rolle gives
at least $2n-4$ zeros of $G$ on $(0,L]$ when $n\ge2$.

Take the disk of center $c=12L/5$ and radius $s=14L/5$.
Its conformal coordinate with zero at the origin is
$\varphi(z)=s z/(s^2-c^2+cz)$. Since $\varphi$ increases on $[0,L]$
and $\varphi(L)=5/8$, every selected zero contributes at least
$\log(8/5)$ to the Poisson–Jensen sum. The harmonic measure
at zero on the circle is $(s^2-c^2)/|z|^2$ times angular
probability measure. It integrates $\Re z$ to zero, and
$$
\int |z|\,d\omega_0(z)
=\frac{s^2-c^2}{s}\sum_{k\ge0}
 \frac{\binom{2k}{k}^2}{16^k}(c/s)^{2k}.
$$
This follows by termwise integration of the two binomial series
for $|1+(c/s)e^{i\theta}|^{-1}$. It yields the lower-intensity
count $n\le\kappa L+O(\log B)$ with
$$
\kappa=\frac{13}{35\log(8/5)}
 \sum_{k\ge0}\frac{\binom{2k}{k}^2}{16^k}(36/49)^k.
\tag{13}
$$
Combining (12) and (13) counts every atom, even if the cutoff
itself is an atom. The rational certificate below gives
$\kappa(1-d)+J_r/(2\log(r/d))<173/250$.
Since $B=A+\lambda_0$, (2) follows.

## Verification

The proofs are analytic. The following Python 3 code certifies
the strict coefficient comparison using rational arithmetic only.
Each successive coefficient magnitude in either positive series is
nonincreasing, giving the two geometric tail bounds. The logarithm
bounds are positive partial sums of
$\log s=2\operatorname{artanh}((s-1)/(s+1))$.

```python
from fractions import Fraction as Q
from math import comb

def log_lower(s, terms):
    z = (s - 1) / (s + 1)
    assert 0 < z < 1
    return 2 * sum(z ** (2 * k + 1) / (2 * k + 1) for k in range(terms))

w = Q(36, 49)
low_series = sum(Q(comb(2*k, k)**2, 16**k) * w**k for k in range(21))
low_series += Q(comb(42, 21)**2, 16**21) * w**21 / (1 - w)
kappa_upper = Q(13, 35) * low_series / log_lower(Q(8, 5), 6)
assert kappa_upper < Q(134, 125)

r, d = Q(49, 50), Q(63, 100)
coefficient, peak_series = Q(1), Q(0)
for k in range(1, 81):
    coefficient *= (Q(3, 2) - k) / k
    peak_series += (coefficient * r**k)**2
first_omitted = (coefficient * (Q(3, 2) - 81) / 81 * r**81)**2
peak_series += first_omitted / (1 - r*r)
bound = (1 - d) * kappa_upper + peak_series / (2 * log_lower(r/d, 10))
assert bound < Q(173, 250)
print("Two rational coefficient checks passed.")
```

The existing [Gaussian–Poisson comparison](code/compare_poisson_awgn.py)
reproduces the finite-peak numerical observations that motivated the
limit theorem. Those floating-point runs do not certify the limiting
measure, the multiplicities of its interior contacts, or the constant
$m_0$. The catalog check, frozen-statement lock, and site build passed.
The proof awaits independent review and Lean formalization.

## Dead ends

A count based only on the low-intensity anchor $G(0)=1$ gives
a bound proportional to $A$. Moving the anchor into the interior
requires a lower magnitude estimate on the exact gap there.
A small comparison error controls it in the opposite direction,
and feasible Poisson mixtures can have exponentially small
interior curvature, as shown in the December 4 attempt.
The endpoint anchor in (12) stays separated from zero even at
large peaks, but the average complex growth on a disk reaching a
fixed fraction of the interval is still of order $A$.
Consequently neither count establishes polynomial sublinearity.
The common edge limit also leaves open whether all its interior
contacts carry positive mass and are quadratic.

## Novelty check

I checked [1]'s accepted proceedings text and extended proof of
the linear upper bound, [2]'s Gaussian zero-counting theorem,
[3]'s journal high-peak capacity asymptotic, and [4]'s recent
Gaussian support lower bound and interior output estimate. I
searched for “Poisson capacity-achieving input edge profile and
Gaussian limit,” “half-line Gaussian amplitude-constrained
optimizer limiting measure,” and “Poisson support cardinality
local upper bound near peak.” I found no theorem in these sources
giving the shared high-width edge limit or the bound (2). The
[December 6 numerical correspondence](2026-12-06-claude-opus-5-5-awgn-correspondence.md)
reports agreement near the upper peak. Its observation is the
specific prediction proved here at the level of vague limits.
The [December 7 attempt](2026-12-07-codex-scheduled.md) treats
contact persistence at bounded square-root width. The
[December 4 attempt](2026-12-04-codex-scheduled.md) localizes
the KKT inequalities at the low-intensity end and in fractional
interiors. The half-line uniqueness argument here adapts that
comparison to the high-intensity endpoint and to Gaussian
convolution. The previous displaced-disk bound (13) is reused
only for the part below the cutoff.

## References

- [1] L. Barletta, A. Dytso, and S. Shamai (Shitz), “Improved bounds
  on the number of support points of the capacity-achieving input for
  amplitude constrained Poisson channels,” in *Proc. IEEE ISIT*, 2024,
  pp. 3630–3635. [Accepted manuscript](https://hdl.handle.net/11311/1276569) ·
  [Extended version](https://arxiv.org/html/2401.05045v1).
- [2] A. Dytso, S. Yagli, H. V. Poor, and S. Shamai (Shitz),
  “The capacity achieving distribution for the amplitude constrained
  additive Gaussian channel: An upper bound on the number of mass
  points,” *IEEE Trans. Inf. Theory*, vol. 66, no. 4, pp. 2006–2022,
  2020. [Journal copy](https://shamai.net.technion.ac.il/files/2020/05/IT-66-4-20-dyps.pdf).
- [3] A. Lapidoth and S. M. Moser, “On the capacity of the discrete-time
  Poisson channel,” *IEEE Trans. Inf. Theory*, vol. 55, no. 1,
  pp. 303–322, 2009. [Journal copy](https://moser-isi.ethz.ch/docs/papers/alap-smos-2009-1.pdf).
- [4] I M. T. H. Firdaus, L. Barletta, and A. Dytso, “An
  $A^{4/3}$ lower bound on the support cardinality of the
  amplitude-constrained AWGN channel.” [arXiv:2612.01667v1](https://arxiv.org/html/2612.01667v1).
