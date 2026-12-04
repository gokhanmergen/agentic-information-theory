---
problem: binary-duplication-channel
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The geometric binary duplication capacity is strongly convex on an interval
straddling the threshold where the normalized Cheraghchi–Ribeiro upper bound
ceases to be exact. This uses a finite-dimensional direction in the space of
input laws and an interval certificate for the curvature of the dual value.
On the right of the threshold, the first negative coefficient in the inverse
of the dual output occurs at a run length of order
$(p-p_*)^{-1}\ln(1/(p-p_*))$. The log of the reciprocal capacity gap has the
same order. The full capacity formula and global convexity remain open.

## Approach

The frozen statement asks for Jensen convexity at all interior parameters.
Optimizing over fixed-prior curves does not directly prove it because those
curves can be nonconvex. I used the previously identified full-support
optimizer at the dual threshold to vary finitely many input masses along with
the channel parameter. The induced output variations are dense among
zero-mass perturbations in the norm that gives the second variation of
relative entropy. This allows the optimized rate to inherit positive
curvature across the threshold even after the support begins to change.
I also compared the two endpoint contributions to the signed inverse of
the dual output to quantify how exactness fails.

## Claims

Use nats per input bit and write $c(p)=(\ln 2)C_{\mathrm{dup}}(p)$.
Let $q=1-p$, let $g_p$ be the log-binomial inverse in the
[dual attainability attempt](2026-12-03-codex-attack-duplication.md), and let
$h(p)=-p\ln p-q\ln q$. Define $\rho=\rho(p)$ by the normalization
$\sum_{s\ge 1}\exp(g_p(s)-h(p)s)\rho^s=1$. The resulting output is
$Q_p^*(s)=\exp(g_p(s)-h(p)s)\rho^s$ and its bound is $U(p)=-\ln\rho/q$.
The threshold $p_*$ is the unique parameter with $\rho(p_*)=2p_*$.
I use the earlier attempt's equality and full-support result at $p_*$.

1. **[proved]** The function $p\mapsto c(p)-p^2/2$ is strictly convex on
   an open interval containing $p_*$. In particular this establishes
   Jensen's inequality locally on both sides, including for chords
   crossing the threshold. The proof uses a rigorous interval certificate
   for $U''(p_*)>1$.
2. **[proved]** For $p>p_*$ sufficiently close to $p_*$, put
   $\delta=\ln[p/(\rho(p)-p)]>0$ and $L=\ln(1/\delta)$. If $r_0$ is the
   first index where the signed inverse of $Q_p^*$ under the run channel
   is negative, then
   $$
   \lim_{p\downarrow p_*}\frac{\delta\, r_0}{L}=\frac12.
   $$
   Here $\delta/(p-p_*)$ tends to a finite positive constant.
3. **[proved]** With $\Delta(p)=U(p)-c(p)$ and $\rho_*=2p_*$,
   $$
   \begin{aligned}
   0<\ln\frac{\sqrt{\rho_*}-p_*}{p_*}
   &\le\liminf_{p\downarrow p_*}\frac{\delta}{L}
             \ln\frac1{\Delta(p)}\\
   &\le\limsup_{p\downarrow p_*}\frac{\delta}{L}
             \ln\frac1{\Delta(p)}
   \le\ln\frac{\sqrt{\rho_*}+p_*}{p_*}.
   \end{aligned}
   $$
   Thus the strictly positive gap on the right is smaller than every
   power of $p-p_*$. These bounds leave its leading logarithmic constant
   undetermined.

## Details

### 1. Strict convexity through the threshold

Write $P_x$ for the unique optimizer at parameter $x$ and
$W_x$ for the run channel. Use the attainment, common exponential
envelope and continuity of the optimizing priors from the
[Gamma-limit](2026-12-02-codex-sync-duplication.md) and
[differentiability](2026-12-02-codex-open-entropy.md) attempts. The prior
$P_{p_*}$ has strictly positive mass at every run length. The exact dual
identity, from the [dual attainability attempt](2026-12-03-codex-attack-duplication.md)
and the row identity of Cheraghchi and Ribeiro [2], is
$$
 F(P,x)=\frac{I_{P,x}(R;S)}{\mu_P}
 =U(x)-\frac{D(PW_x\|Q_x^*)}{\mu_P},\qquad \mu_P=\sum_r rP(r).
 \tag{1}
$$

For the next argument, write $p_0=p_*$, $P_0=P_{p_0}$,
$Q_0=Q_{p_0}^*$, $W=W_{p_0}$, and $\mu_0=\mu_{P_0}$. Use the Hilbert
space of sequences with norm $\|y\|^2=\sum_s y_s^2/Q_0(s)$. Its zero-sum
subspace is closed because $\sum_s Q_0(s)=1$. The output variations
$vW$, where $v$ is supported on finitely many inputs and $\sum_r v_r=0$,
are dense in that subspace. To prove this, a linear functional on the
Hilbert space can be written as $y\mapsto\sum_s f_s y_s$ with
$\sum_s Q_0(s)f_s^2<\infty$. If it annihilates all $vW$, then
$\sum_s W(s\mid r) f_s=a$ is independent of $r$. Every such expectation
exists because $P_0(r)W(s\mid r)\le Q_0(s)$.

The generating function $G(w)=\sum_{s\ge1} f_s w^{s-1}$ is analytic
on $|w|<\sqrt{\rho_*}$ because $Q_0(s)=\Theta(\rho_*^s/\sqrt{s})$
by [2, Lemma 7] and the earlier dual analysis. Since
$p_0<\sqrt{\rho_*}$, for sufficiently small $|z|$ the binomial theorem
and absolute convergence give
$$
 (1-p_0)G(p_0+(1-p_0)z)
 = \sum_{r\ge 1}z^{r-1}\sum_s W(s\mid r)f_s = \frac{a}{1-z}.
$$
The identity theorem gives $G(w)=a/(1-w)$ on the disk. Thus $f_s=a$ at
every $s$, and this annihilates the whole zero-sum subspace. This proves
density.

The derivative difference $d=(Q_x^*)'|_{p_0}-P_0 W_x'|_{p_0}$ lies
in the zero-sum space. For the first term, derivatives of $\ln Q_x^*(s)$
are polynomially bounded in $s$ near $p_0$ by the integral bounds
below and the implicit equation for $\rho$. For the second, Cauchy–Schwarz
gives
$$
 \sum_s \frac{(P_0 W_x'|_{p_0})(s)^2}{Q_0(s)}
 \le \sum_{r,s}P_0(r) W(s\mid r)
 \left(\frac{s-r}{p_0}-\frac r{1-p_0}\right)^2<\infty
$$
by the exponential moment of the output. Both sums of derivatives
vanish by differentiation of normalization.

Since $U''(p_0)>1$ by the certificate below, choose a finite signed
zero-sum vector $v$ with
$\|vW-d\|^2<\mu_0(U''(p_0)-1)$. The path $P_0+tv$ is a probability
law for both signs of sufficiently small $t$. Along this path (1)
gives
$$
 \left.\frac{d^2}{dt^2}F(P_0+tv,p_0+t)\right|_{t=0}
 =U''(p_0)-\frac{\|vW-d\|^2}{\mu_0}>1.
 \tag{2}
$$
Indeed the divergence in (1) and its first derivative vanish at zero.
Its second derivative there is the squared norm of the difference
of the output derivatives, by differentiating the two normalized
laws in $D$.

Here are the summability details for (2) and the curvature transfer.
For $x$ in a small compact neighborhood of $p_0$, all $P_x$ have a
common exponential envelope and all masses in
$\{1\}\cup\operatorname{supp}v$ are bounded below by positive constants
by coordinatewise continuity at $p_0$. The same holds for $P_x+tv$
for sufficiently small $|t|$. The channel gives a uniform positive
exponential moment to the corresponding outputs because
$E[e^{\theta S}\mid R=r]=(q e^\theta/(1-p e^\theta))^r$
tends to one per input letter uniformly in $p$ as $\theta\downarrow0$.
For the row log-likelihood and the output log-likelihood, the
absolute values are bounded by a constant times $1+s$ on the
contributing support. The output lower bound here follows from
the row $r=1$. The first and second derivatives of the row likelihood
are bounded by that likelihood times a fixed polynomial in $s$ by
differentiating the negative binomial formula on the compact
parameter interval. In the output derivative of $Q=(P_x+tv)W_{x+t}$,
the $vW_{x+t}$ term is bounded in absolute value by a constant times
$Q$ since $|v(r)|/(P_x(r)+t v(r))$ is bounded on its finite support.
Consequently the Fisher term $(Q')^2/Q$ is bounded by a polynomial
in $s$ times $Q(s)$. These bounds justify termwise differentiation
of the row and output entropy sums and joint continuity of the
second rate derivative along these paths, by truncation in $s$.
The same estimates apply to the expression for the divergence in
(1) using $\ln Q_x^*(s)$ and its derivatives. The zeroth order term
$|\ln Q_x^*(s)|=O(1+s)$ follows from the uniform moment bounds in
§2 and $\rho$ bounded away from zero.

For each nearby $x$, the function $y\mapsto F(P_x+(y-x)v,y)$ therefore
touches $c(y)$ from below at $x$ and has second derivative greater
than 1 there, by (2) and continuity. If a chord inequality for
$c(y)-y^2/2$ failed to be strict, its difference from the chord would
attain a nonnegative maximum at some interior $x$. The corresponding
smooth lower function minus $y^2/2$ would attain a local maximum
after subtracting the same chord, contrary to its positive second
derivative at $x$. This proves Claim 1.

**Certificate for $U''(p_*)>1$.** Set $z=h-\ln\rho$ so that
$Q_p^*(s)=\exp(g_p(s)-zs)$. Derivatives of $g$ below are in $p$. Implicit
differentiation gives
$$
 z'=\frac{E_{Q_p^*}g_p'(S)}{E_{Q_p^*}S},\qquad
 z''=\frac{E_{Q_p^*}[g_p''(S)+(g_p'(S)-Sz')^2]}{E_{Q_p^*}S}.
$$
From $U=(z-h)/q$,
$$
 U''=\frac{z''-h''}{q}+\frac{2(z'-h')}{q^2}-\frac{2\ln\rho}{q^3}.
 \tag{3}
$$
The integral for $g_p$ in the earlier attempt gives, for $j\ge2$,
$$
 |\partial_p^j g_p(s)|
 \le s(s+1)\cdots(s+j-1)\frac{1+q^{-j-1}}{j-1}.
 \tag{4}
$$
In fact the two differentiated factors are bounded by $1$ and
$q^{-j-1}$ because $(1-t)/(1-pt)\le1$, and
$t^{j-1}/(-\ln(1-t))\le t^{j-2}$. At $p=0$, $g_0'(s)=s\ln s$.
In $0\le p\le 422/1000$, (4) bounds orders two and three by
$7s(s+1)$ and $6s(s+1)(s+2)$, respectively, and it then bounds
$|g_p'(s)|$ by $4s(s+1)$. Together with $Q_p^*(s)\le \rho^s$ from the
moment representation, these bounds justify the differentiated
partition sum. They also give all the tails needed in (3).

The [certificate](code/dup_threshold_curvature.py) bisects the known
threshold bracket 16 times using the monotonicity of
$\sum_s \exp(g_p(s)-h(p)s)(2p)^s$. It evaluates the series for $g_p(s)$
from the earlier certificate and its first two derivatives through
degree 512, at $s\le140$. The coefficient bounds in the earlier
certificate give a majorant with first omitted term
$2\binom{s+k-1}{k}(k)_j p_{\max}^{k-j}$ for derivative order $j$,
where $(k)_j$ is the falling factorial. The ratios of successive
majorant terms decrease and start at
$p_{\max}(s+k)/(k+1-j)$. Evaluations for a parameter interval use
its midpoint with a radius from (4) and the first derivative bound.
At the threshold, use $\rho=2p$ in the output weights of (3).
For $s>140$, bound the absolute tails of the mean and the two
derivative sums by geometric series with weights $s$ and $s(s+1)$.
The remaining square tail is nonnegative and is dropped in the
lower bound for $z''$. The calculation uses 1024-bit Arb balls
and verifies the strict comparison to 1.

### 2. First negative inverse coefficient

From the earlier dual attainability attempt the signed inverse is
$$
 B_r=\frac{Q_p^*(1)}q\, E[X^{r-1}],\qquad X=(\rho T-p)/q,
 \tag{5}
$$
where $T\in[0,1]$ is the product of the points of a Poisson random
measure with intensity $\nu_p(dx)=A_p(x)\,dx/(1-x)$ on $(0,1)$.
Equivalently this is the weak limit of the finite Poisson products
in that attempt. Work on a fixed compact neighborhood of $p_*$
inside $(0,1/2)$. The formula (6) there gives, uniformly,
$A_p(x)=1/2+O(1-x)$ at one and
$A_p(x)\asymp 1/(\ln x)^2$ at zero. For the latter estimate,
on the lower branch $A_p(x)=(v-u)/(uv)$ with $u=-\ln x$,
$v-u=\ln((1-px)/(1-p))$ bounded above and bounded away from zero
for small $x$. At one, the stated estimate follows from the
uniform expansion of $1/(-\ln(1-y))$ under the three substitutions
there. On a compact subinterval of $(0,1)$ the density is bounded
uniformly, since the term at its branch boundary extends by zero.

It follows that $E T^k\asymp k^{-1/2}$, uniformly for $k\ge2$.
Indeed the log of the $k$th moment is
$-\tfrac12\sum_{j=1}^k 1/j+O(1)$, since the integral of
$|A_p(x)-1/2|/(1-x)$ is uniformly bounded. Also
$E T^{-1}\le \exp(\int_0^1 A_p(x)dx/x)$ is uniformly bounded.
For $t\downarrow0$ one has the lower bound
$$
 \Pr(T\le t)\ge 1-\exp(-\nu_p((0,t)))
 \ \gtrsim\ \frac{t}{\ln^2(1/t)}.
 \tag{6}
$$
For finite products, any point in $(0,t)$ forces the product into
$[0,t]$. The inequality passes to the weak limit on this closed
interval. For the last bound, integrate the lower bound on $A_p(x)$
over $[t/2,t]$ and use that $\nu_p((0,t))$ tends to zero uniformly.

Put $a=p/\rho$, $b=p/q$, and $\lambda=(\rho-p)/q$. In the chosen
neighborhood $a$ stays near $1/2$ and $0<b,\lambda<1$.
The positive part of $X$ satisfies
$$
 E[(X_+/\lambda)^k]\asymp k^{-1/2}.
$$
For the upper bound use $(T-a)_+/(1-a)\le T$. For the lower bound
choose a fixed $t_0<1$ with $(1-t_0)/(1-a)\le1/2$ for all the
parameters considered. Then on $T\ge t_0$ the ratio is at least
$T^{2/(1-a)}$ by $\ln(1-u)\ge-2u$ for $u\in[0,1/2]$.
The lower estimate follows by the moment bound at
$\lceil 2k/(1-a)\rceil$, subtracting an exponentially small
contribution from $T<t_0$. For the negative part, the normalized
base is $(1-T/a)_+$. It is at most $e^{-T/a}$, so the bound on
$E T^{-1}$ implies $E[(X_-/b)^k]\lesssim 1/k$.
On $T\le a/(2k)$ the $k$th power is at least $1/2$. Using (6) there
gives
$$
 \frac{c_1}{k(\ln k)^2}\le E[(X_-/b)^k]\le\frac{c_2}{k}
 \qquad (k\ge2)
 \tag{7}
$$
with positive uniform constants.

For odd $k$, the ratio of the magnitude of the negative contribution
to the positive one in (5) is thus between constant multiples of
$e^{\delta k}/(\sqrt{k}(\ln k)^2)$ and $e^{\delta k}/\sqrt{k}$.
For any $0<\epsilon<1/2$, the upper bound is less than one on
$K\le k\le (1/2-\epsilon)L/\delta$ for sufficiently large fixed
$K$ and all sufficiently small $\delta$. This follows by taking
logs, because $\delta k-\tfrac12\ln k$ is convex in $k$ and the
bound holds at both endpoints. The finitely many smaller powers
stay positive by continuity of the finite binomial inverse and
strict positivity at $p_*$. Even powers are positive. At the first
odd integer at or above $(1/2+\epsilon)L/\delta$, the lower ratio
tends to infinity. This proves the limit in Claim 2 and also gives,
at that odd $k$,
$$
 -B_{k+1}\gtrsim \frac{b^k}{k(\ln k)^2}.
 \tag{8}
$$
For transversality, put
$Z(p,\rho)=\sum_s \exp(g_p(s)-h(p)s)\rho^s$ and
$\Psi(p)=Z(p,2p)$. The earlier monotonicity proof gives
$\Psi'(p_*)>0$. Since $Z_\rho>0$, one has
$2-\rho'(p_*)=\Psi'(p_*)/Z_\rho(p_*,2p_*)>0$.
This gives $\delta'(p_*)=(2-\rho'(p_*))/p_*>0$.

### 3. Capacity gap on the side where the dual is unattainable

For the upper bound on $\Delta$, truncate (5) to $1\le r\le M$
where $M=\lfloor(1/2-\epsilon)L/\delta\rfloor$. These masses are
positive by §2. For $p>p_*$, $|B_r|\lesssim b^{r-1}$.
Fix $\eta<\rho_*$ sufficiently close to $\rho_*$ that
$\sqrt\eta>2p_*$, and shrink the parameter neighborhood so that
$\sqrt\eta>2p$ and $\eta<\rho(p)$. There is a uniform
$Q_p^*(s)\gtrsim\eta^s$ by the moment bound at one in §2.
In the norm $\|y\|_p^2=\sum_s y_s^2/Q_p^*(s)$, each row satisfies
$$
 \|W_p(\cdot\mid r)\|_p
 \lesssim \sum_s W_p(s\mid r)\eta^{-s/2}
 =\left(\frac{q}{\sqrt\eta-p}\right)^r.
$$
By the binomial identity at each output coordinate,
$Q_p^*=\sum_r B_r W_p(\cdot\mid r)$, and the contribution of $r>M$
has norm $O(\theta^M)$ with $\theta=p/(\sqrt\eta-p)<1$ by the
preceding bounds. Its mass is at most its norm by Cauchy–Schwarz.
Thus normalizing the truncated input changes the output by
$O(\theta^M)$ in the same norm, including the discarded tail.
Apply $D\le\chi^2$ in (1) and $\mu_P\ge1$ to obtain
$\Delta(p)\lesssim\theta^{2M}$. Taking $\epsilon\downarrow0$ and
$\eta\uparrow\rho_*$ after the limit inferior yields the first
logarithmic bound in Claim 3.

For the other direction, take the odd $k$ used in (8) and $r=k+1$.
In the inverse formula for the $r$th input mass, let the coefficients
of the output law be
$$
 a_s=q^{-r}\binom{k}{s-1}(-p)^{r-s}\quad (1\le s\le r),
 \qquad a_s=0\quad(s>r).
$$
Every attainable $Q$ satisfies $\sum_s a_s Q(s)\ge0$ while
$\sum_s a_s Q_p^*(s)=B_r<0$. Set $D=D(Q\|Q_p^*)$ and
$A=\sum_s a_s^2 Q_p^*(s)$. The squared Hellinger distance
$\sum_s(\sqrt{Q(s)}-\sqrt{Q_p^*(s)})^2$ is at most $D$.
Expanding $Q-Q_p^*$ in that square-root difference and applying
Cauchy–Schwarz therefore gives
$$
 -B_r\le 2\sqrt{DA}+D\max_s|a_s|.
$$
By $Q_p^*(s)\le\rho^s$ and the binomial theorem,
$A^{1/2}\le q^{-r}\sqrt\rho\,(p+\sqrt\rho)^k$ and
$\max_s|a_s|\le q^{-r}(1+p)^k$. At least one of the two terms
in the Hellinger bound must be at least $-B_r/2$.
It follows from (8) that, with constants uniform near $p_*$,
$$
 D\gtrsim \min\left\{
 \frac{[p/(p+\sqrt\rho)]^{2k}}{k^2(\ln k)^4},
 \frac{[p/(1+p)]^k}{k(\ln k)^2}
 \right\}.
$$
The first term is smaller for all sufficiently large $k$, uniformly
near the threshold since $(p+\sqrt\rho)^2>p(1+p)$ there.
Use $Q=P_pW_p$ for the optimizing law. Its mean is bounded uniformly
by the earlier exponential envelope. Equation (1) now gives the
same lower bound for $\Delta$ up to a positive constant factor.
Taking the limit superior and then $\epsilon\downarrow0$ proves
the last bound in Claim 3.

## Verification

The arguments apply to the run kernel and mean cost in
$\,\mathrm{InfoTheory.Problems.BinaryDuplicationChannel.Statement}\,$.
The convexity interval is a proper part of the domain of that
statement. Claims 2 and 3 follow analytically from the earlier
threshold and moment results. Claim 1 uses the following
finite interval computation, with infinite tails bounded as in
§1. It encloses the threshold between $27598631/65536000$ and
$3449829/8192000$ and certifies the lower bound $U''(p_*)>1$.
Run both the prior threshold certificate and this calculation with
Python and python-flint 0.9.0.

~~~sh
python3 attempts/binary-duplication-channel/code/dup_dual_exactness.py
python3 attempts/binary-duplication-channel/code/dup_threshold_curvature.py
~~~

The proofs await independent review and Lean formalization.

## Dead ends

The initial route toward global convexity used fixed-prior lower
curvature, which can fail even near zero by the earlier
[fixed-prior counterexample](2026-12-02-codex-open-entropy.md). Varying
input masses repairs the argument at a full-support point with
positive dual curvature. At a general parameter above $p_*$, the
optimizer omits infinitely many inputs and two-sided paths cannot
use those coordinates. The density argument does not apply there.
A negligible capacity gap alone also gives no lower bound on the
curvature on arbitrarily short subintervals to the right of $p_*$.
Finally the upper and lower gap proofs use different norms of the
run channel and its inverse. They give the same logarithmic scale
with different constants.

## References

- [1] M. Mitzenmacher, “Capacity bounds for sticky channels,”
  IEEE Trans. Inf. Theory, vol. 54, no. 1, pp. 72–77, 2008.
  [Published author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf).
- [2] M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper
  bounds for sticky and related channels,” IEEE Trans. Inf. Theory,
  vol. 65, no. 11, pp. 6950–6974, 2019.
  [Published author-posted text](https://www.researchgate.net/publication/333584634_Sharp_Analytical_Capacity_Upper_Bounds_for_Sticky_and_Related_Channels)
  and [author preprint](https://arxiv.org/abs/1806.06218v2).
- [3] C. Bouette, S. Pearson, R. Con, and J. Ribeiro,
  “Capacity of additive-noise sticky channels,” 2026.
  [Extended ITW version](https://arxiv.org/abs/2608.01433).
- [4] M. Kovačević, “The capacity of a family of sticky channels,”
  2026. [Preprint](https://arxiv.org/abs/2607.28281).
- Prior attempts read include the
  [grid numerics](2026-11-28-claude-opus-5-5-convexity-numerics.md),
  [certified grid bounds](2026-11-30-claude-opus-5-5-certified-bounds.md),
  [optimizer and Gamma limit](2026-12-02-codex-sync-duplication.md),
  [capacity differentiability](2026-12-02-codex-open-entropy.md),
  [convexity near zero](2026-12-02-codex-scheduled.md), and
  [exact dual threshold](2026-12-03-codex-attack-duplication.md).

I checked [1, §§II, IV–VI], [2, §III and the conclusion] and the
corresponding equations in its author preprint, as well as the models
and main results in [3, 4]. Searches for “geometric sticky channel
capacity threshold convexity,” “geometric sticky capacity dual gap
binomial inverse,” and “geometric sticky channel exact capacity support
phase transition” found the dual attainability criterion and the
related exact families above. The published bounds in [1, 2] leave
the geometric channel's capacity curve open. I found no local
convexity proof at the threshold or bounds on the onset scale in
those sources. The previous grid certificates only bound the curve
at discrete parameters, and the earlier analytical convexity result
covers a right neighborhood of zero.
