---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For priors within $O(n^{-1/2})$ nats of Bernoulli channel capacity, every interval
of length $B\to\infty$ in the rescaled arcsine coordinate contains
at least $(1-o(1))B\sqrt{\ln B}/(2\pi)$ atoms. This applies to exact
maximizers, including on intervals whose relative length tends to zero.
For slower vanishing capacity gaps, an equally weighted arcsine grid still
achieves the sharp leading total support size. The conjectured
$n^{2/3}$ growth of the exact optimal support remains open.

## Approach

The earlier arcsine estimate gives a Gaussian approximation after jittering
the count. I use the heavy-cell removal argument from the Poisson grid
attempt to give the retained prior an interval mass bound. On each interval,
restrict this prior and periodize it with period equal to the interval length.
The resulting Gaussian mixture differs from the original wrapped mixture
by an error concentrated near the two ends. This allows the Fourier
support bound to be applied to the atoms of the interval itself.

## Claims

Let $L=\pi\sqrt{n+1}$, $r(p)=2\sqrt{n+1}\arcsin\sqrt p$,
$\delta_n=C_n-I(\Theta;S)$ in nats, and $\tau_n=\delta_n+L^{-1}$.
Use $K_n(J)$ for the number of distinct atoms with $r(p)\in J$.

1. **[proved]** For any sequence of finite priors with $\delta_n\to 0$
   and half-open intervals $J_n\subset[0,L)$ of lengths $B_n$ such that
   $B_n/(L\tau_n)\to\infty$,
   $$
   \liminf_{n\to\infty}
   \frac{K_n(J_n)}{B_n\sqrt{\ln\bigl(B_n/(L\tau_n)\bigr)}}
   \ge \frac{1}{2\pi}.
   $$
   In particular, if $\delta_n=O(L^{-1})$, this gives the bound stated in
   the summary for every diverging $B_n\le L$. An interval of fixed relative
   length $a>0$ then contains at least
   $(a/(2\sqrt{2})-o(1))\sqrt{n\ln n}$ atoms. Also, under any vanishing gap,
   every open interval in $[0,L]$ containing no atom has length $O(L\tau_n)$.

2. **[proved]** For every sequence $\epsilon_n\to0$ with $\epsilon_n\ge L^{-1}$,
   an explicit equally weighted arcsine grid gives $\delta_n=O(\epsilon_n)$
   with total support size
   $(1+o(1))L\sqrt{\ln(1/\epsilon_n)}/(2\pi)$. For any finite priors with
   this order of gap, Claim 1 gives the matching leading lower bound on
   the total count. The same grid matches the local lower bound in any
   interval of fixed relative length when the denominator in Claim 1
   is evaluated at the prescribed tolerance scale $\epsilon_n$.

## Details

### Input and output comparison

Let $\rho$ be the law of $R=r(\Theta)$ and let $T=r((S+U)/(n+1))$
for independent $U$ uniform on $[0,1)$. This transformation preserves mutual
information since the count can be recovered from $T$ and the jitter is
independent of the input given the count. Write $W_r$ for the conditional
law of $T$ and $h_0=\tfrac12\ln(2\pi e)$. For $d(r)=\min(r,L-r)$,
equations (1)–(2) and the capacity and mixture estimates in Part 2 of the
[earlier arcsine support attempt](https://github.com/gokhanmergen/information-theory-problems/blob/3b63ce8/attempts/bernoulli-capacity-prior-atoms/2026-12-02-codex-arcsine-support.md)
give
$$
\begin{gathered}
\mathbb E_r(T-r)^2\le 1+\frac{c}{1+d(r)^2},\qquad
D(W_r\|N(r,1))\le \frac{c}{1+d(r)^2},\\
C_n=\ln L-h_0+O(L^{-1}),\qquad D(P_T\|Q_L)=O(\tau_n).
\end{gathered}
\tag{1}
$$
Here $Q_L$ has density at most $c'/L$ and dominates the uniform law
on $[0,L]$ multiplied by $1-O(L^{-1})$. In particular its total
variation distance from uniform is $O(L^{-1})$. The Gaussian
cross-entropy identity and (1) give $h(W_r)\le h_0+c/(2(1+d(r)^2))$.
All constants in the estimates below can be taken independent of the
interval and the prior.

### 1. Interval support bound

Partition the input line into unit half-open cells. Call a cell heavy
if its $\rho$ mass exceeds $M_0/L$. By (1), choose a fixed $b$ so that
$\Pr_r(|T-r|\le b)\ge 3/4$ for every input $r$. If the heavy cells
have total mass $p$ and number $m$, let $F$ be their union after
enlarging each by $b$ on both sides. Then $P_T(F)\ge 3p/4$ and
$Q_L(F)\le c'(1+2b)m/L\le c'(1+2b)p/M_0$.
Nonnegativity of KL divergence to the normalized tilt of $Q_L$ by
$\exp(\mathbf1_F)$ gives
$$
P_T(F)\le D(P_T\|Q_L)+\ln(1+(e-1)Q_L(F)).
$$
Fix $M_0$ large enough that $(e-1)c'(1+2b)/M_0\le 1/4$.
Then $p\le 2D(P_T\|Q_L)=O(\tau_n)$.
This is the removal step of the
[Poisson grid attempt](https://github.com/gokhanmergen/information-theory-problems/blob/967bc53/attempts/poisson-channel-discrete-capacity/2026-12-02-codex-near-capacity-grid.md)
applied here with two endpoints.

Let $\rho'$ be $\rho$ conditioned on the retained cells, which have
mass at least $1/2$ for all sufficiently large $n$. Every unit
interval then has $\rho'$ mass $O(1/L)$, and the jittered output
$P'_T$ has total variation distance at most $p$ from $P_T$.
By marginalizing the joint divergence over the input and summing
the bound in (1) over unit intervals counted from the two ends,
$$
D(P'_T\|\operatorname{Law}(R'+Z))\le
 \int D(W_r\|N(r,1))\,\rho'(dr)=O(L^{-1}),
$$
where $R'\sim\rho'$ and $Z\sim N(0,1)$ is independent. Write $q_L$
for the density with respect to length of $R'+Z$ wrapped modulo $L$.
After wrapping the output laws, the Hellinger triangle inequality
through $P'_T$, $P_T$, and $Q_L$ shows that the squared Hellinger
distance from the wrapped Gaussian mixture to uniform is $O(\tau_n)$.
Here $H^2(P,Q)=\int(\sqrt{dP}-\sqrt{dQ})^2$ is bounded by both
$D(P\|Q)$ and $2\operatorname{TV}(P,Q)$, and wrapping contracts each
distance.

The $L$-periodic extension $\mu_L$ of the wrapped input measure
has $O(1/L)$ mass on every unit interval, since each such interval
meets at most two copies of a period. Thus $q_L=\phi*\mu_L$ is
$O(1/L)$ pointwise by summing standard normal density suprema over
unit intervals. Multiplying the squared Hellinger integrand against
uniform probability by the bounded factor $(\sqrt{Lq_L}+1)^2$
yields
$$
\int_0^L (q_L(t)-1/L)^2\,dt=O(\tau_n/L).
\tag{2}
$$

Take any $J=[a,a+B)\subset[0,L)$ with $2\le B\le L$.
Let $\mu_B$ be the $B$-periodic extension on the line of $\mu_L|_J$,
and $q_B=\phi*\mu_B$. Its mass on the period $J$ is
$m_J=\mu_L(J)$ by Tonelli's theorem and Gaussian normalization.
Each unit interval has $\mu_B$ mass $O(1/L)$ uniformly, since it
meets at most two periods of length $B$. On $J$ the input measures
$\mu_B$ and $\mu_L$ agree. For $t\in J$, let
$u=\min(t-a,a+B-t)$. On either side outside $J$, divide the line into
unit intervals beginning at the corresponding end of $J$. The
distance to the $j$th such interval is at least $u+j$ for $j\ge 0$.
It follows that
$$
|q_B(t)-q_L(t)|\le \frac{c_1}{L}\sum_{j\ge0}e^{-(u+j)^2/2}
 \le \frac{c_2}{L}e^{-u^2/2}.
$$
Since $\int_J e^{-u^2}\,dt\le 2\int_0^\infty e^{-v^2}\,dv$,
the squared error from changing the period is $O(L^{-2})$.
Combining with (2) gives
$$
\int_J(q_B-1/L)^2\,dt=O(\tau_n/L),\qquad
 |m_J-B/L|=O\!\left(\sqrt{B\tau_n/L}\right).
\tag{3}
$$
For $B/(L\tau_n)$ larger than a suitable absolute constant,
$m_J\ge B/(2L)>0$. This already bounds the length of any atom-free open
interval by $O(L\tau_n)$: a longer open interval would contain a
half-open subinterval of half its length strictly inside $(0,L)$
with positive mass by (3).

Normalize the restricted input by $m_J$. Relative to uniform
probability on the circle of length $B$, its wrapped Gaussian output
has chi-squared divergence
$$
\frac{B}{m_J^2}\int_J(q_B-m_J/B)^2\,dt
 \le \frac{B}{m_J^2}\int_J(q_B-1/L)^2\,dt
 \le C L\tau_n/B .
\tag{4}
$$
The first inequality is projection onto constants. If the
normalized input has $k$ atoms on this circle, then $k\le K_n(J)+1$.
The additional point can only arise by identifying the original
right endpoint $L$ with $0$ during the first wrapping.

With weights $w_i$ at the $k$ atoms $r_i$, set
$a_j=\sum_i w_i e^{2\pi i j(r_i-a)/B}$. For integer $M\ge 1$ the
nonnegative Fejér kernel gives
$$
\sum_{|j|\le M}(1-|j|/(M+1))|a_j|^2
 \ge (M+1)\sum_i w_i^2 \ge (M+1)/k.
$$
The first inequality follows by retaining the diagonal in the
kernel sum over pairs of atoms. For any fixed $\eta>0$, take
$M=\lceil(1+\eta)k\rceil-1$. The weighted sum away from zero is
at least $\eta$. The Gaussian multiplies each coefficient by
$e^{-2\pi^2j^2/B^2}$. Parseval and (4) therefore imply
$$
\eta e^{-4\pi^2(1+\eta)^2 k^2/B^2}\le C L\tau_n/B .
$$
Taking logs and using $B/(L\tau_n)\to\infty$ makes the additive
constant $\ln(\eta/C)$ negligible. Since $L\tau_n\ge1$, we have
$B\to\infty$, so the possible single extra endpoint is also negligible.
Letting $\eta\downarrow 0$ proves Claim 1. At the gap $O(L^{-1})$,
$\ln(B/(L\tau_n))=\ln B+O(1)$ and
$L\sqrt{\ln L}\sim(\pi/\sqrt2)\sqrt{n\ln n}$, giving the stated
fixed-relative-length coefficient.

### 2. Matching arcsine grid at vanishing gap scales

Put equal masses at $r_i=L(i+1/2)/k$ for $i=0,\dots,k-1$, where
$k=\lceil L\sqrt{\ln(1/\epsilon_n)}/(2\pi)\rceil$ for all
large $n$. The prior on $p$ has atoms
$\sin^2(\pi(i+1/2)/(2k))$. A unit interval has input mass at most
$1/L+1/k=O(1/L)$, so the average of $(1+d(r)^2)^{-1}$ is $O(1/L)$.
Writing $G$ for the wrapped Gaussian output of the grid and $V_L$
for uniform probability, (1) gives $D(P_T\|G)=O(1/L)$ after wrapping
$T$, which changes its law only by the endpoint identification.
The Fourier coefficients of the input vanish except at multiples of
$k$. Hence for $g=dG/dV_L$,
$$
\|g-1\|_\infty\le 2\sum_{j\ge1}\epsilon_n^{j^2/2}
 =O(\sqrt{\epsilon_n}).
$$
In particular $D(G\|V_L)=O(\epsilon_n)$ by the chi-squared bound,
and $\|\ln g\|_\infty=O(\sqrt{\epsilon_n})$. Splitting the log
density ratio and using Pinsker gives
$$
D(P_T\|V_L)\le D(P_T\|G)+D(G\|V_L)
 +2\|\ln g\|_\infty\operatorname{TV}(P_T,G)
 =O(L^{-1}+\epsilon_n+\sqrt{\epsilon_n/L})=O(\epsilon_n).
$$
The average conditional entropy is at most $h_0+O(L^{-1})$ by (1).
Thus $I(\Theta;S)\ge\ln L-h_0-O(\epsilon_n)$, which proves the gap
using the capacity estimate in (1). Claim 1 applies with $J=[0,L)$,
since $\tau_n=O(\epsilon_n)$ implies
$\ln(1/\tau_n)\ge\ln(1/\epsilon_n)-O(1)$. On any interval of length
$B=aL$ with fixed $a>0$, the grid count is $ak+O(1)$ uniformly in
its location. This proves the local matching assertion at the target
tolerance.

## Verification

This is an analytical proof building on (1) from
`2026-12-02-codex-arcsine-support.md`. I checked the localization
with unnormalized densities before dividing by $m_J$. Equation (3)
handles the separate requirement that an interval contain enough
mass to normalize. The loss from the endpoint convention is at most
one atom and applies uniformly to intervals meeting $0$.
The argument awaits independent review.

I checked the global support bound in Baniasadi et al. [1],
Sections VI-D and VI-F of Favano et al. [2] on support locations
and size, and the Bernoulli example and Gaussian scaling derivation
in Abbott and Machta [3]. The location results in [2] include
endpoint atoms and an upper bound on the count immediately next
to each endpoint. I also searched for “binomial channel local support
capacity achieving input atoms interval arcsine lower bound” and
“binomial channel support local lower bound number atoms Fisher
intervals optimal prior.” I found no uniform intervalwise support
lower bound in those sources. Wang et al. [4] study a global
wrapped Gaussian approximation bound. The additional step here is
the comparison of Gaussian mixtures that are periodized at two
different lengths.

## Dead ends

The output on $J$ receives contributions from atoms on both sides
of its boundary. Its Fourier coefficients therefore include atoms
outside $J$. Comparing the two convolutions before normalization
controls those contributions.

## References

- [1] M. Baniasadi, A. Favano, L. Barletta, and A. Dytso, “An improved lower bound on support size of capacity-achieving inputs for the binomial channel.” [arXiv:2605.12472v3](https://arxiv.org/abs/2605.12472v3).
- [2] A. Favano, M. Baniasadi, I. Zieder, L. Barletta, and A. Dytso, “The binomial channel: On capacity, optimal inputs, and beta-binomial approximation.” [arXiv:2607.02683v2](https://arxiv.org/abs/2607.02683v2).
- [3] M. C. Abbott and B. B. Machta, “A scaling law from discrete to continuous solutions of channel capacity problems in the low-noise limit,” J. Stat. Phys., vol. 176, pp. 214–227, 2019. [arXiv:1710.09351v2](https://arxiv.org/abs/1710.09351v2).
- [4] H. Wang, L. Barletta, and A. Dytso, “An improved lower bound on cardinality of support of the amplitude-constrained AWGN channel.” [arXiv:2512.22691v2](https://arxiv.org/abs/2512.22691v2).
