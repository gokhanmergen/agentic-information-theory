---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The endpoint-scaled capacity-achieving Bernoulli priors converge to a unique
measure on the Poisson intensity scale. A variational problem for this measure
determines the coefficient of $n^{-1/2}$ in the binomial channel capacity.
It also accounts for the entire limiting relative-entropy cost against the
harmonic reference output. The $n^{2/3}$ support-size question remains open.

## Approach

The harmonic reference has exponentially small divergence defect on fixed
interior intervals. Exponential closeness of the optimal output to this
reference would give a stronger support bound. I instead obtained an exact
variational identity for the difference between their unnormalized masses.
At the endpoint scale the identity has a Poisson limit. A cutoff in
square-root intensity lets the two endpoints be treated independently, with
quantitative control of the error from moving it through the observation kernel.

## Claims

Use nats. Write $W_{n,p}(s)=\binom ns p^s(1-p)^{n-s}$, and let $\pi_n^*$
and $C_n$ be the optimizing prior and capacity. Set $h_0=0$,
$h_j=j\sum_{i=1}^{j-1}1/i$ for $j\ge1$, and
$$
 v_{n,s}=\binom ns\exp(h_s+h_{n-s}-h_n),\qquad
 Z_n=\sum_{s=0}^n v_{n,s},\qquad
 d_s=\frac{\exp(h_s-(1+\gamma)s)}{s!},
$$
where $\gamma$ is Euler's constant. Let
$$
 k_s(x)=e^{-x}x^s/s!,\qquad r(x)=x\int_x^\infty e^{-t}\frac{dt}{t}
 \quad(x>0),\qquad r(0)=0.
$$
For $a\ge0,b>0$ let $H(a,b)=a\ln(a/b)-a+b$ with $H(0,b)=b$.
Let $\mathcal M$ be the nonnegative locally finite Borel measures $\sigma$
on $[0,\infty)$ with $\sup_{j\ge0}\sigma(\{x:j\le\sqrt x<j+1\})<\infty$
for integer $j$. Write $K\sigma(s)=\int k_s\,d\sigma$ and define
$$
 F(\sigma)=\sum_{s\ge0} H(K\sigma(s),d_s)+\int r\,d\sigma,
 \qquad B=\inf_{\sigma\in\mathcal M}F(\sigma).
$$

1. **[proved]** The infimum $B$ is attained by a unique $\sigma_*$, with
   $0<B<1$. The images of $e^{C_n}\pi_n^*$ under $p\mapsto np$ and
   $p\mapsto n(1-p)$ both converge vaguely to $\sigma_*$. In particular
   each fixed scaled output mass $e^{C_n}\int W_{n,p}(s)\,\pi_n^*(dp)$
   converges to $K\sigma_*(s)$.
2. **[proved]** $Z_n-e^{C_n}\to2B$. For $u_s=4^{-s}\binom{2s}{s}$ and
   $\beta=(2e)^{-1/2}$,
   $$
   C_n=\frac12\ln\frac{n\pi}{2e}
   +\frac{2}{\sqrt{n\pi/(2e)}}
      \left(\sum_{s\ge0}(d_s-\beta u_s)-B\right)
   +o(n^{-1/2}).
   $$
3. **[proved]** Let $a_{n,s}=e^{C_n}\int W_{n,p}(s)\,\pi_n^*(dp)$. Then
   $$
   \lim_{M\to\infty}\limsup_{n\to\infty}
      \sum_{M\le s\le n-M}\frac{(a_{n,s}-v_{n,s})^2}{v_{n,s}}=0.
   $$
   In particular, for each compact interval $J\subset(0,1)$,
   $\sum_{s/n\in J}|\int W_{n,p}(s)\,\pi_n^*(dp)-e^{-C_n}v_{n,s}|
     =o(n^{-1/4})$.

## Details

### 1. Finite variational identity and compactness

Use the positive prior representation and divergence identity from
[the December 3 harmonic-reference attempt](2026-12-03-codex-attack-bernoulli-prior.md),
Claim 1. A finite nonnegative measure $\nu_n$ on $[0,1]$ induces unnormalized
output $v_{n,s}$ and has total mass $Z_n$. Also
$$
 D(W_{n,p}\|v_n/Z_n)=\ln Z_n-R_n(p),\qquad
 R_n(p)=R_n^L(p)+R_n^L(1-p),\qquad
 R_n^L(p)=np\int_p^1(1-u)^{n-1}\frac{du}{u}.
$$
The endpoint values use continuous extension. In particular
$0\le R_n^L(p)\le(1-p)^n$.

For a finite nonnegative measure $\nu$ on $[0,1]$, write
$W_n\nu(s)=\int W_{n,p}(s)\,\nu(dp)$ and set
$$
 F_n(\nu)=\sum_{s=0}^n H(W_n\nu(s),v_{n,s})+\int R_n\,d\nu.
$$
If $\nu=t\pi$ for a probability prior $\pi$ and $t>0$, the
mutual-information divergence identity gives
$$
 \sum_s W_n\pi(s)\ln\frac{W_n\pi(s)}{v_{n,s}}+\int R_n\,d\pi=-I_n(\pi),
 \qquad
 F_n(t\pi)=Z_n+t(\ln t-1-I_n(\pi)).
$$
The minimum over $t$ is at $t=e^{I_n(\pi)}$. The zero measure costs $Z_n$.
It follows that $\nu_n^*=e^{C_n}\pi_n^*$ minimizes $F_n$, with value
$Z_n-e^{C_n}$. At the reference, $F_n(\nu_n)=\int R_n\,d\nu_n
\le v_{n,0}+v_{n,n}=2$.

Stirling's formula and the harmonic number expansion give
$d_s\asymp(s+1)^{-1/2}$ and
$$
 v_{n,s}=A_n d_s d_{n-s},\qquad
 A_n=n!\exp((1+\gamma)n-h_n)=\sqrt{2\pi e n}(1+O(n^{-1})).
$$
In particular $v_{n,s}\asymp(s+1)^{-1/2}$ uniformly for $s\le 7n/8$,
$v_{n,s}\to d_s$ for fixed $s$, and $Z_n=O(\sqrt n)$ by summing over the
two halves of the count range. Both $\nu_n$ and $\nu_n^*$ have mass at
most $Z_n$.

We need a local mass bound for both measures. Under $W_{n,p}$, for $x=np$,
$\mathbb E(\sqrt S-\sqrt x)^2\le1$. For $x>0$ this follows by bounding
the square by $(S-x)^2/x$ and using $\operatorname{Var}(S)\le x$.
For $x=0$ the count is zero. An interval $[j,j+1)$ in $\sqrt x$
therefore contributes at least $3/4$ of its input mass to the counts
with $\sqrt s\in[j-2,j+3]$. If $a=W_n\nu$ for either measure, then for
any set $U$ of counts,
$$
 \sum_{s\in U}a_s\le 2+(e-1)\sum_{s\in U}v_{n,s}.
$$
This follows by summing $a_s z\le H(a_s,v_{n,s})+v_{n,s}(e^z-1)$ at
$z=\mathbf1_U(s)$, because $F_n(\nu)\le2$. For the input interval
restricted to $x\le 3n/4$, the enlarged count set is below $7n/8$ for
all sufficiently large $n$. The sum of $(s+1)^{-1/2}$ over any
fixed-length interval in $\sqrt s$ is uniformly bounded by integral
comparison. Thus these input intervals have mass bounded uniformly
in $n,j$. In particular $\nu\{np\le x\}\le C(1+\sqrt x)$ for every $x$.
For $x>3n/4$ this follows from the $O(\sqrt n)$ total mass. The
same bounds hold at the other endpoint by reflection of the kernel
and reference. Finitely many small $n$ can be absorbed in the constants.

The cumulative bounds give vague relative compactness of the endpoint
images. Their limits satisfy the unit-interval bound in $\mathcal M$,
by testing against continuous enlargements of those intervals in
$\sqrt x$. For each fixed $s$, $W_{n,x/n}(s)\to k_s(x)$ uniformly on
compact $x$-sets. Both kernels are bounded above by $e^{-x/8}$ for
$x\ge2(s+1)$ by the multiplicative Chernoff lower-tail bound. With
the cumulative bound this is an integrable uniform tail, as seen by
summing over integer intervals in $x$. Thus vague convergence of
the scaled measures implies convergence of each fixed scaled output
coordinate to its $K$-transform.

The transform $K$ is injective on $\mathcal M$. If two measures have
identical outputs, their difference $\eta$ integrates $x^s e^{-x}$
to zero for every $s$. Its Laplace transform is analytic on $\Re z>0$
by the cumulative mass bound, and all derivatives vanish at $z=1$.
Thus $\int e^{-zx}\,d\eta(x)=0$ for every real $z>0$. Push the finite
signed measure $e^{-x}\eta(dx)$ forward under $x\mapsto e^{-x}$ to
$[0,1]$. The resulting measure has all moments zero, including the
zeroth. Density of polynomials in $C([0,1])$ gives $\eta=0$.
The reference sequence therefore has a unique endpoint limit
$\rho\in\mathcal M$, at both ends, with $K\rho(s)=d_s$. Every vague
subsequential limit has these coordinates by $v_{n,s}\to d_s$.

For the penalty,
$$
 R_n^L(x/n)=x\int_x^n(1-t/n)^{n-1}\frac{dt}{t}\longrightarrow r(x)
$$
uniformly on compact subsets of $[0,\infty)$. Away from zero use
dominated convergence with $(1-t/n)^{n-1}\mathbf1_{t\le n}\le e^{-t/2}$
for $n\ge2$. For $0<x\le1$ split the integral at 1 to bound the
expression by $x\ln(1/x)+O(x)$. Finally $R_n^L(x/n)\le e^{-x}$, so
the same tail argument as for the output kernels proves convergence
of the total penalty at each end whenever the scaled measures converge
vaguely with the stated cumulative bound.

### 2. Cutoff approximation for the Poisson functional

For $R\ge1$, let $\chi_R(x)=1$ for $\sqrt x\le R$, with linear decrease
in $\sqrt x$ to zero at $2R$, and zero beyond $2R$. For any
$\sigma\in\mathcal M$ of finite cost, set
$\sigma_R=\rho+\chi_R(\sigma-\rho)$. We show $F(\sigma_R)\to F(\sigma)$.

Comparison to the likelihood at $x=s$, with Stirling's bound for
that modal value, gives
$$
 k_s(x)\le \frac{C}{\sqrt{s+1}}\exp[-(\sqrt x-\sqrt s)^2].
$$
For $s,x>0$ use $x-s+s\ln(s/x)\ge(\sqrt x-\sqrt s)^2$, a consequence
of $\ln u\le u-1$ at $u=\sqrt{x/s}$. For $s=0$ or $x=0$ the kernel
bound holds directly. Summing the Gaussian over unit intervals in
$\sqrt x$ yields $K\sigma(s)\le C_\sigma/\sqrt{s+1}$. The sum with
the additional factor $|\sqrt x-\sqrt s|$ remains bounded after
multiplication by $\sqrt{s+1}$, since the Gaussian tail dominates
this factor.

For bounded ratios $a/b$, $H(a,b)\ge c(a-b)^2/b$ with a constant
depending only on the ratio bound, by continuity of the quotient at
$a/b=0,1$ and strict convexity. For all $a\ge0$,
$H(a,b)\le(a-b)^2/b$ by $\ln u\le u-1$. Thus $K\sigma-d$ has finite
norm $\|z\|_d=(\sum_s z_s^2/d_s)^{1/2}$. Now
$$
 K\sigma_R(s)-d_s=\chi_R(s)(K\sigma(s)-d_s)+\varepsilon_R(s),\qquad
 \varepsilon_R(s)=\int(\chi_R(x)-\chi_R(s))k_s(x)\,(\sigma-\rho)(dx).
$$
For $s\le9R^2$, the Lipschitz bound in $\sqrt x$ gives
$|\varepsilon_R(s)|\le C_\sigma/(R\sqrt{s+1})$ by the preceding Gaussian
sum with its additional factor. For $s>9R^2$, only $x\le4R^2$ contributes,
so $|\sqrt x-\sqrt s|\ge\sqrt s/3$. Retain half the Gaussian exponent
for summation over unit intervals and use the other half to give
$|\varepsilon_R(s)|\le C_\sigma e^{-s/18}/\sqrt{s+1}$.
Hence $\|\varepsilon_R\|_d^2=O_\sigma(R^{-1})$. The first term in the
display tends to $K\sigma-d$ in norm by dominated convergence.
Norm convergence gives uniform smallness of the squared tails along
$R\to\infty$. The upper bound for $H$ and continuity of each coordinate
now give convergence of the entropy sum. Since $0\le r(x)\le e^{-x}$
and the measures have the unit-interval mass bound, dominated
convergence also gives convergence of the penalty.

### 3. Limiting minima, uniqueness, and the capacity coefficient

Fix $\sigma\in\mathcal M$ of finite cost and $R\ge1$. For $n>8R^2$,
use the finite reference with the two endpoint pieces removed,
$(1-\chi_R(np)-\chi_R(n(1-p)))\nu_n$. Add to it the images of
$\chi_R(x)\sigma(dx)$ under $p=x/n$ and $p=1-x/n$. Denote the resulting
nonnegative measure by $\nu_{n,R}$. The modification has uniformly
bounded total variation for fixed $R,\sigma$, and its endpoint images
converge vaguely to $\sigma_R$. Their cumulative bounds persist with
a constant depending on $R,\sigma$. The two penalty integrals therefore
converge to $2\int r\,d\sigma_R$ when added.

The output correction from the left endpoint has absolute value at most
$C_{R,\sigma}g_R(s)$, with $g_R(s)=(4R^2)^s/s!$. Here the modifying
signed measure has bounded mass in $x\le4R^2$, and
$\binom ns\le n^s/s!$. The right correction has the bound with $s$
replaced by $n-s$. Since
$v_{n,s}^{-1}\le C\sqrt{\min(s,n-s)+1}$ from the factorization,
the upper bound for $H$ gives
$$
 H(W_n\nu_{n,R}(s),v_{n,s})
 \le C_{R,\sigma}\bigl(\sqrt{s+1}\,g_R(s)^2+
                       \sqrt{n-s+1}\,g_R(n-s)^2\bigr).
$$
The factorial tails are summable. Convergence on finitely many counts
at each end, followed by the uniform tail estimate, gives
$F_n(\nu_{n,R})\to2F(\sigma_R)$. By minimality, followed by $R\to\infty$
and the infimum over $\sigma$, $\limsup_n(Z_n-e^{C_n})\le2B$.

For the lower limit, take a subsequence of optimizing measures with
convergent left and right endpoint images, denoted
$\sigma_L,\sigma_R^*\in\mathcal M$. For each fixed number of output
coordinates at each end the entropy sum converges there, and all
omitted terms are nonnegative. Both penalty integrals converge.
Thus the lower limit along this subsequence is at least
$F(\sigma_L)+F(\sigma_R^*)\ge2B$. Relative compactness yields the same
lower bound on the full sequence. Every subsequential pair of endpoint
limits must therefore attain $B$ at both ends.

The class $\mathcal M$ is convex and $H(a,d_s)$ strictly convex for
$a\ge0$. Distinct minimizers would have different output in some
coordinate by injectivity, so their mean would have strictly smaller
cost. This proves uniqueness and full vague convergence. The reference
gives $B\le F(\rho)=\int r\,d\rho<1$, as $r(x)<e^{-x}$ for all
$x\ge0$ and $\int e^{-x}\,d\rho=d_0=1$. If $B=0$, its minimizer would
induce $d$ and equal $\rho$. Its penalty is strictly positive since
$d_1>0$ forces positive mass on $x>0$, where $r(x)>0$.

For the coefficient, put $e_s=d_s-\beta u_s$, which is
$O((s+1)^{-3/2})$ by Stirling's formula and the harmonic expansion.
The generating function $(1-z)^{-1/2}$ for $u_s$ gives
$\sum_{s=0}^n u_s u_{n-s}=1$. Also
$$
 \sum_{s=0}^n e_s u_{n-s}
   =(\pi n)^{-1/2}\sum_{s\ge0}e_s+O(n^{-1}),\qquad
 \sum_{s=0}^n e_s e_{n-s}=O(n^{-3/2}).
$$
In the first estimate, for $s\le n/2$ the replacement of $u_{n-s}$
by $(\pi n)^{-1/2}$ costs $O((s+1)n^{-3/2})$ per unit $|e_s|$.
For the other half use $|e_s|=O(n^{-3/2})$ and
$\sum_{j\le n}u_j=O(\sqrt n)$. Extending the sum of $e_s$ to infinity
costs $O(n^{-1})$ after the factor $(\pi n)^{-1/2}$. For the second
estimate, split at $n/2$ and sum the smaller-index factor.
The factorization of $v_n$ now gives
$Z_n=\sqrt{n\pi/(2e)}+2\sum_{s\ge0}e_s+O(n^{-1/2})$.
Taking the logarithm of $e^{C_n}=Z_n-2B+o(1)$ proves Claim 2.

### 4. Relative-entropy cost away from the endpoints

Convergence of the two penalties and the finite variational minima gives
$$
 \sum_{s=0}^n H(a_{n,s},v_{n,s})
   \longrightarrow 2\sum_{s\ge0} H(K\sigma_*(s),d_s).
$$
Subtract the limits of the first and last $M$ terms, then let $M$
grow to obtain the vanishing entropy cost between the two ends.

The optimal ratios $a_{n,s}/v_{n,s}$ are uniformly bounded.
For $q=s/n$,
$$
 W_{n,p}(s)
 = W_{n,q}(s)e^{-nD(\operatorname{Ber}(q)\|\operatorname{Ber}(p))}
 \le W_{n,q}(s)e^{-(\sqrt{np}-\sqrt{s})^2}.
$$
The divergence bound follows from Jensen's inequality applied to
the square root of the likelihood ratio and $-2\ln u\ge2(1-u)$
for the Bhattacharyya coefficient $u$. These inequalities include
endpoints by limits or direct evaluation. For $s\le n/2$,
$W_{n,q}(s)\le C/\sqrt{s+1}$ by Stirling or directly for $s=0$.
Integrate the Gaussian over $np\le3n/4$ using the local mass bound.
Over $np>3n/4$ use the total mass $O(\sqrt n)$ and uniform decay
$e^{-cn}$ there for $s\le n/2$. Reflection treats the other half.
This proves the uniform ratio bound using the lower bound on $v_{n,s}$.
The quadratic lower bound for $H$ with bounded ratios then proves
the first part of Claim 3. For the second part, Cauchy–Schwarz bounds
the error by $e^{-C_n}(\sum_{s/n\in J}v_{n,s})^{1/2}$ times the square
root of the corresponding quadratic cost. Those factors are
$O(n^{-1/4})$ and $o(1)$ respectively.

## Verification

The proof treats the exact binomial experiment and finite-sample optimum
in the frozen Lean problem, with nats in place of bits. The limiting
identities and uniqueness follow from the analytic proof. The result
is unrefereed and has no Lean formalization.

The following standard-library check cancels the common logarithmic
terms and compares the remaining rational coefficients in the harmonic
divergence identity. It also checks the reference convolution used for the
capacity coefficient. The check covers finite identities.

~~~python
from fractions import Fraction as Q
from math import comb


def polynomial_remainder(n, p):
    # R_n^L(p) after dropping the common term -n*p*log(p).
    return n * p * sum(
        Q((-1) ** j * comb(n - 1, j), j) * (1 - p**j)
        for j in range(1, n)
    )


harmonic = [Q(0)]
for s in range(1, 33):
    harmonic.append(harmonic[-1] + Q(1, s))
h = [Q(0)] + [s * harmonic[s - 1] for s in range(1, 33)]
u = [Q(comb(2 * s, s), 4**s) for s in range(33)]

checks = 0
for n in range(1, 33):
    assert sum(u[s] * u[n - s] for s in range(n + 1)) == 1
    checks += 1
    for numerator in range(17):
        p = Q(numerator, 16)
        risk_constant = sum(
            comb(n, s) * p**s * (1 - p)**(n - s)
            * (h[s] + h[n - s] - h[n])
            for s in range(n + 1)
        )
        assert risk_constant == (
            polynomial_remainder(n, p) + polynomial_remainder(n, 1 - p)
        )
        checks += 1
assert checks == 576
print(f"{checks} exact rational checks passed")
~~~

## Dead ends

The support-size route in the December 3 attempt needs exponential interior
closeness of the optimizing output. Its harmonic residual bounds the
divergence of the reference but gives no such rate for the difference from
the optimum. Moving the cutoff through the Poisson kernel yields an
$O(R^{-1/2})$ absolute error in the weighted norm of Section 2. To carry
over the Gaussian flatness proof would require a relative bound for
such an error under exponentially growing weights. Claim 3 gives a
qualitative decay after discarding the endpoint layers, leaving that
rate and the conjectured support growth open.

## References

- [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) established a
  subsequential Poisson contact condition without uniqueness.
  [2026-12-03-codex-attack-bernoulli-prior.md](2026-12-03-codex-attack-bernoulli-prior.md)
  supplied the positive harmonic reference and an order-$n^{-1/2}$ bound
  for the gap between its logged normalization and capacity.
- Other prior attempts consulted:
  [KKT continuation](2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md),
  [arcsine support](2026-12-02-codex-arcsine-support.md),
  [interval support](2026-12-02-codex-scheduled.md), and
  [exact Jeffreys-output approximation](2026-12-03-codex-wave-bernoulli.md).
- Xie and Barron, “Minimax redundancy for the class of memoryless
  sources,” IEEE Trans. Inf. Theory, 1997. [Published full text on Barron's site](https://www.stat.yale.edu/~arb4/publications_files/MinimaxRedundancyForTheClassOfMemorylessSources.pdf)
- Zieder et al., “Binomial Channel: On the Capacity-Achieving
  Distribution and Bounds on the Capacity,” ISIT 2024.
  [Published author copy](https://re.public.polimi.it/bitstream/11311/1276570/1/Binomial_Channel.pdf)
- Favano et al., “The Binomial Channel: On Capacity, Optimal Inputs,
  and Beta-Binomial Approximation,” Sections V–VI.
  [Author preprint v2](https://arxiv.org/html/2607.02683v2)
- Baniasadi et al., “An Improved Lower Bound on Support Size of
  Capacity-Achieving Inputs for the Binomial Channel,” Sections III–IV.
  [Author preprint v3](https://arxiv.org/html/2605.12472v3)
- Abbott and Machta, “A Scaling Law From Discrete to Continuous
  Solutions of Channel Capacity Problems in the Low-Noise Limit,”
  J. Stat. Phys., 2019, §3 discusses the Poisson approximation near the
  endpoints. [Version of record](https://doi.org/10.1007/s10955-019-02296-2)
- Firdaus, Barletta, and Dytso, “An $A^{4/3}$ Lower Bound on the
  Support Cardinality of the Amplitude-Constrained AWGN Channel,” §IV.
  [Author preprint](https://arxiv.org/html/2612.01667)
- Novelty check. I searched for “binomial channel capacity second order
  n^-1/2 correction Poisson boundary minimax redundancy,”
  “Bernoulli minimax redundancy second-order expected redundancy,” and
  “Bernoulli channel capacity endpoint Poisson limit.” I compared the
  capacity bounds in Favano et al., §§V-A–V-C, and the structural
  bounds in §§VI-D–VI-I. Their capacity bounds control the first-order
  limit and their output comparison uses the beta-binomial law.
  Xie–Barron identify the leading capacity asymptotics and describe
  the boundary effect. Abbott–Machta discuss endpoint behavior at
  Poisson scale. I found no Poisson variational coefficient, uniqueness
  theorem for the entire scaled prior, or result locating all the
  limiting entropy cost at the endpoints in those sources.
