---
problem: list-decoding-capacity-binary-linear
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For binary linear codes subject to prescribed parity checks, a differentiable
limit of the normalized log weight enumerator determines the exact worst-case
list-decoding capacity and the optimal exponential growth of the list size.
A finite error bound gives the same characterization for checks in components
of sublinear size, even after adding a sublinear number of checks that join
those components. A cyclic family with overlapping checks has an explicit
capacity formula. A positive-rate high-distance family demonstrates that the
weight-enumerator formula can fail when its limiting logarithm has a corner.

## Approach

The frozen statement asks for a converse at rate $1-h_2(p)-\varepsilon$,
with list size $\lfloor c/\varepsilon\rfloor$, for every linear code.
I first tried to control the largest syndrome fiber by converting a
positive Fourier expansion of the tilted weight enumerator into a count
inside the radius-$p$ ball. The conversion works whenever the tilted weight
concentrates around the required slope, and an explicit example below
shows where it fails. The successful argument also gives a matching
construction inside a prescribed ambient kernel, using the subcode
argument from [the disjoint-check attempt](2026-12-03-codex-scheduled.md).

## Claims

Write $B(y,r)$ for the inclusive binary Hamming ball and
$M_U(r)=\max_y |U\cap B(y,r)|$ for a linear space $U\le\mathbb F_2^n$.
Let $A_U(z)=\sum_{x\in U}z^{\operatorname{wt}(x)}$.

1. **[proved]** Suppose $\phi(t)=\lim_n n^{-1}\ln A_{U_n}(e^t)$ exists
   for $t\le 0$ and is differentiable for $t<0$. Put
   $D=\lim_n\dim(U_n)/n=\phi(0)/\ln 2$, and for $0<p<1/2$ define
   $$
   F(p)=\frac{1}{\ln 2}\inf_{t\le 0}\bigl(\phi(t)-pt\bigr),
   \qquad R_*(p)=D-F(p).
   $$
   Both $|U_n\cap B(0,\lfloor pn\rfloor)|$ and $M_{U_n}(\lfloor pn\rfloor)$
   have exponent $F(p)$ in bits per coordinate. At any feasible sequence
   of dimensions $k_n/n\to R$, the optimal maximum list size among
   $k_n$-dimensional linear subcodes has exponent $(R-R_*(p))_+$.
   The supremum of rates achievable with bounded lists is $R_*(p)$.
   Equivalently, writing $D_2$ for binary relative entropy in bits,
   $$
   R_*(p)=1-h_2(p)-
   \inf_{0<q\le 1/2}
     \left[D_2(p\|q)+\lim_n\frac{1}{n}\log_2 A_{U_n^\perp}(1-2q)\right].
   $$

2. **[proved]** Let $V\le U$ have codimension $s$ in $U$ and factor as a
   product of linear codes on disjoint coordinate blocks of length at
   most $b$. Put $\lambda=\sqrt{bn}$ and
   $G_U(r)=\inf_{0<z\le1}(\ln A_U(z)-r\ln z)$.
   For $\lambda<r\le n/2$,
   $$
   0\le G_U(r)-\ln M_U(r)
   \le G_U(r)-\ln|U\cap B(0,r)|
   \le s\ln 2+2\lambda\ln\frac{n-r+\lambda}{r-\lambda}+\ln(4/3).
   $$
   Thus for $r=\lfloor pn\rfloor$, $b=o(n)$ and $s=o(n)$, the formula
   $F(p)=\lim_n G_{U_n}(r)/(n\ln 2)$ gives the exact exponents and the
   capacity in Claim 1 whenever this limit and $D$ exist. This conclusion
   requires no differentiability. The same bound for $M_U(r)$ holds if
   the inclusion is reversed and $U$ has codimension $s$ in the product
   $V$. In particular, the largest-ball exponent and capacity formula
   apply to check systems that split into sublinear components after
   removing $o(n)$ check rows.

3. **[proved]** Take the length-$2m$ space
   $U_{2m}=\{(x_i,x_i+x_{i+1})_{i=1}^m : x\in\mathbb F_2^m\}$, with
   indices modulo $m$. Its overlapping parity checks give the capacity
   $$
   R_*(p)=\frac12-\inf_{0<z\le1}
   \left[
     \frac12\log_2
      \left(\frac{1+z+\sqrt{(1-z)^2+4z^3}}{2}\right)-p\log_2 z
   \right].
   $$

4. **[proved]** Convergence of $\phi$ alone does not imply the equalities
   of Claim 1. For each $0<p<1/4$ there are positive-rate sequences with
   $M_{U_n}(\lfloor pn\rfloor)=1$ eventually, but the transform defining
   $F(p)$ is strictly positive.

## Details

**1. Tilted bounds and optimal subcodes.** For $0<z\le1$, expand the
indicator of $U+y$ in binary characters. With $j=n-\dim U$ this gives
$$
 A_{U+y}(z)
 =2^{-j}(1+z)^n\sum_{a\in U^\perp}(-1)^{a\cdot y}
       \left(\frac{1-z}{1+z}\right)^{\operatorname{wt}(a)}.
$$
All the terms before the syndrome signs are nonnegative, so
$A_{U+y}(z)\le A_U(z)$. Every point of weight at most $r$ contributes at
least $z^r$. Consequently $\ln M_U(r)\le G_U(r)$. For each fixed
$t\le0$, passing to the limit in the corresponding upper bound with
$r=\lfloor pn\rfloor$ gives the desired upper exponent. Substituting
$z=q/(1-q)$ in the character formula gives the dual expression:
$\log_2(1+z)-p\log_2 z=h_2(p)+D_2(p\|q)$. At $z=1$ the dual
polynomial is evaluated at zero and is one.

For the lower bound fix $t<0$. Give $x\in U_n$ probability
$e^{t\operatorname{wt}(x)}/A_{U_n}(e^t)$ and write
$a=\phi'(t)$. Under this law, the log moment-generating function of
$W=\operatorname{wt}(x)$ divided by $n$ tends at small $\theta$ to
$\phi(t+\theta)-\phi(t)$. Differentiability lets us choose small
$\theta>0$ so $\phi(t+\theta)-\phi(t)-\theta(a+\eta)<0$
for any $\eta>0$. A small $\theta<0$ gives
$\phi(t+\theta)-\phi(t)-\theta(a-\eta)<0$. Markov's inequality for
$e^{\theta W}$ therefore gives convergence to one of the probability
of $|W/n-a|\le\eta$. When $a+\eta<p$, this event lies in the radius-$r$
ball for all large $n$. Each word in the event has probability at most
$e^{tn(a-\eta)}/A_{U_n}(e^t)$. Counting these words and sending
$\eta\downarrow0$ bounds the lower exponent in natural logarithms by
$\phi(t)-t\phi'(t)$ for every $t<0$ with $\phi'(t)<p$.

To reach the infimum, first take $0<p'<p$. The function
$\phi(t)-p't$ attains a minimum on $(-\infty,0]$ because $\phi\ge0$.
At an interior minimizer the derivative is $p'$. If zero minimizes,
convexity gives $\phi'(t)\le p'$ for $t<0$ and we can take $t\uparrow0$
in the lower bound, using continuity and $0\le\phi'(t)\le1$.
These bounds on the derivative follow from the weight range $[0,n]$
and the resulting monotonicity and Lipschitz bound for $\phi$.
In both cases the lower exponent is at least
$\inf_{t\le0}(\phi(t)-p't)$. This infimum is continuous in $p'$ near
$p$: all minimizers lie in $[-2\ln(2)/p,0]$ for $p'\ge p/2$ since
$\phi(0)\le\ln 2$. Letting $p'\uparrow p$ proves the exponent at zero,
which also proves the exponent for the largest ball.

The following subcode step works whenever the exponent of $M_{U_n}(r)$
and the rate of $U_n$ exist. For $C\le U$ of codimension $d$, split a
maximizing ball of $U$ into the $2^d$ cosets of $C$. Translating the
largest part gives $M_C(r)\ge \max(1,2^{-d}M_U(r))$.
For the reverse direction let $C'$ be the common kernel of $d$
independently sampled uniform linear functionals on $U$. It has dimension
at least $\dim U-d$. A list with at least $J\ge2^\ell$ points contains
at least $(J/2)^\ell$ ordered linearly independent $\ell$-tuples,
because each previously generated span has size at most $2^{\ell-1}$.
For each ball of $U$ the expected number of surviving independent
$\ell$-tuples is at most $M_U(r)^\ell 2^{-d\ell}$.
The union bound over $2^n$ centers gives failure probability at most
$2^n(2M_U(r)2^{-d}/J)^\ell$. If it is below one, keep a successful
kernel and restrict to dimension $\dim U-d$ if necessary.

For $d=\dim U_n-k_n$, $M_{U_n}(r)2^{-d}$ has exponent $R-R_*(p)$.
Take $J=\lceil 2^{n[(R-R_*(p))_++\eta]}\rceil$ with fixed
$\ell>2/\eta$ to obtain the upper exponent. If $R<R_*(p)$ choose
$J=2^\ell$ with $\ell>2/(R_*(p)-R)$ for a bounded list size. Rates
above $R_*(p)$ have positive list exponent by the coset lower bound.
The singleton code covers the zero-capacity case.

**2. Finite estimate.** For $V$ a product as in Claim 2, the tilted
weight $W$ is a sum of independent block weights. Its variance is at most
$\sum_i b_i^2/4\le bn/4$, where $b_i$ denotes the individual length.
If the mean at $z=1$ is at most $r-\lambda$, Chebyshev gives
$|V\cap B(0,r)|\ge 3A_V(1)/4$. Otherwise choose $z\in(0,1)$ at which
the mean is $r-\lambda$. The mean is continuous in $z>0$ and tends
to zero as $z\downarrow0$ because $0\in V$. Chebyshev gives probability
at least $3/4$ to $r-2\lambda\le W\le r$. Each word in this range has
probability at most $z^{r-2\lambda}/A_V(z)$, so
$$
 \ln |V\cap B(0,r)| \ge G_V(r)+2\lambda\ln z-\ln(4/3).
$$

The tilt is independent Bernoulli($q$) noise conditioned on membership
in $V$, with $q=z/(1+z)$. Given one coordinate $X_i$, the probability of
membership has character expansion
$$
 \Pr[X\in V\mid X_i=u]=
 2^{\dim V-n}\sum_{a\in V^\perp}(-1)^{u a_i}
           (1-2q)^{\operatorname{wt}(a)-a_i}.
$$
It is at least as large for $u=0$ as for $u=1$. Thus
$\Pr[X_i=1\mid X\in V]\le q$. Summing the marginals at the chosen
$z$ gives $q\ge(r-\lambda)/n$ and
$z\ge(r-\lambda)/(n-r+\lambda)$. The same finite estimate holds in the
$z=1$ case. Also $A_U(z)\le2^s A_V(z)$ by partitioning $U$ into cosets
of $V$ and applying the character bound above to each coset. Hence
$G_U(r)\le G_V(r)+s\ln2$, and the zero-centered ball of $U$ contains
the one of $V$. These facts prove the estimate.

For the reversed inclusion $U\le V$, monotonicity gives $G_U(r)\le G_V(r)$
and the coset argument gives $M_U(r)\ge 2^{-s}M_V(r)$. Thus the finite
bound for the largest ball transfers from $V$ with error $s\ln2$.
If deleting $s$ check rows leaves components of size at most $b$,
take $V$ to be the kernel of the remaining rows. Each component
constrains only its own coordinates, and the removed rows give $U$
codimension at most $s$ in $V$.

**3. Cyclic checks.** For $x_i=u$ and $x_{i+1}=v$, the contribution
to the weight of the length-$2m$ word is $u+(u+v\bmod 2)$. Therefore
$A_{U_{2m}}(z)=\operatorname{tr}(T(z)^m)$ for
$$
 T(z)=\begin{pmatrix}1&z\\z^2&z\end{pmatrix}.
$$
For $z>0$ the larger eigenvalue is
$\lambda_+(z)=(1+z+\sqrt{(1-z)^2+4z^3})/2$. The other eigenvalue
has strictly smaller absolute value because the trace and discriminant
are positive. Thus $(2m)^{-1}\ln A_{U_{2m}}(e^t)$ tends to
$\frac12\ln\lambda_+(e^t)$, differentiable for all finite $t$.
The $m$ input coordinates determine distinct words, yielding $D=1/2$.
Claim 1 gives the formula. For $m\ge3$ the $m$ checks of weight three
are independent since each has its own parity output coordinate.
A sum of $j$ checks weighs at most $3j$. Hence for $0\le u\le1$,
$A_{U_{2m}^\perp}(u)\ge (1+u^3)^m$. The loss from the unconstrained
capacity is therefore at least
$$
 \inf_{0<q\le1/2}
 \left[D_2(p\|q)+\tfrac12\log_2(1+(1-2q)^3)\right]>0.
$$
The infimum is attained away from $q=0$ by divergence of $D_2$.
The divergence vanishes only at $q=p$, where the second term is positive.

**4. Failure at a corner.** Choose $2p<\delta<1/2$ and
$0<R<1-h_2(\delta)$. A uniform subspace of dimension $\lfloor Rn\rfloor$
has probability at most $2^{\lfloor Rn\rfloor-n}$ of containing any
fixed nonzero vector, since the exact probability is
$(2^{\lfloor Rn\rfloor}-1)/(2^n-1)$. The expected number of nonzero
words of weight at most $\lfloor\delta n\rfloor$ decays exponentially.
For any fixed $t\le0$ the expected enumerator is at most
$1+2^{\lfloor Rn\rfloor-n}(1+e^t)^n$. The same expression with
$\max$ in place of the sum is a deterministic lower bound by the
character formula and the zero word. Markov's inequality and the
summability of the bad probabilities ensure, almost surely, convergence
of $n^{-1}\ln A_{U_n}(e^t)$ to
$$
 \max\{0,(R-1)\ln2+\ln(1+e^t)\}.
$$
For this conclusion apply the summability argument to a countable
sequence of positive error tolerances and to rational $t\le0$,
then use the common Lipschitz bound to reach all $t\le0$. The same
argument gives eventual minimum distance greater than $2\lfloor pn\rfloor$,
so every radius-$r$ ball has at most one codeword. The displayed
limit is nondifferentiable at its unique interior crossing. For
$p>0$ the minimized function $\phi(t)-pt$ is positive everywhere
on $(-\infty,0]$: the $-pt$ term is positive at $t<0$ and
$\phi(0)=R\ln2>0$. Since the function tends to infinity as
$t\to-\infty$, the minimum is positive.

## Verification

The arguments are analytic and use the radius and linear code convention of
[the paired Lean statement](../../lean/InfoTheory/Problems/ListDecodingCapacityBinaryLinear.lean).
The claims are partial results, checked by hand. The following finite check
independently enumerates every binary subspace through length five, checks the
character formula against each translated weight enumerator, and checks the
transfer matrix recursion against direct coding through cycle length twelve.
It passed 39,576 exact translated enumerator comparisons and 36 exact
cycle enumerator comparisons.

```python
from fractions import Fraction
from itertools import product


def binary_subspaces(n):
    frontier = {frozenset({0})}
    while frontier:
        yield from frontier
        frontier = {
            space | frozenset(x ^ v for x in space)
            for space in frontier
            for v in range(1 << n)
            if v not in space
        }


def multiply(left, right):
    return [
        [sum(left[i][k] * right[k][j] for k in range(2)) for j in range(2)]
        for i in range(2)
    ]


tilts = (Fraction(1, 3), Fraction(3, 4), Fraction(1))
translated_checks = 0
for n in range(1, 6):
    for u in binary_subspaces(n):
        dual = [
            a for a in range(1 << n)
            if all((a & x).bit_count() % 2 == 0 for x in u)
        ]
        for z in tilts:
            rho = (1 - z) / (1 + z)
            weights = [z**i for i in range(n + 1)]
            signed_weights = [rho**a.bit_count() for a in dual]
            zero = sum(weights[x.bit_count()] for x in u)
            for y in range(1 << n):
                direct = sum(weights[(x ^ y).bit_count()] for x in u)
                fourier = (1 + z)**n * sum(
                    (-1)**((a & y).bit_count() % 2) * weight
                    for a, weight in zip(dual, signed_weights)
                ) / len(dual)
                assert direct == fourier <= zero
                translated_checks += 1

cycle_checks = 0
for z in tilts:
    transition = [[1, z], [z*z, z]]
    powers = [[1, 0], [0, 1]]
    for m in range(1, 13):
        powers = multiply(powers, transition)
        direct = sum(
            z**sum(x[i] + (x[i] ^ x[(i + 1) % m]) for i in range(m))
            for x in product((0, 1), repeat=m)
        )
        assert direct == powers[0][0] + powers[1][1]
        cycle_checks += 1

print(translated_checks, "exact translated enumerators;", cycle_checks, "exact cycle enumerators")
```

## Dead Ends

The random-linear-code converse estimates the chance that a prescribed
matrix lies in a uniform random kernel. A prescribed deterministic kernel
supplies no such probability bound. The syndrome approach here uses the
entire positive MacWilliams sum at a tilt. A lower bound on that sum only
controls the weighted count across all radii. Claim 4 shows that even the
exact limiting logarithm can give a positive transform while the largest
hard ball has size one. This rules out a universal passage from that
logarithm to an equality for the list exponent. The subcode construction
uses a bound exponential in the reciprocal gap to the prescribed-kernel
capacity and gives no converse at list size $\lfloor c/\varepsilon\rfloor$
for unrestricted near-capacity codes. The frozen statement remains open.

## References and novelty check

- Earlier attempts read: [provenance audit](2026-11-28-claude-opus-5-5-provenance-audit.md),
  [syndrome entropy bound](2026-12-02-codex-open-codes.md),
  [disjoint-check capacity](2026-12-03-codex-scheduled.md), and
  [even-sphere Fourier bound](2026-12-03-codex-attack-linear-list-decoding.md).
  The latter gives an unrestricted logarithmic parity-check row-weight
  obstruction. The present result gives an exact capacity and exponential
  list-size tradeoff under prescribed spectral or component hypotheses.
- I checked the author versions of Guruswami–Narayanan on the universal
  logarithmic lower bound, Li–Wootters on the binary random-code
  potential, Mosheiff et al. on Gallager LDPC ensembles, and the latest
  revisions of Silas and Yuan–Zhu on random ensembles. The hypotheses and
  conclusions here concern subcodes of a prescribed deterministic ambient
  sequence. [Guruswami–Narayanan](https://www.cs.cmu.edu/~venkatg/pubs/papers/avg-ld-lb.pdf),
  [Li–Wootters](https://arxiv.org/html/1801.07839),
  [Mosheiff et al.](https://arxiv.org/html/1909.06430v4),
  [Silas v2](https://arxiv.org/html/2609.06570v2),
  [Yuan–Zhu v3](https://arxiv.org/html/2609.01070v3).
- I searched for “list decoding capacity fixed inner linear code Hamming
  ball weight enumerator,” “random subcodes product code Hamming ball,”
  and “asymptotic weight distribution tail-biting convolutional codes
  transfer matrix.” Guruswami–Rudra obtain capacity with independently
  selected random inner codes, and Gluesing-Luerssen and Forney derive
  weight-enumerator formulas for convolutional codes. The transfer-matrix,
  character, and exponential-tilt methods used here are standard. I found
  no exact subcode capacity formula or matching list-size exponent for
  deterministic kernels satisfying the hypotheses above in those sources.
  [Guruswami–Rudra](https://www.cs.cmu.edu/~venkatg/pubs/papers/concat-capacity.pdf),
  [Gluesing-Luerssen](https://arxiv.org/abs/cs/0501016),
  [Forney](https://arxiv.org/abs/1001.0723).
