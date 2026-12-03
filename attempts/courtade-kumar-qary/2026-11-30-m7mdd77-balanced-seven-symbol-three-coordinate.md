---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[7]^3$ and deterministic quantizers
   with seven equiprobable output labels, the only maximizers of
   $I(f(X);Y)$ are permuted coordinate projections, for every
   crossover probability $0<\alpha<6/7$ of the symmetric channel.

## Grouped slice profiles

Let $k=49$, $N=343$, $p=k/N=1/7$, $\rho=1-7\alpha/6$, and
$b=(1-\rho)/7$. Work in nats. Each fiber has $49$ elements.
The [coordinate compression](2026-11-29-m7mdd77-ternary-three-coordinate.md)
increases its score. If a fiber compresses to a slab, its score
strictly increases unless it was already a slab, as follows
from the strict comparison for incomparable slices.

Use the [grouped slice construction](2026-11-30-m7mdd77-unrestricted-six-symbol-three-coordinate.md)
in the seven-symbol cube. For a downset, choose an axis
maximizing the squared sum $B$ of its slice sizes. The necessary
condition for a side length is $6R^2+(k-R)^2\le6B$, where $R$
is the lower bound on the first marginal count on the corresponding
transverse axis. The tuple with a single size $49$ and six zeros
represents a slab. The other 14,557 eligible tuples fall into
38 groups by largest slice size.

For each group the rational coefficient envelopes give virtual
posterior entries of the form
$$
u=kb^3+c_1b^2\rho+c_2b\rho^2+z\rho^3 .
$$
The coefficient envelopes preserve their totals, so $\sum_y u_y=k$
and convexity bounds each fiber's score above by
$N^{-1}\sum_y\phi_p(u_y)$, with
$\phi_p(u)=u\ln(u/p)-u+p$. Exactly $k$ entries have $z=1$.
The checker verifies $0\le c_1\le147$ and $0\le c_2\le21$.
This gives $u\le(7b+\rho)^3=1$.

## High noise

Write $u/p=1+\rho a+\rho^2 d+\rho^3 e$. The coefficient
formula gives
$$
a=7c_1/k-3,\qquad
d=3-14c_1/k+49c_2/k,\qquad
e=-1+7c_1/k-49c_2/k+7z .
$$
It follows that $|d|\le39$ and $|e|\le27$. The largest
normalized sum $\mathbb E a^2$ among the grouped profiles is
$A=6-640/2401$. Therefore
$\mathbb E[(u/p-1)^2]\le\rho^2(A+5h+h^2)$ with
$h=\rho(39+27\rho)$, using the triangle inequality in
$L^2$ and $\sqrt A<5/2$.

The lower density bound $u/p\ge(1-\rho)^3\ge1-3\rho$
gives a score upper bound of the variance divided by
$2(1-3\rho)$ after normalizing by $p$. For the slab the
normalized score is at least $6\rho^2/[2(1+6\rho)]$.
The strict comparison follows at $\rho=2^{-12}$ from the
verified rational inequality
$6(1-3\rho)>(1+6\rho)(A+5h+h^2)$. It extends to all
smaller positive $\rho$ because the left side decreases
and the right side increases.

## Low noise

Write $H$ for the entropy of the virtual output law $u/k$.
On entries with $z=0$ put $w=c_2/6$. These entries satisfy
$\alpha\rho^2 w\le u\le 1-\rho^3$. For
$0<\alpha\le2^{-16}$, the upper bound is less than $1/4$,
where $-u\ln u$ increases. Thus their entropy contributions
are at least those at $\alpha\rho^2 w$. The entries with $z=1$
satisfy $u\ge\rho^3$. Put
$$
\lambda=\frac1k\sum_{z=0}w,\qquad B=\frac1k\sum_{z=0}w\ln w .
$$
If the mass of $u/k$ on $z=0$ is $E$, the inequality
$-\ln u\ge1-u$ on the entries with $z=1$ bounds their contribution
below by $\rho^3 E$, and $E\ge\alpha\rho^2\lambda$. Summing
these two estimates and dropping the nonnegative term involving
$-2\ln\rho$ gives
$$
H-\ln k\ge
 \alpha\bigl[\rho^2\lambda\ln(1/\alpha)+\rho^5\lambda-\rho^2 B\bigr].
$$
The verifier finds $\lambda\ge22/21$. With
$\rho_0=1-(7/6)2^{-16}$ and an upper interval bound $B^+$, it
checks $\rho_0^2\lambda>1$ and
$$
(\rho_0^2\lambda-1)16\ln2+
\rho_0^5\lambda-\max(B^+,\rho_0^2 B^+)>1+\ln6
$$
for all 38 profiles. Consequently the virtual entropy increase
is strictly greater than $\alpha[\ln(1/\alpha)+1+\ln6]$.
This expression bounds the slab's entropy increase above,
proving the strict comparison throughout the low-noise range.

## Verification and equality

The [exact verifier](code/verify_balanced_seven_symbol_three_coordinates.py)
checks 128 accepted intervals at depth at most 16 on
$[2^{-12},1-2^{-16}]$ in $\rho$. Its certified score gap is at
least $8514371/48272958505877504$ nats there. It uses the
directed interval arithmetic from the five- and six-symbol
proofs. The middle and endpoint ranges overlap.
Every nonslab fiber has a strictly smaller score than a slab.
Slabs on different coordinates intersect, so a partition
attaining equality uses one coordinate and permutes its labels.

Run with Python assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_balanced_seven_symbol_three_coordinates.py

## Dead ends and related work

A low-noise bound using only the maximum outside posterior loses
the separate contributions of small outside coefficients. The
weighted logarithmic sum $B$ gives the larger endpoint interval
used here. I checked the [original Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
and [Formal Conjectures entry](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/CourtadeKumar/).
Both treat binary inputs. The result extends the catalog's
grouped six-symbol method to the balanced seven-symbol case.
