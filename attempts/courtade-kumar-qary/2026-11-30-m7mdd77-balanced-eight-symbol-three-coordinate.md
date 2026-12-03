---
problem: courtade-kumar-qary
date: 2026-11-30
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For uniform $X\in[8]^3$ and deterministic quantizers
   with eight equiprobable output labels, the only maximizers
   of $I(f(X);Y)$ are permuted coordinate projections, at every
   crossover probability $0<\alpha<7/8$ of the symmetric channel.

## Grouped fibers

Use the [grouped seven-symbol argument](2026-11-30-m7mdd77-balanced-seven-symbol-three-coordinate.md)
with $k=64$, $N=512$, $\rho=1-8\alpha/7$, and $b=(1-\rho)/8$.
The individual fibers have size $k$. Compression preserves their
size and increases their score, strictly if a nonslab compresses
to a slab. For each other compressed fiber, choose an axis whose
slice sizes have the largest squared sum. The side-length
condition is now $7R^2+(k-R)^2\le7B$ in the terminology of
the grouped proof. The verifier reduces 105,351 eligible nonslab
slice-size vectors to 52 profiles, one for each feasible largest
slice size. The upper profile has entries
$$
u=kb^3+c_1b^2\rho+c_2b\rho^2+z\rho^3,
\qquad \sum_yu_y=k,\quad \sum_y z_y=k .
$$
This follows from the equal totals in the prefix majorizations
of the two coefficient vectors, and the aligned membership ranks.
The checker verifies $0\le c_1\le192$ and $0\le c_2\le24$,
so $0\le u\le1$.

## Endpoints

Put $p=k/N$ and write $u/p=1+\rho a+\rho^2 d+\rho^3 e$.
The bounds on the coefficients give $|d|\le45$ and $|e|\le31$.
The largest value of $\mathbb E a^2$ over the grouped profiles is
$A=7-243/1024$. With $h=\rho(45+31\rho)$, the triangle
inequality gives
$\mathbb E[(u/p-1)^2]\le\rho^2(A+(11/2)h+h^2)$
because $\sqrt A<11/4$. The density lower bound
$u/p\ge1-3\rho$ and the coordinate density upper bound
$1+7\rho$ give the strict comparison for $0<\rho\le2^{-12}$.
The checker evaluates
$7(1-3\rho)>(1+7\rho)(A+(11/2)h+h^2)$ at the right endpoint.

For low noise, evaluate the weighted outside term from the
seven-symbol argument with $w=c_2/7$ on $z=0$. Write
$\lambda=k^{-1}\sum_{z=0}w$ and $B=k^{-1}\sum_{z=0}w\ln w$.
The checker finds $\lambda\ge29/28$. On
$0<\alpha\le2^{-16}$ the entropy increase of $u/k$ is bounded
below by
$$
\alpha[\rho^2\lambda\ln(1/\alpha)+\rho^5\lambda-\rho^2 B] .
$$
Indeed, $\alpha\rho^2 w\le u\le1-\rho^3<1/4$ outside, where
$-u\ln u$ increases. Inside, $u\ge\rho^3$ and $-\ln u\ge1-u$.
For $\rho_0=1-(8/7)2^{-16}$, the checker verifies
$\rho_0^2\lambda>1$ and
$$
(\rho_0^2\lambda-1)16\ln2+
\rho_0^5\lambda-\max(B^+,\rho_0^2B^+)>1+\ln7
$$
using an upper interval bound $B^+$. This exceeds the
coordinate entropy increase after multiplying by $\alpha$
and adding $\alpha\ln(1/\alpha)$.

## Verification and equality

The [verifier](code/verify_balanced_eight_symbol_three_coordinates.py)
uses the same directed interval arithmetic as the seven-symbol
proof. It checks 142 intervals at depth at most 16 on
$[2^{-12},1-2^{-16}]$ in $\rho$, with certified fiber score gap
at least $7552305/36028797018963968$ nats. The endpoint
intervals overlap this range. Every nonslab fiber is strictly
worse than a slab. A partition into slabs must use the same
coordinate because any two slabs on different axes intersect.

Run with Python assertions enabled and NumPy installed.

    python3 attempts/courtade-kumar-qary/code/verify_balanced_eight_symbol_three_coordinates.py

## Scope

The claim covers equal output probabilities. The grouped construction
extends the seven-symbol proof in the catalog. The original
[Courtade–Kumar paper](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
and [Formal Conjectures entry](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Paper/CourtadeKumar/)
use binary inputs.
