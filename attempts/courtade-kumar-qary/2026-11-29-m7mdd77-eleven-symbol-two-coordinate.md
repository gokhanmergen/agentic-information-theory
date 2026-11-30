---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=11$ and $n=2$, the only maximizers are the
   permuted coordinate projections for every $0<\alpha<10/11$.

We use the [column compression](2026-11-29-m7mdd77-seven-symbol-two-coordinate.md)
and the [exact recurrence](2026-11-29-m7mdd77-eight-symbol-two-coordinate.md)
for unbalanced fiber sizes. At a fixed size, compression increases the
fiber score, so the verifier only needs to compare nested profiles.
If a size-eleven fiber other than a line compresses to a line, its score
strictly increases. Eleven disjoint lines must be parallel.

## High noise

Write $\rho=1-\tfrac{11}{10}\alpha$. The verifier counts 353,739 distinct
nested profiles. The coefficient of $\rho^2/2$ for a line is $10/11$.
Among the competing size-eleven profiles the coefficient gap is at
least $18/121$. For an unbalanced partition the coefficient gap is at
least $5/33$, using the per-size upper bounds and the exact recurrence.
For $0\le\rho\le1/16$, the product kernel gives
$u\ge p/2$, $|u'|\le33p$, $|u''|\le200p$, and $|u'(0)|\le20p$.
As in the ten-symbol proof, each Taylor remainder is bounded by
$$
\frac{4(33p\rho)^3}{6p^2}+\frac{(100p\rho^2)(53p\rho)}{2p}
<32768p\rho^3 .
$$
The gap is at least $\tfrac9{121}\rho^2-65536\rho^3>0$ on
$0<\rho\le2^{-20}$. This applies both to individual nested size-eleven
comparisons and to the full unbalanced comparison.

## Low noise

A nested size-eleven fiber other than a line has at most 92 ordered
distance-one pairs inside it. This leaves at least $220-92=128$
ordered pairs crossing out of it, compared with 110 for a line.
The one-error lower bound for the competing fiber's entropy contribution
is at least
$$
\frac{128}{121\cdot10}\alpha(1-\alpha)(\ln(1/\alpha)-\ln2)
\ge\frac{\alpha}{11}\frac{231}{200}(\ln(1/\alpha)-\ln2)
$$
when $0<\alpha\le2^{-40}$. The line's contribution is at most
$(\alpha/11)(\ln(1/\alpha)+1+\ln10)$. The difference, divided by
$\alpha/11$, is positive since $10^3<2^{10}$ and
$$
\frac{31}{200}\ln(1/\alpha)-\left(\frac{231}{200}+\frac{10}{3}\right)\ln2-1
\ge\frac{1027}{600}\ln2-1>0 .
$$
An unbalanced label law has an entropy deficit of at least $1/14641$
below $\ln11$ by the quadratic tangent bound at $1/11$. The dictator
loses at most $2\sqrt\alpha+4\alpha<1/14641$ for $\alpha\le2^{-40}$.

## Exact middle interval

The verifier covers $[2^{-20},1-2^{-40}]$ in $\rho$. The right endpoint
corresponds to $\alpha=\tfrac{10}{11}2^{-40}$, so the three analytic
and computational regions cover the full admissible interval.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_eleven_symbols.py

The exact run covered 138 intervals, with maximum bisection depth 37.
