---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=10$ and $n=2$, the only maximizers are the
   permuted coordinate projections for every $0<\alpha<9/10$.

## Reduction and high-noise endpoint

The [column compression](2026-11-29-m7mdd77-seven-symbol-two-coordinate.md)
reduces every fiber size to nested profiles. The
[size recurrence](2026-11-29-m7mdd77-eight-symbol-two-coordinate.md)
compares every unbalanced partition using bounds for the individual
sizes. For balanced partitions, the strict comparison of the line
with every nested size-ten profile other than the line suffices.
A size-ten fiber other than a line that compresses to a line has
strictly lower score than that line.

Write $\rho=1-\tfrac{10}{9}\alpha$. The verifier finds 92,889 nested
profiles. The coefficient of $\rho^2/2$ for a line is $Q_\ell=9/10$.
For size-ten profiles other than lines it finds a coefficient gap of
at least $4/25$. Over every unbalanced partition the sum of per-size
maxima is at most $10Q_\ell-9/55$. For $0\le\rho\le1/16$ the
product kernel gives $u\ge p/2$, $|u'|\le29p$, $|u''|\le162p$,
and $|u'(0)|\le18p$. The Taylor bound per posterior term is
$$
\frac{4(29p\rho)^3}{6p^2}+\frac{(81p\rho^2)(47p\rho)}{2p}
<32768p\rho^3 .
$$
The gap is therefore at least $\tfrac2{25}\rho^2-65536\rho^3>0$
for $0<\rho\le2^{-20}$. This holds for each nested size-ten
comparison and for the full unbalanced comparison.

## Low-noise endpoint

A nested size-ten fiber other than a line has at most 74
ordered distance-one pairs within it, so at least $180-74=106$
ordered distance-one pairs leave it. A line has 90 such pairs
leaving it. As in the seven-symbol comparison, the entropy
contribution of the competing fiber is at least
$$
\frac{106}{100\cdot9}\alpha(1-\alpha)(\ln(1/\alpha)-\ln2)
\ge \frac{\alpha}{10}\frac{117}{100}(\ln(1/\alpha)-\ln2)
$$
for $0<\alpha\le2^{-36}$. The line's contribution is at most
$(\alpha/10)(\ln(1/\alpha)+1+\ln9)$. Since $9^5<2^{16}$,
the difference of the bounds after division by $\alpha/10$
is at least
$$
\frac{17}{100}\ln(1/\alpha)
-\left(\frac{117}{100}+\frac{16}{5}\right)\ln2-1
\ge\frac74\ln2-1>0 .
$$
For a nonuniform label law, the quadratic tangent bound on
$t\ln t$ at $1/10$ gives entropy at most $\ln10-1/10000$.
The dictator loses at most $2\sqrt\alpha+4\alpha<1/10000$
on this interval, so it also beats every unbalanced law.

## Exact middle interval

The verifier covers $[2^{-20},1-2^{-36}]$ in $\rho$. Its right
endpoint corresponds to $\alpha=\tfrac9{10}2^{-36}$, so the
interval comparisons and endpoint estimates cover all allowed
probabilities. The certificate uses dyadic value and derivative
enclosures and the exact size recurrence.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_ten_symbols.py

The run covers 132 intervals, with maximum bisection depth 33.
