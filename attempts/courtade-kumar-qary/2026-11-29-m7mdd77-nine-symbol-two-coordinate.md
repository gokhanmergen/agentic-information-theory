---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For $q=9$ and $n=2$, the only maximizers are the
   permuted coordinate projections for every $0<\alpha<8/9$.

## Reduction

The [column compression](2026-11-29-m7mdd77-seven-symbol-two-coordinate.md)
and the [size recurrence](2026-11-29-m7mdd77-eight-symbol-two-coordinate.md)
apply with nine rows and nine output labels. At a fixed fiber size
$k$, it suffices to compare nested profiles. For an unbalanced
partition, sum the size bounds on $kF_\ell-9F_A$ using the recurrence.
For a balanced partition, a strict comparison for the nested profiles
of size nine other than lines suffices. Any fiber other than a line
that compresses to a line has strictly lower score than that line.

## Endpoint estimates

Write $\rho=1-\tfrac98\alpha$. There are 24,565 nested profiles.
The coefficient $Q_\ell$ of $\rho^2/2$ for a line is $8/9$.
The verifier checks a coefficient gap of at least $14/81$ for
the size-nine profiles other than lines and a total coefficient
gap of at least $8/45$ for every unbalanced partition. For
$0\le\rho\le1/16$, the product kernel satisfies $u\ge p/2$,
$|u'|\le24p$, $|u''|\le128p$ and $|u'(0)|\le16p$.
The Taylor error per posterior term is bounded by
$$
\frac{4(24p\rho)^3}{6p^2}+\frac{(64p\rho^2)(40p\rho)}{2p}
<16384p\rho^3 .
$$
Consequently the gap is at least
$\tfrac7{81}\rho^2-32768\rho^3>0$ for $0<\rho\le2^{-19}$,
both for the balanced comparison of individual fibers and for
the unbalanced comparison of the full partitions.

A nested size-nine fiber other than a line has at most 58
ordered internal distance-one pairs, so at least $144-58=86$
ordered distance-one pairs leave it. The corresponding line
has 72 such pairs leaving it. The one-error entropy bound
therefore gives, for $\alpha\le2^{-33}$, a contribution at least
$$
\frac{86}{81\cdot8}\alpha(1-\alpha)(\ln(1/\alpha)-\ln2)
\ge \frac{\alpha}{9}\frac{118}{100}(\ln(1/\alpha)-\ln2).
$$
The line's contribution is at most
$(\alpha/9)(\ln(1/\alpha)+1+\ln8)$. The former is strictly
larger since
$\tfrac{18}{100}\ln(1/\alpha)-\tfrac{118}{100}\ln2-1-\ln8
\ge\tfrac{44}{25}\ln2-1>0$.
A nonuniform output law has entropy at most $\ln9-1/6561$
by the quadratic tangent bound at $1/9$. On this same interval
the dictator loses at most $2\sqrt\alpha+4\alpha<1/6561$ from
$\ln9$ and is strictly better.

## Exact middle interval

The exact interval verifier covers $[2^{-19},1-2^{-33}]$ in
$\rho$, overlapping both endpoint regions. It uses the same
integer enclosure and size recurrence as the eight-symbol case.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_nine_symbols.py

The run covers 123 intervals, with maximum bisection depth 30.
