---
problem: deletion-channel-high-d-limit
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The three-sample waveform channel in the earlier high-deletion hierarchy has an exact finite-dimensional reduction: at most three successive intervals of constant label density suffice after taking closure. Single-switch waveforms alone give an explicit capacity, and two-switch waveforms strictly improve it.

## Approach

Use cumulative zero-mass as a function of cumulative one-mass. At fixed total zero-mass, every linear functional of the three-sample row is an integral of a quadratic in this monotone function. Its maximizers require only a step or a clipped ramp.

## Claims

1. **[proved]** Let $A_3$ be the capacity of observing the ordered binary labels at three hidden uniform sample times. Its supremum over pure measurable waveforms is the same as the capacity of the compact row family formed by at most three successive intervals with constant, possibly fractional, binary label probabilities in each interval. Here observations in a fractional interval draw their labels independently according to that interval's probability.
2. **[proved]** Restricting to constants and one-switch waveforms gives capacity $\log_2(11/4)$. With pure two-switch waveforms included, $A_3\ge \log_2(11/4+2r)$ where $r=2^{13}/3^{25/2}>0$.

## Details

For fixed total zero-mass $p$, let $q=1-p$. Write $x(y)$ for the cumulative zero-mass reached at cumulative one-mass $y\in[0,q]$. It is nondecreasing in $[0,p]$, with jumps representing pure zero intervals. For instance
$$
P(001)=3\int_0^q x(y)^2\,dy,\qquad
P(010)=6\int_0^q x(y)(p-x(y))\,dy,
$$
and $P(100)=3\int_0^q(p-x(y))^2dy$. The words with two ones have the symmetric formulas integrating against zero-mass. The cumulative masses are absolutely continuous functions of physical time, and integration by parts gives $\int y\,dx=pq-\int x\,dy$ and $\int y^2\,dx=pq^2-2\int yx\,dy$. Thus for any linear objective of the eight row entries the variable part at fixed $p$ is
$$
\int_0^q [A x(y)^2+(B+Cy)x(y)]\,dy
$$
for fixed real coefficients.

For $A\ge0$, the layer-cake integral expresses $x$ as an average of nondecreasing $\{0,p\}$-valued steps. Convexity then bounds the objective by its largest value at such a step. For $A<0$ and $C\ge0$, the pointwise maximizer is the affine function $-(B+Cy)/(2A)$ clipped to $[0,p]$. It is nondecreasing and hence feasible in the closure. For $A<0$ and $C<0$, the constant function with the same mean as $x$ only improves the objective, since $\int x^2\ge q(\bar x)^2$ and $\int yx\ge\bar x\int y$. The latter follows by integrating $(y-y')(x(y)-x(y'))\ge0$ over the square.

A step corresponds to pure labels in at most three intervals, as does a constant. A clipped affine ramp has a single interval of fixed mixing proportion and at most one pure interval at either side. A side interval may represent clipping to $0$ or $p$ (ones only) or an initial or final jump (zeros only). Mixed intervals are approximable by fine periodic pure intervals of the same densities: the cumulative masses converge uniformly, and the integrals of their continuous polynomial functions against the cumulative measures converge by weak convergence. The all-zero and all-one cases require no ramp. The family of at most three mixed intervals is compact, since its parameters are interval lengths summing to 1 and three densities in $[0,1]$, and all row entries are polynomials in them by conditioning on interval counts. Equal support maxima for all linear objectives show that every original row lies in the convex hull of this family. Replacing any such row by a mixture of its generating rows while refining the prior only increases mutual information by concavity of row entropy. Conversely any finite choice of mixed rows and prior can be approximated by pure rows, preserving information in the limit by finite-alphabet continuity.

For Claim 2 use a reference output law giving each constant word mass $a=4/11$ and each of the four nonconstant nonalternating words mass $b=3/44$. A one-switch row with zero-mass $p$ obeys
$$
D(P\|Q)+\ln a=-3h(p)+3p(1-p)\ln(3a/b)\le0
$$
in nats. Here $h(p)\ge4p(1-p)\ln2$ follows from the nonnegative even-power series of $\ln2-h(p)$ in $2p-1$, as in the earlier two-sample proof. Equality holds for constants and midpoint switches. A total prior weight $a$ on the two midpoint switches, divided equally, and the remainder divided equally between constants gives exactly $Q$, so the radius bound is attained.

Now add a group consisting of $010$ and its complement as input waveforms, each with three intervals of length $1/3$. The $010$ waveform's row has masses $8/27,1/27$ on $000,111$, $3/27$ on each nonconstant nonalternating word, $6/27$ on $010$ and zero on $101$. Assign output masses $a'=(11/4+2r)^{-1}$ per constant, $b'=3a'/16$ per nonalternating nonconstant word, $c'=r a'$ per alternating word. Equality of the divergence of this new row with $-\ln a'$ gives
$$
6\ln(c'/a')=8\ln 8+12\ln 3+6\ln 6-27\ln 27-12\ln(3/16)
=78\ln2-75\ln3.
$$
The reference output is attained by prior group weights $9c'$ on the two-switch waveforms, $a'-(16/3)c'$ on the midpoint switches, and the remainder on the constants, in each group divided equally. These are positive, using $0<r<3/16$. All supported rows have the same divergence, proving the lower bound in bits.

## Verification

The previously computed two-sample case appears in [2026-12-02-codex-sync-highd.md](2026-12-02-codex-sync-highd.md). I compared the reduction to Dalai's and Rubinstein–Con's exact-survivor setups and searched “three ordered uniform samples binary waveform capacity” and “exact three survivors deletion channel signature moments.” The calculation gives a finite-dimensional way to bound $A_3$ and a specific improvement over one-switch waveforms. Its upper bound on the high-deletion constant via $(A_3+1)/4$ would still be weaker than the claimed quarter bound, even using the lower bound on $A_3$ here. The exact limiting constant and renewal optimality remain open.

## References

- M. Dalai, “A new bound for the capacity of the deletion channel with high deletion probabilities,” 2011. [arXiv](https://arxiv.org/abs/1004.0400).
- I. Rubinstein and R. Con, “Improved upper and lower bounds on the capacity of the binary deletion channel,” 2023. [arXiv](https://arxiv.org/abs/2305.07156).
