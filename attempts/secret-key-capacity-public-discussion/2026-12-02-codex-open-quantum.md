---
problem: secret-key-capacity-public-discussion
date: 2026-12-02
attempter: codex-open-quantum
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

The bound in the frozen equality is strictly positive on the
Pauwels–Gisin–Renner source of secret-key rate zero. This follows
qualitatively from Ribeiro's finite-source positivity theorem after
identifying the frozen entropy penalty with its one-auxiliary form.
An elementary continuity bound also certifies a positive gap
of at least $2^{-40}$ bits on the same source.

## Approach

Use data processing to combine the two auxiliary choices. Then
replace the auxiliary by a genuine stochastic degradation of
$Z$. Its distance from the original joint law is controlled by
the penalty in the objective.

## Claims

1. **[proved]** The frozen upper bound equals
   $$
     B=\inf_{P_{J\mid XYZ}}\{I(X;Y\mid J)+I(XY;J\mid Z)\}.
   $$
2. **[proved]** If a candidate $J$ has cost $a+b$ where
   $a=I(X;Y\mid J)$ and $b=I(XY;J\mid Z)$, then
   $$
      I(X;Y\downarrow Z)\le a+
        2\big[t\log_2|\mathcal X|+h_2(t)\big],
      \qquad t\le\sqrt{b\ln 2/2},
   $$
   for a $t$ depending on $J$. In particular $B=0$ if and
   only if $I(X;Y\downarrow Z)=0$.
3. **[proved]** The frozen equality is false. On the rational
   Pauwels–Gisin–Renner source we have $S=0$ and $B\ge 2^{-40}$
   bits, with no bound on the optimizing auxiliary size.

## Details

For any $U$ and a degradation $P_{J\mid ZU}$,
conditional data processing gives
$I(XY;J\mid Z)\le I(XY;U\mid Z)$. Taking the joint infimum
over the two kernels proves that the frozen objective is at
least $B$. Conversely any joint law for $J$ may be used
as $U=J$, and its degradation from $(Z,U)$ can be the
projection onto $U$. This gives the other inequality.

For Claim 2 define $P'=P_{XYZ}P_{J\mid Z}$ on the same
alphabets, using the original kernel $P_{J\mid Z}$ and any
extension on zero-mass $Z$ symbols. Expanding the relative
entropy gives $D_2(P\|P')=b$, so $t=\mathrm{TV}(P,P')$
obeys the stated Pinsker bound. The new auxiliary is a
degradation of $Z$, hence $I(X;Y\downarrow Z)\le I_{P'}(X;Y\mid J)$.

For two joint laws of $(A,C)$ at distance $s$, split them
into the common part of weight $1-s$ and their differing
parts of weight $s$. The entropy $H(A\mid C)$ for each
law differs from the mixture of the two corresponding
conditional entropies by the mutual information with
the mixture flag given $C$, between $0$ and $h_2(s)$.
Using the same overlap split for the full laws on
$(X,Y,Z,J)$ and marginalizing gives a bound
$t\log_2|\mathcal X|+h_2(t)$ for each of $H(X\mid J)$
and $H(X\mid Y,J)$. Subtracting gives the continuity
bound in Claim 2. If the infimum is zero, both $a$ and
$b$ can approach zero and so must the intrinsic information.
Conversely, postprocessings of $Z$ have zero penalty $b$
and can approach the intrinsic information.

For Claim 3 take the three slices of the source in units of
$1/36$ as
$$
   \begin{pmatrix}5&2\\2&0\end{pmatrix},\qquad
   \begin{pmatrix}0&2\\2&5\end{pmatrix},\qquad
   \begin{pmatrix}5&4\\4&5\end{pmatrix}.
$$
By [1, Theorem 1] and its
[local formal proof](../../lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean),
the operational key rate is zero and
$I(X;Y\downarrow Z)\ge 1/(5832\ln 2)$ bits. If
$a+b<2^{-40}$ bits, then $a<2^{-40}$ and $t\le 2^{-20}$.
On that interval $h_2(t)$ is increasing and
$h_2(2^{-20})\le 22\cdot 2^{-20}$, by
$-(1-t)\ln(1-t)\le t$ and $1/\ln 2<2$.
As $|\mathcal X|=2$, the right side of Claim 2 is then
at most $2^{-40}+46\cdot 2^{-20}<1/5832$. This contradicts
the lower bound. Taking the infimum yields the positive
certified gap in the frozen expression.

## Verification

Ribeiro [2, Theorem 4.19] already proved the qualitative
zero equivalence for finite alphabets by a cardinality
reduction. His Theorem 4.20 also uses the conditional
decoupling step and Pinsker. Here the conditional entropy
modulus is independent of the auxiliary size and supplies
a rational positive gap on the specific PGR source. I
checked the frozen definition, its prior proof's
[faithfulness audit](../intrinsic-vs-secret-key-gap/2026-11-28-claude-opus-5-5-proof-audit.md),
and the corresponding statements in [1–3]. Search terms
included “Gohari Anantharam bound zero intrinsic information”
and “Pauwels Gisin Renner Gohari Anantharam upper bound”.
The qualitative disproof combines the cited results. The
new inequality and frozen disproof have not been formalized here.

The less-noisy bound discussed in [1, Outlook] is compared
to a stronger Gohari–Anantharam bound. The stronger
one-auxiliary penalty is the one-way key rate
$S_{\to}(XY;J\|Z)$, in place of $I(XY;J\mid Z)$ above
([2, Lemma 4.10 and discussion]). It vanishes whenever
$Z$ dominates $J$ in the less-noisy order, by the one-way
key capacity formula. This reconciles the order asserted
there with the strict positivity of the frozen entropy
penalty on the witness. A general single-letter capacity
characterization remains open.

## References

- [1] J. Pauwels, N. Gisin, and R. Renner, “Bipartite bound
  information exists,” 2026. [arXiv:2607.25838v2](https://arxiv.org/html/2607.25838v2).
- [2] J. M. L. Ribeiro, “Challenges in information-theoretic secret-key
  agreement,” ETH Zürich thesis, 2017.
  [Thesis](https://jmlribeiro.github.io/msc-thesis-eth.pdf).
- [3] A. Gohari and V. Anantharam, “Information-theoretic key
  agreement of multiple terminals—Part I,” *IEEE Trans. Inf. Theory*,
  56(8), 3973–3996, 2010.
