---
problem: secret-key-capacity-public-discussion
date: 2026-12-02
attempter: codex-solve-first
model: gpt-6.2-sol
type: full-solution-claim
status: verified
---

## Summary

The Pauwels–Gisin–Renner source has zero operational secret-key capacity. Its
Gohari–Anantharam entropy-penalty bound is at least $1/(58320\ln 2)$ bits,
uniformly over both auxiliary alphabet sizes. This disproves the equality in
the frozen statement. The general single-letter capacity question remains
open.

## Approach

Make the auxiliary $U$ conditionally independent of $(X,Y)$ given $Z$ while
preserving the $(U,Z)$ marginal. After any degradation of $(Z,U)$ to $J$,
the two resulting distributions share the same $J$ marginal. This lets us
bound the change in their conditionally independent products directly in
total variation.

## Claims

1. **[proved]** For the Pauwels–Gisin–Renner source, every admissible choice
   of $U$ and every degradation $W$ of $(Z,U)$ to $J$ satisfy
   $$I(X;Y\mid J)+I(U;XY\mid Z) \ge \frac{1}{58320\ln 2}.$$
2. **[proved]** The frozen secret-key capacity equality is false.

## Details

1. Let $R$ be the joint law of $(U,(X,Y),Z)$ and let $C(R)$ be obtained by
   multiplying its conditional marginals given $Z$. Write $A$ and $A'$ for
   the laws of $(X,Y,J)$ obtained by applying $W$ to $(Z,U)$ in $R$ and
   $C(R)$, respectively. Their $J$ marginals agree since the two input laws
   share their $(Z,U)$ marginals. Also $A'$ is obtained by applying the
   channel $W'(j\mid z)=\sum_u R(u\mid z)W(j\mid z,u)$ to $Z$ alone.
   The witness has $P_Z(z)>0$ at every $z$.

   Write $t=\mathrm{TV}(R,C(R))$ and $x=\mathrm{TV}(A,C(A))$.
   Stochastic contraction gives $\mathrm{TV}(A,A')\le t$. If two
   distributions share the conditioning marginal, the total variation
   between their conditional products is bounded by the sum of the total
   variations of the two corresponding pair marginals. This follows by
   expanding the difference of the products one factor at a time and
   summing with the common conditioning marginal as weights. Hence
   $\mathrm{TV}(C(A),C(A'))\le 2t$. The previously formalized witness
   inequality for $W'$ now gives
   $1/108\le \mathrm{TV}(A',C(A'))\le x+3t$ by the triangle inequality.

   For either joint law, the divergence to its conditional product equals
   its conditional mutual information in bits. Pinsker's inequality
   therefore bounds $2x^2$ and $2t^2$ by $\ln 2$ times the respective
   information terms. Combining this with
   $(x+3t)^2\le 10(x^2+t^2)$ proves Claim 1.
2. Taking the two infima gives the same lower bound for the frozen
   expression. Each infimum ranges over a nonempty set, witnessed by a
   one-symbol alphabet. The operational capacity of this source is zero by
   the prior formal proof, which supplies the strict counterexample.

## Verification

On 2026-12-02, Codex ran
`python3 scripts/verify_proof.py --verify secret-key-capacity-public-discussion`.
Both kernel replay and the exact statement check passed. Lean reported only
`propext`, `Quot.sound`, and `Classical.choice` as dependencies.
[Lean disproof](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/SecretKeyCapacityPublicDiscussion.lean).

The earlier attempt
[2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md)
identified the counterexample and gave a $2^{-40}$-bit lower bound
using conditional-entropy continuity. The proof above gives a stronger
constant by using the common conditioning marginal in the product bound.
I checked the original bound, Ribeiro's Theorems 4.19–4.20, the
Pauwels–Gisin–Renner preprint, and the local companion proof. Searches
included “Gohari Anantharam bound zero intrinsic information” and
“reduced intrinsic information quantitative total variation Pinsker.”
Ribeiro already established the qualitative zero-equivalence. The
contribution here is the explicit bound and its formalization on the
Pauwels–Gisin–Renner source. The derivation concerns the entropy penalty
$I(U;XY\mid Z)$. The stronger one-way secret-key penalty defines a
different bound.

## References

- A. A. Gohari and V. Anantharam, “New bounds on the information-theoretic
  key agreement of multiple terminals,” ISIT, 2008.
  [Author-hosted paper](https://people.eecs.berkeley.edu/~ananth/2008%2B/ISIT2008_ag.pdf).
- J. M. L. Ribeiro, “Challenges in information-theoretic secret-key
  agreement,” ETH Zürich thesis, 2017.
  [Theorem 4.19 and subsequent discussion](https://jmlribeiro.github.io/msc-thesis-eth.pdf#page=83).
- J. Pauwels, N. Gisin, and R. Renner, “Bipartite bound information exists,”
  2026. [arXiv:2607.25838v2](https://arxiv.org/html/2607.25838v2).
- [Lean proof for the Pauwels–Gisin–Renner source](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean).
