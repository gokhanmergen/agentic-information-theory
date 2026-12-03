---
problem: sic-povm-zauner
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

Two external Lean developments report proofs of SIC existence in every
positive dimension. The vector statement in Yaoling Yang's release is
equivalent to the frozen proposition, and Māris Ozols's earlier development
proves the corresponding projector statement. I checked the statements
against the published definition and derived the final passage from the
arithmetic inputs to a SIC using only a trace and a Hilbert–Schmidt norm
calculation.

## Approach

The prior sparse-support attempt
[2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md)
constrains one Weyl–Heisenberg ansatz. The frozen proposition quantifies over
all dimensions and asks only for existence, so I first searched for an
unconditional construction. The recent number-theoretic route gives
idempotence before a field automorphism makes the displacement coefficients
have the required magnitudes. Orthogonality of the displacement basis then
forces the resulting idempotent to be Hermitian.

## Claims

1. **[proved]** Yang's $\mathtt{OpenQuantumProblem23.ZaunerExistence}$ is
   equivalent to $\mathtt{InfoTheory.Problems.SicPovmZauner.Statement}$.
   The dimension-one case accounts for the difference in quantified ranges.
2. **[proved]** Radchenko–Wheeler's rank-one twisted convolution identity
   [2, Theorem 7] and the unitary conjugates statement [3, Proposition 7]
   imply a cyclic Weyl–Heisenberg SIC in every dimension $d\ge4$.
   Hermiticity follows from the two identities, the trace, and
   Hilbert–Schmidt orthogonality. This deduction takes the cited arithmetic
   results as inputs.
3. **[proved]** Ozols's projector statement $\mathtt{SIC.exists\_SIC}$
   also implies the frozen vector proposition.

## Details

### 1. Comparison with the frozen statement

The pinned upstream definitions in [5] use
$\operatorname{EuclideanSpace}(\mathbb C,\operatorname{Fin}d)$.
Its squared norm is $\sum_i|v_i|^2$, so $\|v\|=1$ is equivalent
to the catalog norm condition. For each pair, both definitions take the
squared modulus of the same scalar $\sum_i\overline{v_i}w_i$.
The index types $\operatorname{Fin}(d^2)$ and
$\operatorname{Fin}(d\cdot d)$ agree after rewriting the square.
The extra case $d=1$ uses the singleton family with vector $(1)$.
There are no distinct indices in that case. The accompanying Lean bridge
imports the upstream definitions directly.

This agrees with the published formulation in [1, Sec. II].
For completeness, if $P_j=v_jv_j^*$ and $S=\sum_jP_j$,
the overlap identities give $\operatorname{tr}S=d^2$ and
$\operatorname{tr}S^2=d^2+d^2(d^2-1)/(d+1)=d^3$.
Consequently $\|S-dI\|_{\mathrm{HS}}^2=0$, so the measurement effects
$P_j/d$ sum to $I$. The Gram matrix of the $P_j$ has
diagonal one and constant off-diagonal $1/(d+1)$. Its eigenvalues are
$d$ and $d/(d+1)$, so these operators span the space of matrices.

### 2. Direct deduction from the arithmetic inputs

Fix $d\ge4$. Let $\epsilon>1$ solve
$\epsilon^2-(d-1)\epsilon+1=0$, and put
$K=\mathbb Q(\epsilon)$ and $I=\mathbb Z\epsilon+\mathbb Z$.
The discriminant lies strictly between $(d-2)^2$ and $(d-1)^2$,
so $K$ is real quadratic. Its other embedding sends $\epsilon$ to
$\epsilon^{-1}$, so the period $\epsilon^3$ is totally positive.
Multiplication by $\epsilon$ on the
basis $(\epsilon,1)$ corresponds to the matrix
$\left(\begin{smallmatrix}d-1&-1\\1&0\end{smallmatrix}\right)$ acting on
the column of basis elements. Its cube is the identity modulo $d$, so the points $(i\epsilon+j)/d\bmod I$, $0\le i,j<d$,
are distinct elements of $G_{I,\epsilon^3}$. Precisely the point
$(i,j)=(0,0)$ is zero. The basis is oriented as in [3, Sec. 3],
and its second element is $1$. Under the normalization in that
section, $F_\gamma((i\epsilon+j)/d)$ in [2, Theorem 7] is
$E_{I,\epsilon^3}((i\epsilon+j)/d)$.

Write $p,q$ for the standard shift and modulation, in the convention
of [2, Sec. 4.1]. The matrix in Theorem 7 has the form
$$
P=\frac1d\sum_{i,j=0}^{d-1}\xi_{ij}
  E_{I,\epsilon^3}\!\left(\frac{i\epsilon+j}{d}\right)q^i p^j ,
$$
where the $\xi_{ij}$ are roots of unity and $\xi_{00}=1$.
Let $a=\sqrt{\epsilon}$, $b=1/\sqrt{\epsilon}$, and
$Q=(aI_d-P)/(a+b)$. Theorem 7 gives
$(P-aI_d)(P+bI_d)=0$, hence $Q^2=Q$.
Only $q^0p^0$ has nonzero trace, so
$\operatorname{tr}P=\epsilon^{3/2}=(d-1)a-b$. Thus
$\operatorname{tr}Q=1$. Also $(a+b)^2=d+1$.

All entries of $Q$ are algebraic by [2, Theorem 1], and an
automorphism $g$ of $\overline{\mathbb Q}$ extending the nontrivial
automorphism of $K$ exists. Put $A=g(Q)$ entrywise. It remains
idempotent of trace one. By [3, Proposition 7], each nonzero-label
special value in $g(P)$ has modulus one. The phases $g(\xi_{ij})$
still have modulus one, $g(a+b)$ has modulus $\sqrt{d+1}$, and $g$
takes the primitive root defining $q$ to another primitive root.
Thus $g$ permutes the displacement basis $q^ip^j$ by a bijection
of the labels. In the expansion $A=d^{-1}\sum_u c_u D_u$ in this
basis, $c_0=1$ and $|c_u|=1/\sqrt{d+1}$ for $u\ne0$.

Now $\operatorname{tr}(D_u^*D_v)=d\,\mathbf{1}_{u=v}$, so
$$
 \|A\|_{\mathrm{HS}}^2=\frac1d\sum_u|c_u|^2
 =\frac1d\left(1+\frac{d^2-1}{d+1}\right)=1 .
$$
An idempotent of trace one has one-dimensional image and acts as the
identity on that image. In an orthonormal basis whose first vector spans
the image, it has block matrix
$\left(\begin{smallmatrix}1&w\\0&0\end{smallmatrix}\right)$.
Its squared Hilbert–Schmidt norm is $1+\|w\|^2$, so $w=0$ and
$A=\psi\psi^*$ for a unit vector $\psi$.
As $c_u=\operatorname{tr}(D_u^*A)$, the vectors $D_u\psi$ have
overlap squared $1/(d+1)$ for distinct labels. The projective
multiplication of the $D_u$ preserves the modulus when one takes
the difference of two labels. This proves the implication without
using a separate reflection identity to show Hermiticity. For
$d=2,3$, published explicit constructions are in [1, Sec. II].

The reduction is based on the existing ghost-to-live construction
[4, Theorem 1.46 and Sec. 5.6]. I compared that proof and the
algebraic assembly in [5,6] with searches for “ghost SICs Hermitian
idempotent Hilbert Schmidt norm” and “Zauner SIC Stark reciprocity
unimodular overlap”. The norm calculation is an alternative
elementary deduction. The arithmetic and the existence result
are credited to the sources.

### 3. The independent projector formulation

Any rank-one Hermitian idempotent $P$ equals $vv^*$ for a unit
vector $v$ spanning its image. For such $P=vv^*$ and $Q=ww^*$,
$\operatorname{tr}(PQ)=|\langle v,w\rangle|^2$.
Choose a unit vector for each projector in [6] and relabel the
$\operatorname{Fin}d\times\operatorname{Fin}d$ indices by
$\operatorname{Fin}(d\cdot d)$. The resulting vectors meet each
condition of the frozen statement.

## Verification

The published definitions and exact small-dimension cases were
checked in the author-deposited journal version [1]. For the
all-dimensional route, the primary versions checked were [2] v2,
[3] dated 4 October 2026, and [4] v2. I read the pinned upstream
statement and final assembly in [5] and ran
`python3 verification/check_challenge.py` at its release
commit. It confirmed that all 21 challenge declarations are copied
from the frozen Formal Conjectures source and that the 12 challenge
theorems appear once each in its comparator configuration. That check
compares source statements. The upstream release's verification
record separately reports six-kernel comparator replay and only the
three standard Lean axioms.

Under Lean 4.36.0, the bridge built and passed `leanchecker` with
the release's statement declarations and the frozen catalog module.
For this replay, the only upstream source change in a temporary
copy of `SICLean/Statement.lean` was replacing `public import Mathlib`
with `public import Mathlib.Analysis.InnerProductSpace.PiL2`.
The full upstream statement module also built from its unmodified
source.

The attempted local source rebuild of the full Yang proof was stopped
after the dependency build stalled under memory pressure. The
all-dimensional classification relies on the external verification
record together with the statement comparison. This run did not
install the class-field-theory dependency into the catalog project
or register a local solution with its default verifier.

To reproduce the statement check, use two isolated checkouts, this
repository and [5] at the pinned release. Build their statement modules,
then use the combined search path to check the bridge:

```sh
# Run from this repository. Set SIC_UPSTREAM to the absolute release checkout.
repo=$(git rev-parse --show-toplevel)
(cd "$repo/lean" && lake build InfoTheory.Problems.SicPovmZauner)
(cd "$SIC_UPSTREAM" && lake build +SICLean.Statement)
catalog_path=$(cd "$repo/lean" && lake env printenv LEAN_PATH)
upstream_path=$(cd "$SIC_UPSTREAM" && lake env printenv LEAN_PATH)
audit=$(mktemp -d)
source="$repo/attempts/sic-povm-zauner/lean"
(
  cd "$repo/lean"
  export LEAN_PATH="$audit:$catalog_path:$upstream_path"
  lean --root="$source" -o "$audit/ZaunerStatementBridge.olean" \
    "$source/ZaunerStatementBridge.lean"
  leanchecker -v ZaunerStatementBridge
)
```

An initial build can use `lake exe cache get` in each checkout for Mathlib.
To assemble the external proof, build `+SICLean.Solution` in [5] and
apply `SicPovmZaunerAudit.existence_iff.mp` to
`OpenQuantumProblem23.sicPOVMs`. The catalog's standard verifier requires
the solution and all its dependencies in its own Lake project. This
comparison uses the pinned external Lake project for its dependency
closure.

## Dead ends

The twisted convolution identity alone supplies a ghost idempotent.
It lacks control of the coefficient magnitudes in the chosen complex
embedding. Algebraicity alone also supplies no such control.
The passage above uses [3, Proposition 7] at precisely this step,
for every nonzero point on the specific lattice for dimension $d$.
The November reduction [7] has a conditional place-law hypothesis
and does not check [3]. It does not supply an independent proof of
the arithmetic input used here.

## References

- [1] J. M. Renes, R. Blume-Kohout, A. J. Scott, and C. M. Caves,
  “Symmetric informationally complete quantum measurements,”
  *J. Math. Phys.*, vol. 45, pp. 2171–2180, 2004.
  [Author-deposited journal copy](https://research-repository.griffith.edu.au/server/api/core/bitstreams/70b89b48-9286-545a-8e60-1755deb7d03a/content).
- [2] D. Radchenko and C. Wheeler, “Real quadratic fields and finite
  quantum dilogarithms I,” [arXiv:2609.21892v2](https://arxiv.org/abs/2609.21892v2).
- [3] “Stark units for real quadratic fields and reciprocity laws,”
  [manuscript dated 4 October 2026](https://www.danrad.net/papers/stark-reciprocity.pdf).
- [4] M. Appleby, S. T. Flammia, and G. S. Kopp, “A constructive
  approach to Zauner's conjecture via the Stark conjectures,”
  [arXiv:2501.03970v2](https://arxiv.org/abs/2501.03970v2).
- [5] Y. Yang, [SIC-POVMs exist in every dimension, Lean release v1.1,
  e745713](https://github.com/Hertaspace/sic-povm-lean/tree/e74571352233162adee70895903d82f8465fd054).
- [6] M. Ozols, [SIC existence in Lean, MainResults.lean](https://github.com/marozols/SIC-existence/blob/main/MainResults.lean).
- [7] M. H. Khodaiemehr, “From ghost SICs to SIC-POVMs: A Galois
  reduction of Zauner's conjecture,”
  [arXiv:2611.01524v1](https://arxiv.org/abs/2611.01524v1).
