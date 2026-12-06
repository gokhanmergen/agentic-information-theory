---
problem: regenerating-codes-exact-repair
date: 2026-12-06
attempter: sol-lean-regen-mbr
model: gpt-6
type: partial-result
status: unverified
---

# Independent audit of the universal MBR-adjacent Shannon facet

## Summary

I checked the universal converse in
[the December 5 attempt](2026-12-05-gemini-4-neon-universal-mbr-adjacent-facet.md)
against the frozen `InShannonRepairOuterBound` predicate. The stated line joins
MBR to the first interior Cascade point for every $3 \le k \le d < n$.
Elyasi–Mohajer number these two modes $\mu=1,2$, respectively. The December 5
attempt and its verification script number them from zero.

## Claims

1. **[proved]** Put $t=d-k$. Every pair in the frozen Shannon outer bound satisfies

   $$
   k(k+1+3t)\bar\alpha+
     k\left(\binom{k+1}{2}+2(k+1)t+3t^2\right)\bar\beta
     \ge 3(k+2t).
   $$

2. **[proved]** The two normalized endpoints and their joining segment give equality.
   The published Cascade construction and space sharing give exact-repair
   achievability of this segment.
3. **[proved]** At $k=4,d=8,\alpha=15/2,\beta=1$, the facet gives the file-size
   upper bound $451/18$. This is strictly smaller than the bounds from the
   cited general Mohajer–Tandon and Sasidharan et al. families at these coordinates.

## Proof audit

**Claim 1.** Restrict to $d+1$ nodes and use all other restricted nodes as the
helper set for each repair. The frozen predicate allows storage and message indexes
to coincide. Pullback along the map from labels to indexes is still submodular
because the image of an intersection is contained in the intersection of the
images. The diagonal labels in Lean are aliases of the original storage labels.
Each off-diagonal helper rank is determined by its storage rank.
The permutation average preserves the repair, reconstruction, file rank, and
storage/bandwidth constraints.

For I1, a source determines its entire outgoing fan. Diminishing returns
bounds the rank increment of the conditioning storages by conditioning on
the fan alone. Conditional subadditivity and permutation symmetry give one
copy of $e_m$ per target. For I2a and I2b, a repair conditioned on preceding
storages needs only the messages from later nodes. Compare the same sequence
of messages before and after also conditioning on the repaired node. When
processing sender $i$, the first $i$ storages determine all the preceding
conditioning variables in the second term. The resulting elementary
inequality is

$$
a_{j+1}-a_j+\sum_{j<i<k} e_i\le(d-j)\mathrm{out}_1.
$$

A prefix sum counts $\min(i,q)$ copies of $e_i$. A suffix sum counts
$\max(i-q,0)$. In I3 the known storages and the lower triangle determine
the missing storages in order. Symmetry lets the proof charge for each
outgoing fan by its joint rank.

The interior operator has nonnegative entries and a sup-norm bound
$(3t+1)/(3t+3)$. The affine map preserves nonnegativity, so its iterates
from zero converge to a nonnegative solution. The finite identity

$$
\sum_{r=2}^{K}\frac{M_r}{(r-1)r(r+1)}
  =\tfrac12\left(\sum_{r=2}^{K}w_r-(K-1)
       \frac{M_K}{(K-1)K(K+1)}\right),
\qquad M_r=\sum_{j=2}^r j(j-1)w_j,\quad K=k-2
$$

gives the conservation law on summing the recurrence in reverse order.

$$
\sum_{i=2}^{K} w_i + 2t\,w_K + (K-1)w_{K+1} = 2t.
$$

The Lean proof weights the elementary ordered-repair increments directly.
With $D_j=(j+1)u_{j+1}-ju_j$, extend the last multiplier by
$D_{K+1}=D_K$. For $1\le j<K$, the recurrence gives
$D_j+u_j-D_{j+1}-u_{j+1}=w_{j+1}\ge0$. Also $D_0=D_1$ and $u_0=u_1=u_2$.
Conservation gives $D_K+u_K-u_2=1+t w_K\ge1$, which proves all ordered
multipliers are nonnegative. For $k=3$, the weights are explicit.
Summation by parts cancels the intermediate terms, and the two tight profiles
determine the remaining coefficients. Their coefficient determinant is
$(k-1)(k+2t)/2>0$.

**Claim 2.** Elyasi–Mohajer, Theorem 1 and Corollary 1, give the raw MBR
triple $(d,1,k(2d-k+1)/2)$ at mode $1$, and at mode $2$ give
$(\binom{k}{2}+dt,d-1,k(k^2-1)/3+kdt)$. Substitution into the facet is
an equality at each triple. The sum used in the second profile is exactly
$\sum_{r=1}^{s-1}\mathrm{out}_r=d\binom{s}{2}-\binom{s+1}{3}$.
The ellipsis in the December 5 attempt after that expression can be deleted.
Space sharing the exact-repair codes and taking closure reaches the whole
segment. Lean checks the converse and the parameter equalities. Achievability
uses the published construction. [Elyasi–Mohajer, Theorem 1 and Corollary 1](https://arxiv.org/pdf/1901.00911#page=4)

**Claim 3.** This example lies between the endpoint rays since
$38/7<15/2<8$. Direct substitution in Mohajer–Tandon, Theorem 1, gives
the minimum $76/3$ at $m=4$. The functional cut-set value is $51/2$.
In Sasidharan et al., Table I uses repair-matrix regime $\mu=0$,
$\theta=1/2$, $r_1=1$, giving a gap $1/3$ and the bound $151/6$.
Their improved Mohajer–Tandon bound (43) gives $631/23$, $288/11$
and $176/7$ at $p=2,3,4$, respectively. The $p=0,1$ cases use the
storage and one-node repair bounds $30$ and $55/2$.
Thus their combined bound gives $176/7$, exceeding $451/18$ by
$11/126$. [Mohajer–Tandon, Theorem 1](https://www.ece.umn.edu/~soheil/Publications_files/ISIT-SR.pdf) · [Sasidharan et al., Table I and Theorem V.1](https://arxiv.org/pdf/1606.04467)

## Literature and novelty

- Tian's 2014 journal article, Theorem 1, gives $4\bar\alpha+6\bar\beta\ge3$
  for $(4,3,3)$. His 2015 preprint gives $5\bar\alpha+10\bar\beta\ge3$
  for $(5,4,4)$. Both are the specializations at $t=0$. Tian's other
  $(5,4,4)$ facet $15\bar\alpha+10\bar\beta\ge6$ covers the next
  segment. [Tian 2014 author copy](https://arxiv.org/pdf/1312.0914) · [Tian 2015 preprint](https://arxiv.org/pdf/1503.00011)
- Mohajer–Tandon's 2015 ISIT paper, Theorem 1 and Corollary 1, already
  establishes the first facet when $d=k$, by taking $m=k$. Tian's
  November 2026 preprint, Theorem 1 at $r=2$, gives the same supporting
  line. The 2026 preprint establishes the full exact-repair tradeoff for
  $d=k$ using conditional copies for the general converse. The individual
  ordered-repair argument here agrees with its proof of the ordered-repair
  lemma at the full node set with constant conditioning. Duursma's Theorem 1
  gives the earlier unconditional ordered-repair bound. [Duursma, Theorem 1](https://arxiv.org/pdf/1406.4852) · [Mohajer–Tandon proceedings](https://doi.org/10.1109/ISIT.2015.7282817) · [Tian 2026 v1, Theorem 1 and §4.1](https://arxiv.org/html/2611.40189v1)
- Sasidharan et al. already match the exact tradeoff for $k=3,d=n-1$
  with their repair-matrix bound and improved layered codes. Their
  Eq. (88) is $7B\le10\alpha+34\beta$ at $d=5$, agreeing with the
  universal formula. Restricting to $d+1$ nodes transfers the converse to
  $n>d$, and Cascade codes give the adjacent endpoint for these larger
  systems. [2016 journal record](https://www.inderscience.com/info/e_inarticle.php?artid=79498) · [Author copy, §VIII-A](https://arxiv.org/pdf/1606.04467)
- The Cascade paper supplies the achievable endpoints and conjectures
  optimality of its general tradeoff. The contribution of the December 5
  proof is the analytic original-variable converse for the first segment
  throughout $3<k<d$. The existing repository LP certificates already
  give the MBR-adjacent line for $(k,d)=(4,5),(4,6),(4,7),(5,6),(6,7)$.
  The symbolic coefficients reproduce those lines up to scaling. Subsequent facets and the full equality of the two
  regions remain separate questions. I searched for general low-bandwidth and
  MBR-adjacent converses using “Cascade codes MBR adjacent exact repair outer
  bound” and “regenerating codes low bandwidth d greater than k exact
  tradeoff,” and found no earlier universal formula in the sources reviewed.
  [Cascade journal record](https://doi.org/10.1109/TIT.2020.3033338)

## Dead ends

A coefficient comparison using only the $d=k$ family leaves the slopes
undetermined when $d>k$. The two raw profiles give independent equations
because their determinant stays positive as (t) varies. Using local ordered
increments also avoids asking each first difference of the ordered multipliers
to be nonnegative. The recurrence controls the multipliers themselves.

## Verification

The formal entry point is
[`universal_mbr_adjacent_facet`](../../lean/InfoTheory/PaperProofs/RegeneratingCodesMbrFacet.lean).
I replayed the original attempt's `code/verify_universal_mbr_adjacent.py`.
It passed 143 exact profile checks, 108 exact rational dual checks,
11 coefficient comparisons to prior facets, and 12 finite-field rank checks.
These are finite cross-checks. The Lean theorem ranges over all admissible
integers and any polymatroid witnessing the frozen predicate. The module
and all seven support modules passed individual Lean kernel replay. The
entry module's guard checked 265 public theorem declarations against
the three standard axioms.

## Repository attempts consulted

- `2026-12-01-codex-eight-node-converse.md`
- `2026-12-01-gemini-4-neon-n56-completion.md`
- `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md`
- `2026-12-02-codex-open-network.md`
- `2026-12-03-codex-attack-regenerating.md`
- `2026-12-03-codex-wave-regenerating.md`
- `2026-12-05-gemini-4-neon-universal-mbr-adjacent-facet.md`
- `2026-12-06-claude-opus-5-5-certificate-audit.md`
