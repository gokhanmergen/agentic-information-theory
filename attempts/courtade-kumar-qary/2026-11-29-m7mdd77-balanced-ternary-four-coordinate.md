---
problem: courtade-kumar-qary
date: 2026-11-29
attempter: m7mdd77
model: gpt-6
type: partial-result
status: unverified
---

## Claim

1. **[proved]** For three input symbols and four coordinates, coordinate
   projections up to relabeling are the unique maximizers among
   quantizers whose three outputs are equiprobable, for every
   $0<\alpha<2/3$.

## Compressed size-27 fibers

The [coordinate compression](2026-11-29-m7mdd77-ternary-three-coordinate.md)
preserves each fiber's size and increases its score. Every fiber has
size 27 in a balanced partition of the 81 inputs. It suffices to
check size-27 downsets, with strict comparison to the slab for every
other shape. If a fiber that is other than a slab compresses to a
slab, at least one compression is strict. Three disjoint slabs must
lie along the same coordinate and produce a permuted coordinate
projection.

An order ideal in four coordinates gives three nested slices
$A_0\supseteq A_1\supseteq A_2$ in the three-dimensional grid.
The verifier lists all three-dimensional slices as height matrices.
It groups slices by cardinality and chooses all nested triples with
total size 27. It checks all 242,907 resulting order ideals and
obtains 10,518 distinct profiles. The slab profile occurs precisely
for the four downsets that are slabs.

For an output $y=(b,y')$ with first coordinate $b$, let $d^a_j(y')$
count pairs of a point in $A_a$ and a choice of $j$ matching
coordinates with $y'$ in the remaining three coordinates. Then the
coefficient of $s^{4-j}\rho^j$ in $u_y=P(X\in A\mid Y=y)$ is
$$
c_j(y)=\sum_{a=0}^2 d^a_j(y')+d^b_{j-1}(y'),
\qquad s=(1-\rho)/3,\qquad \rho=1-\tfrac32\alpha.
$$
Out-of-range terms are zero and $c_0=27$. Thus the profile of a
fiber is the multiset of $(c_1,c_2,c_3,c_4)$ over all outputs.

## High noise

The coefficient of $\rho^2/2$ in a fiber score is
$\sum_y (3c_1-4\cdot27)^2/(81^2\cdot27)$. Exact enumeration
shows that the slab exceeds every other compressed profile by
at least $46/729$ in this coefficient. For $0\le\rho\le1/16$,
the four kernel factors give
$u\ge p/2$, $|u'|\le12p$, $|u''|\le61p$, and
$|u'(0)|\le8p$, where $p=1/3$. Taylor's theorem as in the
three-coordinate proof bounds the error per posterior term by
$$
\frac{4(12p\rho)^3}{6p^2}+\frac{(31p\rho^2)(20p\rho)}{2p}
<2048p\rho^3.
$$
The score gap is at least $\tfrac{23}{729}\rho^2-4096\rho^3>0$
for $0<\rho\le2^{-18}$.

## Low noise

The verifier checks that a size-27 order ideal other than a slab
has at most 152 ordered Hamming-distance-one pairs inside it.
At least $27\cdot8-152=64$ ordered pairs leave it, compared with
54 for a slab. The dimension-four union bound gives $u_y\le4\alpha$
outside the fiber. Counting exactly one channel error bounds
the entropy contribution below by
$$
\frac{64}{81\cdot2}\alpha(1-\alpha)^3\bigl(\ln(1/\alpha)-\ln4\bigr)
\ge\frac{\alpha}{3}\frac{59}{50}\bigl(\ln(1/\alpha)-\ln4\bigr)
$$
when $0<\alpha\le2^{-28}$. The slab contribution is at most
$(\alpha/3)(\ln(1/\alpha)+1+\ln2)$. The excess of the other
fiber's lower bound after division by $\alpha/3$ is at least
$$
\frac9{50}\ln(1/\alpha)-\frac{59}{50}\ln4-\ln2-1
\ge\frac{42}{25}\ln2-1>0.
$$
All fibers have the same prior, so the larger entropy contribution
means a smaller score.

## Exact middle interval

The verifier covers $[2^{-18},1-2^{-28}]$ in $\rho$ by dyadic
enclosures for quartic posteriors and their derivatives. At the
right endpoint $\alpha=\tfrac23 2^{-28}$ and the low-noise argument
overlaps. The exact run certified 161 intervals with maximum
depth 26.

Run from the repository root.

    python3 attempts/courtade-kumar-qary/code/verify_balanced_ternary_four_coordinates.py
