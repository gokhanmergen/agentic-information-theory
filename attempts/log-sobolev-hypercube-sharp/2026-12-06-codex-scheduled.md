---
problem: log-sobolev-hypercube-sharp
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Every sign of a Boolean polynomial of algebraic degree at most four has
Fourier entropy at most \(3.922\) times its total influence, uniformly in
the number of variables. The coordinate-marginal bound for the same
class is \(4.3485155\ldots\). For every algebraic degree \(d\ge3\), I
also classify the phases whose positive influences all equal
\(2^{1-d}\) and determine the sharp constant on that class. The sharp
quartic constant and the unrestricted conjecture remain open.

## Approach

I began with the frozen Lean proposition, which requires a single
constant for all Boolean functions on the uniform cube. I tried to
extend the mixed-derivative entropy argument from
[the December 3 cubic attempt](2026-12-03-codex-attack-fei.md).
The normalized Fourier energy on a pair of interacting coordinates can
be arbitrarily small relative to either coordinate's energy in the
unrestricted setting. The obstruction is documented below. An
affine support of minimum weight gives an exact pair identity. For
quartics I combine that identity with the gap in the small nonzero
weights of cubic Reed–Muller words. I also extend the top-degree
completion from [the sharp cubic attempt](2026-12-04-codex-scheduled.md)
to an arbitrary algebraic degree.

## Claims

Use the squared Walsh distribution \(Z\) of \(f=(-1)^F\), where
\(F:\mathbb F_2^n\to\mathbb F_2\) is in multilinear form. Set
\(I_i=\Pr(Z_i=1)\) and \(I=\sum_i I_i\). Entropy is in bits.

1. **[proved]** If \(\deg_{\mathbb F_2}F\le4\), then
   \(H(Z)\le(1961/500)I\). The optimal quartic constant belongs to
   \([12-(49/32)\log_2 49,\ 1961/500]\).
2. **[proved]** Let \(d\ge3\), \(\deg_{\mathbb F_2}F\le d\), and suppose
   each positive \(I_i\) equals \(p_d=2^{1-d}\). Then \(F\), up to a
   constant, is a sum on disjoint coordinate blocks \(U\) of
   \(\mathbf1_{\{A_U x_U=b_U\}}\), where \(A_U\) has rank \(d\) and every
   column is nonzero. Conversely every such sum has this influence
   property. On this class the sharp ratio is
   \[
   C_d^{\rm point} =
   \frac{H_2\!\left((1-p_d)^2,\ \underbrace{p_d^2,\ldots,p_d^2}_{2^d-1}\right)}
        {d p_d}.
   \]
   Equality in \(H(Z)\le C_d^{\rm point}I\) holds exactly for a constant
   plus point indicators on disjoint coordinate \(d\)-tuples, including
   the empty sum.

## Details

### Quartic bound

Write \(D_iF(x)=F(x)+F(x+e_i)\). Parseval on the difference of the two
restrictions in coordinate \(i\) gives \(I_i=\Pr(D_iF=1)\). Drop the
coordinates of zero influence. Denote by \(L,M,J\) the coordinates of
influence \(p=1/8\), of influence \(m=3/16\), and of influence at least
\(7/32\), respectively. These exhaust the active coordinates. Indeed,
for \(D_iF\) of degree at most three, the Kasami–Tokura low-weight
classification gives, below density \(1/4\), the nonzero densities
\(2^{-3}(2-2^{1-\ell})\) with integers \(\ell\ge1\). The two displayed
normal forms in the published abstract give the density formula.
For the xor of two disjoint \(\ell\)-fold products times the common
\((3-\ell)\)-fold product, it is
\(2^{-(3-\ell)}2\cdot2^{-\ell}(1-2^{-\ell})\).
For the xor of \(\ell\) disjoint pairs times the common bit, the xor
has bias \(2^{-\ell}\), so the density is
\((1-2^{-\ell})/4\). Both equal the formula above. Any derivative
on fewer than three bits can be padded with unused bits before
applying the classification. Lower-degree nonzero derivatives
have density at least \(1/4\) by the minimum weight argument below.

**Affine minimum supports.** A nonzero polynomial of degree \(r\)
has density at least \(2^{-r}\). For \(r>0\), choose a monomial of degree
\(r\) and fix the remaining bits \(v\). Every fiber on the \(r\) chosen
bits has odd support size, because the xor over the fiber is exactly
the top coefficient. At density \(2^{-r}\), each fiber contains a
single support point. Let \(A_j(v)\) be the coefficient of the product
of the chosen bits other than bit \(j\). This is affine in \(v\), by
the degree bound. The single support point has coordinate
\(1+A_j(v)\) in bit \(j\), by expanding its indicator. Thus the support
is an affine subspace of codimension \(r\). The case \(r=0\) is the
constant one polynomial. Applying this to \(D_iF\) for \(i\in L\) gives
an affine support \(S_i\) of codimension three on the coordinates
other than \(i\).

**Fourier mass on an interacting pair.** Join coordinates \(i,j\) when
\(D_iD_jF\ne0\) as a function. For \(i\in L\) and any neighbor \(j\),
\(S_i\) and \(S_i+e_j\) are disjoint. A translate of an affine subspace
is either equal or disjoint, and equality would make \(D_iD_jF=0\).
Let \(g_i=(f|_{x_i=0}-f|_{x_i=1})/2\), supported on \(S_i\).
Its Fourier coefficients on the remaining bits equal the coefficients
of \(f\) with the bit \(i\) included. Therefore
\[
\mathbb E_x[g_i(x)g_i(x+e_j)]
 =\sum_\omega (-1)^{\omega_j}\widehat g_i(\omega)^2=0,\qquad
 \sum_\omega\widehat g_i(\omega)^2=p.
\]
It follows that \(\Pr(Z_i=Z_j=1)=p/2=1/16\).
Put
\[
a=h_2(p),\qquad b=H_2(13/16,1/16,1/16,1/16),\qquad
c=m h_2(1/3)+(1-m)h_2(1/13).
\]
An edge within \(L\) has pair entropy \(b\). An edge from \(i\in L\)
to \(j\in M\) gives \(H(Z_i\mid Z_j)=c\), since the two conditional
inclusion probabilities of \(i\) are \(1/3\) and \(1/13\).

**Components of the graph on \(L\).** For a component \(U\) of size
\(s\ge3\), order its vertices with parents preceding children in a
rooted spanning tree. The chain rule and conditioning on parent bits
give \(H(Z_U)\le a+(s-1)(b-a)\). Because \(b\le2a\), the cost per
coordinate is at most \((2b-a)/3\). For a singleton component with a
neighbor in \(M\), \(H(Z_U\mid Z_M)\le c\). For a pair component
\(U=\{i,k\}\) with, say, \(i\) adjacent to \(j\in M\),
\[
H(Z_i,Z_k\mid Z_M)\le H(Z_i,Z_k\mid Z_j)
\le b-I(Z_i;Z_j)=b-a+c.
\]
This charges each such small component conditional on the same
\(Z_M\). The chain rule pays for \(H(Z_M)\) once.

**Small components with no neighbor in \(M\).** Let \(V\) be the union
of these singleton and pair components. A monomial containing two
coordinates yields a nonzero monomial in their mixed derivative,
because each surviving monomial has a unique preimage. In particular,
after fixing bits outside \(V\), the phase on \(V\) is a product of
phases on its components, up to an overall sign. The local phases,
up to signs, depend on the outside input only through the assignment
\(Y\) on \(J\). For each fixed outside assignment, take the squared
Fourier distribution of the restriction to \(V\). Partial Parseval
identifies the resulting mixture for uniform outside inputs with
\(Z_V\). Explicitly, for each frequency on \(V\), the sum of the
squared full-cube coefficients over outside frequencies is the
mean square of the partial coefficient over outside inputs.

A singleton component has a conditional point-mass spectrum, since a
sign on one bit is a signed character. For a pair \(\{i,k\}\), the
switch \(D_iD_kF\) depends only on \(Y\) and has probability \(2p=1/4\)
of being one. This follows from the disjoint union of \(S_i\) and
\(S_i+e_k\) in the support of the mixed derivative. When the switch
is zero both derivatives vanish, since every point of \(S_i\) or
\(S_k\) lies in the support of the switch. The pair phase is then
constant. When the switch is one the pair phase has a quadratic
term and its four squared Fourier coefficients are \(1/4\) each.
Thus the conditional entropy cost of a pair is \(1/2\), averaged
over \(Y\).

If \(s_1,s_2\) are the numbers of singleton and pair components in
\(V\), subadditivity gives \(H(Z_V)\le s_1 a+s_2 b\). The coupling via
\(Y\) also gives \(H(Z_V)\le |J|+s_2/2\). Use weight
\(\lambda=1/10\) on the second bound and \(1-\lambda\) on the first.

**Total cost.** Bound the spectral entropy by the sum of the costs of
\(M,J\), the large components, the small components with a neighbor
in \(M\) conditional on \(Z_M\), and \(H(Z_V)\). The charge
\(\lambda|J|\) goes to \(J\). The resulting upper bounds on the cost
per unit of influence are shown below. For \(J\), use that
\((h_2(t)+\lambda)/t\) decreases on \(0<t\le1\), by differentiation
on the interior and continuity at 1.

| Coordinates | Cost per unit influence |
|---|---|
| \(M\) | \(h_2(m)/m\) |
| \(J\) | \((h_2(7/32)+\lambda)/(7/32)\) |
| Component of size at least three | \((2b-a)/(3p)\) |
| Singleton with a neighbor in \(M\) | \(c/p\) |
| Pair with a neighbor in \(M\) | \((b-a+c)/(2p)\) |
| Singleton without a neighbor in \(M\) | \((1-\lambda)a/p\) |
| Pair without a neighbor in \(M\) | \(((1-\lambda)b+\lambda/2)/(2p)\) |

All seven upper bounds are strictly below \(1961/500\) by the rational
certificate. This proves the upper bound, including constant functions
for which \(H(Z)=I=0\). The degree-four monomial has spectrum
\((49/64,1/64,\ldots,1/64)\) and \(I=1/2\), yielding the lower bound.
For comparison, subadditivity across individual coordinates and
the minimum influence give \(I\,h_2(1/8)/(1/8)\), the stated baseline.

### Classification at minimum positive influence

If \(I>0\), \(F\) has degree exactly \(d\). A smaller positive degree
would give every nonzero derivative density at least \(2^{2-d}\).
Choose \(d\) pivot bits \(x_1,\ldots,x_d\) from a degree-\(d\) monomial.
As before let \(v\) be the remaining bits, and let \(A_j(v)\) be the
affine coefficient of the product of all pivot bits except \(x_j\).
For each \(i\), the derivative \(D_iF\) has odd support size on the
\(d-1\) other pivot bits, for every fixed \(v\). Its mean support size
over \(v\) is exactly one. Hence it has precisely one support point
on each fiber. The coordinates of that point are
\(x_j=1+A_j(v)\) for \(j\ne i\), by reading the coefficients in
\(D_iF\) of all but one of its pivot bits. Therefore \(F\) and
\[
G(x,v)=\prod_{j=1}^d(x_j+A_j(v))
\]
have identical derivatives in all pivot directions, so \(F=G+R(v)\).

If an outside coordinate enters some \(A_j\), its flip changes the
vector of affine shifts by a fixed nonzero vector. On every pivot
fiber, the derivative of \(G\) in that coordinate has weight two, since it is the
xor of two distinct point indicators. Adding the corresponding
derivative of \(R\) changes the weight to \(2^d-2>2\) wherever that
derivative is one. The coordinate has positive influence, so our
hypothesis requires weight two on average. Thus \(R\) is independent
of each outside coordinate entering \(G\). This gives one block
with a surjective affine map and all columns nonzero. On the other
coordinates, the influences of \(R\) equal those of \(F\), so repeat
until only a constant remains. The converse follows because any
coordinate of a block shifts its image by a nonzero vector, hence
changes the phase with probability \(2^{1-d}\).

For a block, pulling the \(d\)-bit point phase back by a surjective
affine map injects its Fourier frequencies by the transpose of the
linear part. The translation affects signs only. The point phase has
coefficient \(1-p_d\) at zero and magnitude \(p_d\) elsewhere, by
summing its character against the constant function and the single
changed point. Every block consequently contributes the same
spectral entropy \(E_d\), the numerator in \(C_d^{\rm point}\).
A block of size \(s\) has influence \(s p_d\). The entropy of the
spectral product law and the total influence both add across
blocks. In particular the deficit from \(C_d^{\rm point}I\) is
\(E_d\sum_U (|U|/d-1)\), which vanishes exactly when each block has
size \(d\). A full-rank map on \(d\) input bits pulls a point back to
one point, giving the asserted equality cases.

## Verification

From the repository root run

```sh
python3 attempts/log-sobolev-hypercube-sharp/code/quartic_fei.py
```

The scalar certificate uses rational interval bounds from the positive
atanh series for the logarithm, with a geometric tail estimate. The
same script uses integer Walsh transforms on every four-bit truth
table, 320 seeded higher-dimensional quartics on five to eight bits,
four targeted quartics, and 240 affine point blocks of codimension
three to seven. It checks the relevant spectral masses, including
the switch rate for small pair components, and checks the claimed
quartic bound using upper entropy bounds. These finite checks verify
the arithmetic and test examples of the structural argument. The
proofs above provide the arbitrary-dimensional results. They await
independent review and Lean formalization.

## Dead ends

The cubic small-mixed-derivative obstruction in
[the December 3 attempt](2026-12-03-codex-attack-fei.md) still applies
when testing an unrestricted interaction graph. Even the exact pair
mass step fails without the minimum affine support. For example take
disjoint indicators \(A,B,C\) of outside inputs with
\(\Pr(A)=\Pr(B)=p_0>0\) fixed and \(\Pr(C)=q>0\) arbitrarily small.
Set \(F=x_iA+x_jB+x_ix_jC\). Both influences are \(p_0+q/2\),
the mixed derivative is \(C\), and \(g_i\) is constant in \(x_j\)
on \(A\), zero off \(A\cup C\), and \(\mathbf1_{\{x_j=1\}}\)
on \(C\). Thus the Fourier mass containing both \(i\) and \(j\) is
\(q/4\), which tends to zero. The earlier attempt also gives edges
with arbitrarily small mutual information. A general proof via
forest conditioning would require quantitative input beyond edge
existence.

For quartics the charges on isolated minimum coordinates can exceed
the point-phase ratio \(3.4024755\ldots\), even when one conditions
on an adjacent \(3/16\)-influence coordinate. This leaves an
unclosed gap in the sharp quartic problem. In the minimum-influence
classification the proof requires \(d\ge3\). At \(d=2\), the two
point support and its complement have the same size, so flipping
the affine section's residual is invisible to the influence.

## References and novelty check

- T. Kasami and N. Tokura, “On the weight structure of Reed–Muller
  codes,” *IEEE Trans. Inf. Theory*, vol. 16, no. 6, pp. 752–759,
  1970. The two published normal forms supply the cubic low-weight
  gap used above. [Indexed published abstract](https://cir.nii.ac.jp/crid/1870302167870395904)
  · [DOI](https://doi.org/10.1109/TIT.1970.1054545).
- S. Gangopadhyay and P. Stănică, “Fourier Entropy-Influence
  Conjecture for Cryptographic Boolean Functions,” *IPSI BgD
  Trans. Adv. Res.*, vol. 12, no. 2, pp. 8–15, 2016. The
  monomial calculation already gives the lower witness. V. N.
  Potapov, “On the Fourier Entropy–Influence Conjecture for
  Boolean Plateaued Functions,” 2026, treats plateaued and
  partially bent phases. A quartic point phase has two different
  positive spectral masses. [Published issue](https://ipsitransactions.org/journals/papers/tar/2016july/fullPaper.pdf#page=11)
  · [Potapov preprint](https://arxiv.org/html/2609.21563v1).
- X. Han's published bound tracks the separate influences up to
  universal constants. S. Chakraborty et al. study low-degree
  polynomial threshold functions over the reals, with a different
  notion of degree. I also consulted the 2026 preprints on
  restrictions and approximations. [Han](https://doi.org/10.1007/s00493-024-00133-z)
  · [Chakraborty et al.](https://doi.org/10.1016/j.tcs.2016.05.006)
  · [González–MacManus–Pereyra](https://arxiv.org/abs/2606.00246)
  · [Paraashar–Saurabh](https://arxiv.org/abs/2611.06451).
- I read the previous repository attempts, including the
  [lower-record search](2026-11-30-claude-opus-5-5-fei-constant-search.md),
  [restriction obstruction](2026-12-02-codex-open-entropy.md),
  [product-measure partner bound](2026-12-02-codex-scheduled.md),
  [cubic matching bound](2026-12-03-codex-attack-fei.md),
  [regular-function bound](2026-12-03-codex-wave-log-sobolev.md),
  [sharp cubic proof](2026-12-04-codex-scheduled.md), and its
  [Lean audit](2026-12-06-sol-lean-cubic-fei-audit.md). The latter
  result also has a [companion paper](../../paper/cubic-fei-sharp/main.tex).
  Searches for “quartic Boolean phases Fourier entropy influence,”
  “Fourier entropy influence algebraic degree Reed Muller,” and
  “Fourier entropy influence affine indicators minimum influence”
  found the monomial result, related special classes, and the
  low-weight Reed–Muller theory. The improvements here are the
  numerical constant for all quartics and the disjoint-block
  classification over every degree at the minimum-influence threshold.
