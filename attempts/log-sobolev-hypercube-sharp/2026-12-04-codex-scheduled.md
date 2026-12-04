---
problem: log-sobolev-hypercube-sharp
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The sharp Fourier entropy–influence constant for signs of Boolean polynomials of
algebraic degree at most three is
$16/3-(3/4)\log_2 9=2.955889582\ldots$. Equality for a nonconstant function
holds precisely for products of signs of point indicators on disjoint
coordinate triples, up to an overall sign and unused coordinates. This closes
the gap between the cubic monomial example and the previous upper bound of
3.181. The unrestricted conjecture remains open.

## Approach

The [previous cubic bound](2026-12-03-codex-attack-fei.md) uses a matching
among coordinates with influence one quarter. I tried to extend that argument
to unrestricted degree by keeping edges with sufficiently frequent mixed
derivatives. The unmatched coordinates can still interact, so their joint
Fourier law need not have the conditional point-mass representation needed by
the argument. For cubics, a derivative with support fraction one quarter is
an affine codimension-two indicator. This forces connected groups of these
coordinates to have either a single shared affine switch or a three-variable
point-indicator representation. Combining a conditional entropy bound with
marginal entropy bounds gives the optimal constant.

## Claims

Work on the uniform cube with $f=(-1)^F$ for a multilinear polynomial
$F:\mathbb F_2^n\to\mathbb F_2$ of degree at most three. Let $Z$ have the
squared Walsh spectrum of $f$, let $I_i=\Pr(Z_i=1)$, and write
$I=\sum_i I_i$. All entropies are in bits. Put
$$
a=\frac{H_2(9/16,1/16,1/16,1/16,1/16,1/16,1/16,1/16)}{3},
\qquad C_3=4a=\frac{16}{3}-\frac34\log_2 9.
$$

1. **[proved]** $H(Z)\le C_3 I$. The constant is sharp. Equality holds
   exactly when, for a family of disjoint coordinate triples $U$, the
   polynomial is $F(x)=c+\sum_U \mathbf1_{\{x_U=b_U\}}$, with a fixed
   bit $c$ and points $b_U\in\mathbb F_2^3$. The empty family covers the
   constant functions.
2. **[proved]** Let $L=\{i:I_i=1/4\}$ and $J=\{i:I_i\ge3/8\}$.
   Join $i,j\in L$ if the mixed Boolean derivative $D_iD_jF$ is
   nonzero as a function. Let $B$ be the number of coordinates of $L$
   outside three-vertex components with a cubic monomial on the three
   vertices. Then the following deficit bound holds.
   $$
   C_3 I-H(Z)\ \ge\ \frac{B}{200}+\frac{1}{100}\sum_{j\in J} I_j .
   $$

## Details

**The derivative structure.** Write $D_iF(x)=F(x)+F(x+e_i)$ in
$\mathbb F_2$. Parseval on the two restrictions at coordinate $i$ gives
$I_i=\Pr(D_iF=1)$. For a quadratic polynomial $Q$ on $r$ bits let
$K$ be the radical of its alternating polar form
$B_Q(x,u)=Q(x+u)+Q(x)+Q(u)+Q(0)$. Squaring the bias and averaging over
the difference $u$ gives
$$
\big(\mathbb E(-1)^Q\big)^2
  =2^{-r}\sum_{u\in K}(-1)^{Q(u)+Q(0)}.
$$
The exponent on $K$ is linear. If the polar form has rank $d$, the
squared bias is therefore either zero or $2^{-d}$, and the rank is even
by elimination of nondegenerate alternating pairs. Applying the same
identity to $Q$ plus a linear phase shows that the squared Walsh
spectrum of a quadratic sign has $2^d$ nonzero weights, each $2^{-d}$.
In particular, applying the bias identity to $D_iF$ shows that every
positive $I_i$ is either $1/4$ or at least $3/8$. Discard coordinates
with zero influence, on which $F$ is constant when the other bits are
fixed.

For $i\in L$, the derivative has bias $1/2$ and polar rank two.
Linear coordinates for the polar form give a single product term $uv$
plus an affine term. The affine term vanishes along the radical in its
linear part by the nonzero bias. Thus the derivative is a function of
two independent linear forms. Exactly one of their four assignments
gives value one. Equivalently, $D_iF$ is a point indicator under a
surjective affine map to $\mathbb F_2^2$.

**Fourier laws after restriction.** Let $Y$ be uniform on the input
coordinates $J$. For fixed $Y=y$, sample $W$ from the squared spectrum
of the restriction to $L$. Partial Parseval gives
$W\stackrel{d}=Z_L$. For each frequency on $L$, the square of the
partial Fourier coefficient averaged over $y$ equals the sum of the
original squared coefficients with that frequency on $L$.
At fixed $y$, the restriction factors as a product of signs on the
connected components of the graph on $L$, up to a global sign. Indeed,
a monomial containing two low-influence coordinates contributes a
nonzero monomial to their mixed derivative, so it cannot meet two
components. Thus the component restrictions determine the corresponding
marginal laws of $W$.

**Components containing a cubic monomial on three low-influence bits.**
Choose such a triple and write its bits as $p_1,p_2,p_3$ and all other
bits as $v$. Uniquely expand
$$
F=p_1p_2p_3+\sum_{i=1}^3 A_i(v)\prod_{j\ne i}p_j
                  +\sum_{i=1}^3 B_i(v)p_i+D(v).
$$
Each $A_i$ is affine. For every fixed $v$, the derivative in $p_i$
has support size one or three on the other two pivot bits, since the
coefficient of their product is one. Its average support fraction is
$1/4$, so every such support has size one. This forces
$B_i=A_j A_k$ when $\{i,j,k\}=\{1,2,3\}$. Hence
$$
F=\prod_{i=1}^3 (p_i+A_i(v))+R(v).
$$
Let $U$ consist of the three pivot bits and every other coordinate of
$L$ that enters some $A_i$. For any such additional bit, flipping it
changes the triple of affine shifts by a fixed nonzero vector.
The derivative of the product in that direction switches on exactly
two of the eight pivot assignments for each fixed $v$. The derivative
of $R$ toggles that count from two to six when it is one. The
influence is $1/4$, so the derivative of $R$ is everywhere zero in
that direction. Consequently $R$ is independent of $U$, and the
product involves no coordinates of $L$ outside $U$. Every additional
bit in $U$ is adjacent to pivot bits via a monomial with two pivots.
Thus $U$ is the whole component.

With $Y$ fixed, the map from $x_U$ to the three shifted pivot bits is
affine and surjective. Pulling a sign function back by such a map
injects its Fourier frequencies by the transpose of the linear map.
The affine translation changes only signs of coefficients. Here the
linear map is fixed across $y$, so the squared spectrum on $U$ is the
same at every $y$. It is an injective relabeling of the cubic
point-indicator sign spectrum, with weights $9/16$ at zero and $1/16$
at each of the seven nonzero images. Thus
$H(W_U)=H(W_U\mid Y)=3a$.

**Other components with at least two vertices.** In such a component,
there is no cubic monomial on three coordinates of $L$. At a vertex
$i$, each neighbor $j$ shifts the affine map for the indicator
$D_iF$ by a nonzero vector $v_j\in\mathbb F_2^2$. A zero shift is
equivalent to a zero mixed derivative. If two neighbors shifted it by
distinct nonzero vectors, the four translates by their span would
cover $\mathbb F_2^2$ once. The sum of the four indicator values would
be one everywhere, giving $D_iD_jD_kF=1$ and a monomial on the three
low-influence bits. Thus all incident mixed derivatives at a vertex
are identical. By connectivity the mixed derivative is the same affine
bit $M$ along every edge of this component. It depends only on $Y$,
since any low-influence bit in the linear part would give a cubic
monomial on three low-influence bits in the component. Moreover $M$
is nonconstant. The first difference of a point indicator along a
nonzero direction in $\mathbb F_2^2$ is the indicator of the two
points on an affine line.

Whenever $M(y)=0$, every derivative in the component is zero. A
point of the support of $D_iF$ always belongs to the support of its
difference along a neighbor's nonzero shift. At $M(y)=1$, the
restriction on the component is quadratic, with coefficient one
on every graph edge and zero on other pairs. Therefore for a component
of size $s$ the conditional spectral law is a point mass at zero half
the time and a quadratic sign spectrum of entropy at most $s$ the
other half. At $s=3$ the latter entropy is at most two by even polar
rank. At $s=2$ the single edge has rank two, so the latter law is
uniform on four frequencies. For $s=3$, the probability of any
nonzero frequency collectively is at most $1/2$, so the marginal
entropy is at most $1+(\log_2 7)/2$. For general $s$ the entropy of
the mixture is at most $1+s/2$ by including the switch bit.

**Isolated vertices and the entropy budget.** An isolated vertex
of $L$ has a restriction affine in that vertex alone. Its conditional
spectrum is a point mass, while its marginal is Bernoulli $1/4$.
Write $h$ for binary entropy and set $\lambda=3/20$.
Shannon subadditivity gives $H(Z_L)\le\sum_U H(W_U)$ over components.
Also $H(Z_L)\le |J|+\sum_U H(W_U\mid Y)$, by introducing $Y$
and applying conditional subadditivity. Taking the convex combination
with weight $\lambda$ on the second bound assigns each component the
cost
$$
T_U=(1-\lambda)H(W_U)+\lambda H(W_U\mid Y)
$$
and adds $\lambda |J|$ to the bound. The estimates above give the
following component bounds.

| Component type | Upper bound on $T_U$ |
|---|---|
| Contains a cubic monomial on three bits of $L$ | $3a$ |
| Isolated vertex | $(1-\lambda)h(1/4)$ |
| Two vertices | $(1-\lambda)H_2(5/8,1/8,1/8,1/8)+\lambda$ |
| Three vertices, no such cubic monomial | $(1-\lambda)(1+(\log_2 7)/2)+\lambda$ |
| $s\ge4$ vertices, no such cubic monomial | $1-\lambda+s/2$ |

Every entry is at most $as$, and is at most $(a-1/200)s$
except for a size-three component in the first row. The scalar
comparisons are certified below. For the first row at $s\ge4$, use
$3/s\le3/4$. For the last row, use $s\ge4$ to compare per vertex.
To bound the high-influence coordinates, use that $h(t)/t$ decreases
on $(0,1]$, as follows by differentiation with derivative
$\log_2(1-t)/t^2$ in the interior. Together with $|J|\le (8/3)\sum_{j\in J}I_j$,
this yields
$$
H(Z_J)+\lambda |J|
\le \frac{h(3/8)+\lambda}{3/8}\sum_{j\in J}I_j
\le (4a-1/100)\sum_{j\in J}I_j .
$$
Now $H(Z)\le H(Z_J)+H(Z_L)$, and the component estimates prove
Claim 2 and the upper bound in Claim 1.

**Equality.** An equality case has $J=\varnothing$ and $B=0$.
Each nontrivial component is then a cubic point indicator on its three
pivot bits with fixed shifts and no dependence on other components.
Conversely, each such factor has entropy $3a$ and influence $3/4$.
Both quantities add on disjoint products, since the squared spectra
form a product law. The overall sign and unused coordinates leave the
two quantities unchanged. This proves Claim 1.

## Verification

The analytic proof uses the uniform input and entropy convention in
`InfoTheory.Problems.LogSobolevHypercubeSharp`. Run the certificate
from the repository root.

```sh
python3 attempts/log-sobolev-hypercube-sharp/code/cubic_sharp.py
```

The certificate bounds all logarithms by rational intervals. It checks
the scalar inequalities used in Claim 2, enumerates cubic truth tables
through four variables, and checks larger explicit instances and seeded
cases. It tests the component laws directly by fixing the high-influence
bits and recomputing the integer Walsh spectra. All 33,564 finite checks
passed. The proof for arbitrary dimension is above.

## Dead ends

Replacing the graph of nonvanishing mixed derivatives by a graph of
large mixed derivatives fails to give a conditional decomposition in
general. For example, adding $x_ix_j\prod_{\ell=1}^m y_\ell$, with
fresh bits $y_\ell$, to a function with $D_iD_jF=0$ introduces an
interaction between $i$ and $j$ at any screening threshold above
$2^{-m}$. When all fresh bits are one, the restriction to $i,j$ has
a quadratic phase, so its squared Fourier law is uniform on four
frequencies. This is the small mixed-derivative obstruction in
[the previous cubic attempt](2026-12-03-codex-attack-fei.md). The sharper
argument above uses a rank-two derivative representation and exact
switch sharing. Outside the cubic class a minimum positive influence
can tend to zero, and a derivative with small support need not be an
affine plane. No unrestricted FEI implication follows.

## References and novelty check

- S. Gangopadhyay and P. Stănică, “Fourier Entropy-Influence Conjecture
  for Cryptographic Boolean Functions,” *IPSI BgD Trans. Adv. Res.*,
  2016, Sec. 2 and Theorem 3. The published monomial result gives the
  Fourier spectrum of each extremizing factor and the sharp constant
  across monomials of unbounded degree. [Published issue, pages 10–11](https://ipsitransactions.org/journals/papers/tar/2016july/fullPaper.pdf#page=11)
- V. N. Potapov, “On the Fourier Entropy–Influence Conjecture for
  Boolean Plateaued Functions,” Sep. 2026, Secs. 2–3. Its hypotheses
  concern the flatness of the nonzero spectrum or the partially bent
  property. M. J. González, P. MacManus and M. C. Pereyra, “Further
  evidence towards the Fourier Entropy-Influence conjecture,” 2026,
  studies bounds from restriction and function complexity.
  [Potapov v1](https://arxiv.org/html/2609.21563v1),
  [González–MacManus–Pereyra v2](https://arxiv.org/html/2606.00246v2)
- I searched “Fourier entropy influence cubic Boolean polynomial sharp
  monomial,” “Fourier entropy degree at most three Boolean influence,”
  and “Fourier entropy influence cubic Reed Muller rank derivatives.”
  The sources found included the exact monomial calculation and
  plateaued bounds. I found no sharp inequality or equality
  classification for the whole cubic class.
- Earlier attempts read.
  [Bound of 3.181 for cubics](2026-12-03-codex-attack-fei.md),
  [Small-cube enumeration and lower records](2026-11-30-claude-opus-5-5-fei-constant-search.md),
  [One-coordinate restriction obstruction](2026-12-02-codex-open-entropy.md),
  [Product-measure partner entropy](2026-12-02-codex-scheduled.md),
  [Regular functions and threshold bounds](2026-12-03-codex-wave-log-sobolev.md)

The proof is unrefereed and has no Lean formalization.
