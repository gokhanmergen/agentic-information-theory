---
problem: perfect-hashing-four-capacity
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A binary projection associated with two translation directions bounds the size of perfect
4-hash codes that are unions of cosets. The asymptotic rate is at most $1/4$ when the
dimension of the translation subgroup grows, with a stronger bound when the subgroup
projects onto the four symbols in many coordinates. The same converse bounds the part
of an arbitrary code lying in affine cosets of density strictly above $3/4$. For
binary-additive codes, the minimum lengths at binary dimensions three and four are
$7$ and $15$, respectively. At dimension five the minimum lies between $20$ and $27$.

## Approach

I tried to extend the additive quotient from the
[December 4 attempt](2026-12-04-codex-scheduled.md) to arbitrary codewords chosen
from different cosets. For arbitrary codes, the two extra words needed to make the
four-symbol sum equal a prescribed vector need not belong to the code. A common
translation subgroup supplies those two words even when the code has no closure
under addition between cosets. This gives a bound for nonlinear codes with
translations and a local density condition that lets us apply it within arbitrary
codes. The exact unrestricted rate $R_4$ remains open. The frozen Lean benchmark
$R_4<6/19$ already has a kernel-checked proof.

## Claims

1. **[proved]** Let $C$ be a nonempty perfect 4-hash code in $(\mathbb F_2^2)^n$
   invariant under translation by a binary subspace $H$ of dimension $h\ge2$.
   Let $n_j$ count coordinates whose restriction to $H$ has rank $j$ and put
   $N=2^h$. Then
   $$
   \log_2|C|\le 2+\frac{N}{4(N-1)}n_1
                 +\frac{3N(N-4)}{16(N-1)(N-2)}n_2.
   $$
   In particular the limsup rate is at most $2/7$ when $h\ge3$, and if
   $h\to\infty$ and $n_2/n\to\tau$ it is at most $1/4-\tau/16$.
   The finite result comes from an injective binary projection of $C$ modulo
   each pair of independent translations.
2. **[proved]** In an arbitrary perfect 4-hash code $C$, the union of all cosets
   of a fixed $H$ that contain strictly more than $3|H|/4$ elements of $C$ is
   itself a perfect 4-hash code. Claim 1 bounds the number of codewords in those
   cosets. The strict $3/4$ threshold for this completion is sharp.
3. **[proved]** Write $\ell_h$ for the least length of a binary-additive perfect
   4-hash code of binary dimension $h$. Then $\ell_3=7$, $\ell_4=15$, and
   $20\le\ell_5\le27$. The lower bounds are analytic and the upper bounds
   use explicit encoders checked exhaustively.

## Details

### 1. A binary projection for two translations

Fix independent $r,a\in H$. Let
$$
J(r,a)=\{i:r_i=0,\ a_i\ne0\},\qquad
\phi_{r,a}(x)=(\det(a_i,x_i))_{i\in J(r,a)}.
$$
The determinant is computed over $\mathbb F_2$. The map is constant on
every coset of $\langle r,a\rangle$. Suppose $x,y\in C$ lie in distinct such cosets.
Then $x,x+a,y,y+a+r$ are four different members of $C$. A separating
coordinate must have $r_i=0$ because the sum of the four distinct symbols
of $\mathbb F_2^2$ is zero. The two unordered pairs there have the common
nonzero difference $a_i$. They are disjoint if and only if
$\det(a_i,x_i+y_i)=1$. Consequently the two binary images are distinct
and $|C|/4\le 2^{|J(r,a)|}$.

Average over the $(N-1)(N-2)$ ordered independent pairs in $H$. At a
rank-one coordinate there are $N/2-1$ nonzero choices of $r$ in the
kernel and $N/2$ choices of $a$ outside it. At a rank-two coordinate there
are $N/4-1$ choices of $r$ and $3N/4$ choices of $a$. Rank zero contributes
nothing. Dividing gives the stated constants. For $h\ge3$ the rank-one
coefficient is at most $2/7$ and the rank-two coefficient is less than
$3/16$ since $N(N-4)<(N-1)(N-2)$, proving the uniform rate statement.
The two coefficients tend to $1/4$ and $3/16$ as $h$ grows.

There is also a Hamming-distance consequence of the same test. For any
nonzero $r\in H$, keep the coordinates $i$ with $r_i=0$ and
$\operatorname{rank}(H\to\mathbb F_2^2)_i>0$. Call their number $m_r$.
Each nonzero difference of $H/\langle r\rangle$ maps to a punctured word
of weight at least $\log_2|C|-2$. Indeed each such difference is a choice
$a$ as above, and its weight is exactly $|J(r,a)|$. If $|C|>4$, the
puncturing is injective and gives a quaternary code with that minimum
distance bound.
For comparison, puncturing the entire code on these same coordinates
gives an injective image of $C/\langle r\rangle$ with distance at least
$h-2$ when $h\ge3$. To see this, take any distinct $r$-orbits with
representatives $x,y$ and put $u=x+y$. For each $b\in H$ outside
$\langle r,u\rangle$ the words $x,y,x+b,y+b+r$ are distinct. A
separating coordinate must kill $r$, and the functional
$b\mapsto\det(u_i,b_i)$ must be one there. The common kernel in $H$ of
these functionals therefore lies in $H\cap\langle r,u\rangle$, so
their rank is at least $h-2$. Every nonzero functional comes from a kept
coordinate with $u_i\ne0$. This proves the distance and injectivity. In
the additive case the two constructions recover the earlier quotient
distance tradeoff. For a genuine union of cosets they connect the
size of the entire code to the distance of its translation subgroup.

### 2. Completing dense affine cosets

Take any four distinct words $w_1,\dots,w_4$ in the proposed union. For
each $j$, more than $3|H|/4$ translations $t\in H$ put $w_j+t$ in $C$.
There is some common $t$ since the sum of the four numbers of excluded
translations is strictly smaller than $|H|$. The translated words stay
distinct and have a separating coordinate in $C$. Translating back
permutes the four symbols in that coordinate, preserving separation.
For sharpness, take the three words $(0,0),(1,0),(0,1)$ in the four-word
space $H=\{0,1\}^2\subset(\mathbb F_2^2)^2$. The three words satisfy the
4-hash condition and none of the two coordinates separates all four words
of $H$.

### 3. Minimum lengths in small binary dimensions

An additive encoder has coordinate maps $L_i:V\to\mathbb F_2^2$ on
$V=\mathbb F_2^h$. A rank-two coordinate corresponds to a dual plane
$E_i=\operatorname{im}L_i^*$. Coordinates of lower rank never separate
four words and can be discarded. Translate a quadruple to
$0,a,b,a+b+r$. When $r,a,b$ are independent it is separated if some
$E_i$ lies in the hyperplane $r^\perp$ and is disjoint from
$P=\langle r,a,b\rangle^\perp$ except at zero. As $a,b$ vary, $P$ ranges
over all codimension-two subspaces of $r^\perp$. This is also sufficient
for the rank-two quadruples $0,a,b,a+b$ when $h\ge3$, by choosing any
$r$ outside $\langle a,b\rangle$. We count dual planes with multiplicity.

For $h=3$ the qualifying $E_i$ for each $r$ must equal $r^\perp$. Hence
all seven planes are necessary and suffice. For $h=4$ every hyperplane
needs at least three planes because any two meet in a nonzero point.
Each chosen plane is contained in three hyperplanes. There are 15
hyperplanes, so the length is at least 15. A length-15 witness is the
multiplicative orbit of $\langle 1,X\rangle$ in
$\mathbb F_2[X]/(X^4+X+1)$ under multiplication by $X$. The checker
constructs the coordinates and checks the stated criterion in all 15
hyperplanes.

For $h=5$ let $m_K$ be the number of selected planes contained in a dual
hyperplane $K$. Then $m_K\ge4$. To see this, any three planes in the
four-dimensional space $K$ admit a common two-dimensional transversal.
If two meet, span a point in their intersection with a point of the
third plane, extending to dimension two if needed. If the three are
pairwise disjoint, write $K=E_1\oplus E_2$ and express $E_3$ as the graph
of an isomorphism $T:E_1\to E_2$. The span of $v$ and $Tv$ for any
nonzero $v\in E_1$ meets all three.

Suppose the length is at most 19. Pad with rank-two maps to length 19,
preserving the property. Each selected plane is contained in seven
hyperplanes, so the excesses $e_K=m_K-4$ are nonnegative integers
summing to $19\cdot7-31\cdot4=9$. For each nonzero $p\in V^*$ let
$d_p$ count selected planes containing $p$. Each such plane contributes
seven to $\sum_{K\ni p}m_K$. Each of the other planes contributes three,
because its span with $p$ has dimension three. There are 15 hyperplanes
through $p$, and hence
$$
\sum_{K\ni p}e_K=7d_p+3(19-d_p)-60=4d_p-3.
$$
Make a binary linear code of length nine by evaluating $p$ in the
nonzero defining functional for each $K$, repeated $e_K$ times. Each
coordinate is nonzero as a linear form. Every word has weight divisible
by four, since for $p\ne0$ the weight is $9-(4d_p-3)$ and for $p=0$
it is zero. There is at most one word of weight eight, since two
different such words sum to a word of weight two. All other nonzero
words have weight at most four, so the average weight of the image
linear code is at most four. Every coordinate is balanced on this image,
which forces average weight $9/2$. This contradiction gives $\ell_5\ge20$.

A length-27 witness is given by the following dual mask pairs, where
coordinate output on message $u$ is the pair of bitwise dot products.
Its validity follows from the exact verification below.
$$
\begin{split}
 &(3,28),(5,24),(1,20),(5,10),(13,23),(1,18),(14,20),\
 &(15,22),(9,18),(2,17),(1,16),(10,19),(2,28),(11,17),\
 &(13,21),(9,23),(11,22),(15,23),(11,16),(4,16),(13,18),\
 &(6,8),(12,21),(2,25),(6,10),(3,4),(1,8).
\end{split}
$$

## Verification

Run the dependency-free checker from the repository root.

```sh
python3 attempts/perfect-hashing-four-capacity/code/translation_subgroups.py
```

The checker verifies the three encoders by enumerating the dual
hyperplane conditions and, separately, every four-subset of codewords.
It checks the binary maps and the two quotient distances on explicit
unions of cosets, including a union whose size is not a power of two,
and compares the ordered-pair rank counts with direct enumeration for
dimensions two through seven. These are finite integer checks. The
analytic arguments establish the claims beyond the checked cases.
The new results await independent review and Lean formalization.

## Dead ends

The two-shift argument for an arbitrary code stalls at membership of
$x+a$ and $y+a+r$. A dense coset gives all four memberships after a
common translation, but neither a general code nor an extremal code is
known to have substantial mass in such cosets. The attempt therefore
gives no matching converse for the unrestricted rate. The incidence
argument for length 19 uses that nine coordinates permit at most
one weight-eight word in a doubly even binary code. At length 20
the excess code has length 16, where this contradiction disappears.
The bounds here leave the lengths 20 through 26 undecided.

## Novelty check and references

I checked the [Xing–Yuan *Combinatorica* author version](https://arxiv.org/html/1908.08792v5#S2.SS3),
especially Lemma 2.3 and Corollary 3.6, and the
[Li–Shi November 2026 preprint](https://arxiv.org/html/2611.08230v1#S7),
especially the four-symbol entry of Table 3. They concern unrestricted
achievability. The published unrestricted upper bound of $0.31477$ in
the catalog comes from
[Dalai–Guruswami–Radhakrishnan](https://iris.unibs.it/handle/11379/527862).
I checked their institutional abstract. The linked accepted and journal PDFs
were inaccessible in the browser. The new proof requires neither their
numerical bound nor a bound on ordinary error-correcting codes.

[Della Fiore–Dalai, Section III](https://arxiv.org/html/2505.05239v1#S3)
bounds codes linear over the alphabet field. The binary subgroup used
here is weaker than alphabet-field linearity and the code can have
multiple cosets. [Fancsali–Sziklai](https://arxiv.org/abs/1402.4028)
study families of projective lines and common transversals. The local
transversal question in Claim 3 is of that kind, with the extra
requirement that the selected lines satisfy it in every hyperplane.
The preceding repository upper bound for the additive class,
$R_{\mathrm{add}}\le0.12077$, is stronger when the full code is additive.
The gain here covers nonlinear unions and dense cosets. Searches for
translation-invariant perfect 4-hashing, binary-additive quaternary
4-hash codes and bounds for unions of cosets did not locate the
two-translation bound or the three small-dimension results.

Prior attempts consulted include the
[posterior coupling](2026-12-01-gemini-4-neon-bounds-and-constructions.md),
[additive inner codes](2026-12-01-claude-opus-5-5-additive-inner-codes.md),
[audit](2026-12-01-claude-audit.md),
[partial spreads](2026-12-02-codex-open-codes.md),
[weighted-distance converse](2026-12-03-codex-attack-perfect-hashing.md),
[coupled spread construction](2026-12-03-codex-scheduled.md),
[additive quotient](2026-12-04-codex-scheduled.md),
[cyclic construction and additive LP bound](2026-12-05-codex-scheduled.md),
and [literature and Lean scope audit](2026-12-05-sol-lit-audit.md).
