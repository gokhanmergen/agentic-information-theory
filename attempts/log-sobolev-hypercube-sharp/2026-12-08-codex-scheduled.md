---
problem: log-sobolev-hypercube-sharp
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The sign of every Boolean polynomial of algebraic degree at most four satisfies
the Fourier entropy–influence inequality with constant $3.795$, improving the
previous $3.922$ bound. The proof classifies the active restrictions of the
minimum-influence components and uses entropic uncertainty to bound the cost
of conditioning on physical inputs. The sharp quartic constant remains open.

## Approach

I first tried to obtain a uniform entropy deficit from interacting Fourier
coordinates for the unrestricted frozen statement. The examples in the
[December 3 attempt](2026-12-03-codex-attack-fei.md) show why this strategy
needs more information about the derivatives. The unrestricted statement asks
for one constant over all dimensions and Boolean functions. I used the
affine supports available for minimum-weight Reed–Muller derivatives, then
looked for a sharp bound on the quartic class.

## Claims

Let $F:\mathbb F_2^n\to\mathbb F_2$ be given in algebraic normal form. Write
$f=(-1)^F$, $Z$ for the squared Walsh sample, $I_i=\Pr(Z_i=1)$, and $I=\sum_i I_i$.
All entropies are in bits.

1. **[proved]** If $\deg F\le4$, then $H(Z)\le(759/200)I$. If every
   influence is strictly below $1/4$, then $H(Z)\le(3753/1000)I$. The
   quartic optimum lies in $[12-(49/32)\log_2 49,\ 759/200]$.
2. **[proved]** For $d\ge3$ and $\deg F\le d$, form the graph on
   coordinates of influence $p=2^{1-d}$ by joining pairs with nonzero
   mixed derivative. For each component $U$, there is a common rank
   $r\le d-1$. Under uniform fixing of inputs outside $U$, the
   component is active with probability $2^r p$. If it is active,
   every coordinate of its restriction has influence $2^{-r}$.
   At rank zero the component is a singleton. At rank one each active
   restriction has the same quadratic part. At rank $r\ge2$, every active
   restriction is, up to a constant, the indicator of a fiber of an
   affine map onto $\mathbb F_2^{r+1}$, with the same linear part up to
   a change of output basis.
3. **[proved]** Partition the cube into coordinates $L,M,J$. Let $(W_L,W_M,Y_J)$
   have the squared-amplitude law from applying the Walsh transform to
   $L,M$ and retaining physical coordinates on $J$. Then
   $$
   I(W_L;Y_J\mid W_M)\le H(Z_J\mid Z_L,Z_M).
   $$
   The inequality holds for any normalized real amplitude vector and can
   be tight for Boolean signs.

## Details

### Affine derivative supports and component ranks (Claim 2)

Write $D_iF(x)=F(x)+F(x+e_i)$. The half-difference of the two sign
restrictions in coordinate $i$ has Fourier coefficients
$\widehat f(S\cup\{i\})$ on the remaining bits. Its square is the indicator
of $D_iF=1$, so Parseval gives $I_i=\Pr(D_iF=1)$.

A nonzero degree-$r$ polynomial has density at least $2^{-r}$.
Pivot on a degree-$r$ monomial and fix every other bit. Each pivot fiber
has odd support size because the coefficient of the full monomial is
one. At equality, each fiber contains one support point. For pivot
coordinate $j$, the coefficient of the product of the other pivots is
affine in the fixed bits. In the indicator of a single point, that
coefficient equals one plus the point's $j$th coordinate. Thus the
support is an affine subspace of codimension $r$. The degree-zero
nonzero case has full support.

Consequently each derivative of density $p$ has support
$S_i=\{x:A_i x=b_i\}$ for some rank-$(d-1)$ linear map $A_i$ on the
full cube, with $A_i e_i=0$. A mixed derivative $D_jD_iF$ is zero
identically exactly when $A_i e_j=0$. If $A_i e_j\ne0$, the support of
$D_jD_iF$ is $S_i\cup(S_i+e_j)$, a disjoint union. The same support
equals $S_j\cup(S_j+e_i)$ if $j$ also has minimum positive influence.

Fix outside $U$ and put $r_i=\operatorname{rank}(A_i|_U)$. The
restricted support of $D_iF$ is empty or an affine subspace of
codimension $r_i$ in the component. Along an edge $ij$, the projections
of $S_i$ and $S_j$ onto outside $U$ are equal, by projecting the two
descriptions of the mixed support. Thus all vertices activate on the same
outside assignments. The activation probability is $2^{r_i}p$, so the
rank is the same $r$ throughout the component. Fixing outside $U$
preserves the graph when the component is active. Indeed the two
translates within $U$ are still disjoint and nonempty on each edge,
and a zero mixed derivative remains zero. A restriction is constant
when the component is inactive. When it is active, its algebraic
degree is at most $r+1$, since an affine support of codimension $r$
has an indicator of degree at most $r$, and each nonconstant monomial
can be detected by differentiation. In particular, for $r=1$ the
coefficients of the quadratic terms are precisely the edges.

For $r\ge2$, the minimum-influence classification in the
[December 6 attempt](2026-12-06-codex-scheduled.md#classification-at-minimum-positive-influence)
applies to the active restriction with degree parameter $r+1$.
It gives one affine point block because the graph is connected.
One can see the completion directly by pivoting on $r+1$ bits of a
top monomial. For each pivot derivative the support on the remaining
pivot bits has odd size in every fiber and size one on average.
Its point coordinates are read from the coefficients missing one
pivot bit. These are the affine shifts of the completed product.
The completed product and the phase have the same pivot derivatives,
so their difference is a polynomial on the outside bits. Flipping an
outside bit appearing in a shift changes the point in each pivot fiber.
The completed product's derivative then has support of size two on
the pivot fiber, and the residual derivative would complement that size
to $2^{r+1}-2>2$ wherever it is one. The influence constraint therefore
makes the residual independent of every such bit. The interaction
graph on the completed block is connected, and the residual has no
edges into it. This proves the single-block assertion.

For a block map $A$ on $U$, the tangent space of the support of $D_iF$
is $A^{-1}(\operatorname{span}(Ae_i))$. The intersection of these tangent
spaces is $\ker A$, because the columns span a space of dimension
$r+1\ge3$. The tangent spaces of the restricted derivatives depend
only on $A_i|_U$ and hence are fixed across all active assignments.
This proves the claim about the linear part. Under the affine
pullback the squared Fourier law of the point phase is unchanged up
to the fixed embedding of the row space. Its zero weight is
$(1-2^{-r})^2$ and its $2^{r+1}-1$ other weights are all $2^{-2r}$.
This follows by subtracting twice the point indicator from the
constant sign and taking Walsh coefficients.

### Conditioning on a physical block (Claim 3)

Start with the unit vector of amplitudes $2^{-n/2}f(x)$, or any unit
vector, and use unitary Walsh transforms on the indicated blocks.
Partial Parseval gives $(W_L,W_M)\stackrel d=(Z_L,Z_M)$. For each
positive-mass pair $z_L,z_M$, normalize the remaining amplitude
vector on $J$. The conditional law of $Y_J$ is its squared coordinate
law and that of $Z_J$ is its squared Walsh law. The Maassen–Uffink
entropic uncertainty inequality gives
$$
H(Y_J\mid W_L,W_M)+H(Z_J\mid Z_L,Z_M)\ge |J|.
$$
Indeed the two unitary bases have overlap magnitude
$2^{-|J|/2}$. Subtract the first conditional entropy from
$H(Y_J\mid W_M)\le |J|$ to obtain Claim 3. For $f(x,y)=(-1)^{xy}$,
$L=\{x\}$, $M=\varnothing$, and $J=\{y\}$, the mixed law has
$W_L=Y_J$ uniform and the full spectrum is uniform on four points.
Both sides of Claim 3 equal one.

### Entropy budget for quartics (Claim 1)

Set $p=1/8$ and partition the active coordinates as
$$
L=\{i:I_i=p\},\qquad M=\{i:p<I_i<1/4\},\qquad J=\{i:I_i\ge1/4\}.
$$
Zero-influence coordinates can be dropped. The Kasami–Tokura
low-weight classification for degree at most three gives
$I_j\ge3/16$ on $M$: below $1/4$ the nonzero weights have the form
$2^{-3}(2-2^{1-\ell})$ for positive integers $\ell$. Lower-degree
derivatives have minimum density at least $1/4$. Denote binary
entropy by $h$ and write $a=h(p)$ and
$b=H(13/16,1/16,1/16,1/16)$.

For each component $U$ of $L$, use upper bounds $A_U$ for
$H(Z_U\mid Z_M)$ and $B_U$ for $H(W_U\mid W_M,Y_J)$. Given any
admissible $A_U$ we may take $B_U=A_U$ by partial Parseval and
conditioning. By Claim 3 the total bound, at $\lambda=169/1000$, is
$$
H(Z)\le \sum_{j\in M}h(I_j)+(1+\lambda)\sum_{j\in J}h(I_j)
       +\sum_U\bigl((1-\lambda)A_U+\lambda B_U\bigr).
\tag{1}
$$
To see this, bound $H(Z_L\mid Z_M)$ first by $\sum_U A_U$. The mixed
bound is $\sum_U B_U+H(Z_J\mid Z_L,Z_M)$, by the mutual information
identity and Claim 3. Interpolate before adding
$H(Z_M)+H(Z_J\mid Z_L,Z_M)$ and then apply subadditivity.
The function $h(t)/t$ decreases on $(0,1]$, since its derivative is
$\log_2(1-t)/t^2$ in the interior. Therefore the first two costs in
(1) per unit influence are at most $h(3/16)/(3/16)$ and
$(1+\lambda)h(1/4)/(1/4)$.

**Predicting a minimum bit from medium bits.** Suppose $i\in L$ and
$k$ coordinates of $M$ give independent columns of $A_i$. Conditioned
on $Z_i=1$, their Fourier bits are uniform on $\mathbb F_2^k$.
To prove this, use the Fourier transform of the sign half-difference
supported on $S_i$: translating a frequency by $A_i^*u$ multiplies
that coefficient by the common sign $(-1)^{u\cdot b_i}$. The conditional
squared spectrum is invariant under these translations. Independence
of the chosen columns makes their projection of the translation
space surjective. Thus the count $K$ of ones in these bits is
$\operatorname{Bin}(k,1/2)$ when $Z_i=1$, and
$\mathbb E[K\mathbf1_{\{Z_i=0\}}]\le k(1/4-p/2)$ by the coordinate
marginals. For $k=1,2,3$, use the Bernoulli reference probability
$q_j=1-u_k v_k^j$ given $K=j$, with
$$
(u_1,v_1)=(11/12,9/11),\qquad
(u_2,v_2)=(379/400,337/400),\qquad
(u_3,v_3)=(969/1000,108/125).
$$
The conditional cross-entropy bound proves $H(Z_i\mid Z_M)\le c_k$, where
$$
c_k=(1-p)\log_2(1/u_k)+k(1/4-p/2)\log_2(1/v_k)
 +p\,2^{-k}\sum_{j=0}^k\binom kj\log_2\frac1{1-u_kv_k^j}.
\tag{2}
$$
Write $c_0=a$ for the marginal bound. Similarly, on a pair of
interacting minimum bits, the inclusion probability of the other
bit given one included is $1/2$, so the joint entropy is $b$.

**Singletons.** If $U=\{i\}$, write $t=\operatorname{rank}(A_i|_M)$.
Given $Y_J$, the derivative on the remaining bits is zero or has
density $2^{-t}$. There are no other $L$ bits in the derivative,
by the graph definition. Conditional on $Y_J$, the entire Walsh law of
the remaining bits is the law of the restricted sign. This follows
by normalizing the slice, which has squared norm $2^{-|J|}$. Thus
the marginal of $W_i$ is zero or Bernoulli $2^{-t}$, with the latter
case occurring with probability $2^t p$. For $t=0,1,2$, take
$A_U=c_t$ and $B_U=2^t p\,h(2^{-t})$. For $t=3$ take both bounds
equal to $c_3$.

**Pairs.** Suppose $U=\{i,j\}$. The projections of their derivative
supports onto $J$ coincide, by the disjoint mixed-support union.
Thus both ranks on $U\cup M$ equal the same $t\in\{1,2,3\}$,
by their equal activation probabilities on $Y_J$. If there is no
medium neighbor, $t=1$. In that case take $A_U=b$ and $B_U=1/2$,
since the pair is active with probability $1/4$ and the active
two-bit quadratic has a uniform spectrum. If there is a medium
neighbor and $t\le2$, the chain rule with the incident endpoint
first gives $A_U=b-a+c_1$. On an active $Y_J$ slice each endpoint
has inclusion probability $2^{-t}$, and their joint inclusion
probability is $2^{-t-1}$ by the same affine frequency
translation argument within the slice. The conditional pair entropy
averaged over $Y_J$ equals $1/2$ at $t=1$ and
$H(5/8,1/8,1/8,1/8)/2$ at $t=2$. Use the latter upper bound for
$B_U$ in either case. If $t=3$, each endpoint has at least two
independent medium columns, since its other column inside $U$ spans
at most one dimension. Take both bounds equal to $b-a+c_2$.

**Larger components.** For a component of rank two, Claim 2 gives
the marginal law by mixing its point phase with the zero-frequency
mass in equal proportions. The entropy is
$H(25/32,1/32,\ldots,1/32)$ with seven small weights, and $|U|\ge3$.
For rank three the component is always active and has entropy
$H(49/64,1/64,\ldots,1/64)$ with fifteen small weights, and $|U|\ge4$.
These are valid bounds for both $A_U$ and $B_U$. In both cases the
marginal law of $Z_U$ follows by partial Parseval, averaging
restricted laws over all fixed bits outside $U$.

A rank-one component of size $s\ge4$ is off three quarters of the
time and has at most $s$ bits of entropy on each active fixing.
Including the switch gives the bound $h(1/4)+s/4$. For three vertices
the nonzero quadratic part has polar rank two. On each active fixing
the law is uniform on a coset of the same two-dimensional row
space. For verification of this fact, squaring a Walsh coefficient
of a quadratic sign and summing over two inputs reduces to averaging
the character of their difference on the radical of the polar form.
The quadratic exponent is linear on the radical, so the squared
coefficient is $2^{-2}$ on a coset of the row space and zero elsewhere.
The marginal is therefore a point mass at zero of weight $3/4$ plus
an active mixture of the two cosets of total weight $1/4$. If $u$ is
the fraction of the active spectrum in the coset omitting zero, the
eight weights are
$$
3/4+(1-u)/16,\quad (1-u)/16\ \text{(three times)},\quad
u/16\ \text{(four times)}.
$$
Its entropy is bounded by the cross-entropy against the reference at
$u=23/32$. The cross-entropy is affine in $u$, so its larger endpoint
bounds it throughout $[0,1]$. Use this bound for both $A_U,B_U$.

The certificate below verifies each component charge per unit
$p|U|$ and both remaining coordinate charges in (1) are below
$759/200$. If $J$ is empty, use $\lambda=0$. A singleton then has
$t=3$, a pair has $t=3$, and there are no $J$ charges. The corresponding
comparisons give $3753/1000$. The quartic point phase on four
coordinates has $I=1/2$ and spectral masses $49/64$ and $1/64$ fifteen
times. It yields the stated lower endpoint.

## Verification

Run from the repository root.

```sh
python3 attempts/log-sobolev-hypercube-sharp/code/quartic_component_fei.py
```

The checker uses integer Walsh transforms and rational interval
bounds on logarithms with the positive atanh series and a geometric
tail. It passed 21 scalar comparisons, all 65,536 four-bit truth
tables, and 411 larger or targeted quartics, including 22,264
checks of the activation, marginal spectrum, rank, and probe
identities. The component and entropy inequalities above are
analytic. The catalog, frozen statement lock, and site build passed.
The argument awaits independent review and Lean formalization.

## Dead ends

For the unrestricted conjecture, nonzero mixed derivatives can
have arbitrarily small pairwise Fourier information even at
order-one individual influences. Also, the one-step restriction
cost can be logarithmically larger than the removed influence.
These obstructions are documented in the
[December 3 attempt](2026-12-03-codex-attack-fei.md) and
[the single-restriction attempt](2026-12-02-codex-open-entropy.md).

For quartics the resulting estimate still gives a charge above the
point-phase constant, even for minimum-influence singletons with
three independent medium directions and no high directions.
For example, with seven independent bits,
$F=xabc+(a+b+c)def$ has such a singleton $x$, with
$I_a=I_b=I_c=7/32$. Thus that row cannot be omitted by declaring
the local type infeasible. The argument does not determine how much
the entropy of the medium coordinates must fall when many such
singletons are present.

## References and novelty check

- T. Kasami and N. Tokura, “On the weight structure of Reed–Muller
  codes,” *IEEE Trans. Inf. Theory*, 16(6):752–759, 1970. The published
  abstract describes the two low-weight normal forms used here.
  I cross-checked the weight consequence in Gopalan, Klivans and
  Zuckerman, *The List-Decoding Size of Reed–Muller Codes*, §4.3.
  [Published article](https://doi.org/10.1109/TIT.1970.1054545)
  · [Author-hosted paper](https://www.cs.utexas.edu/~klivans/rm.pdf)
- H. Maassen and J. B. M. Uffink, “Generalized entropic uncertainty
  relations,” *Phys. Rev. Lett.*, 60(12):1103–1106, 1988.
  The published inequality specializes to the conditional Walsh
  vectors in Claim 3. [Published paper](https://harvest.aps.org/v2/journals/articles/10.1103/PhysRevLett.60.1103/fulltext)
- I checked O’Donnell–Wright–Zhou’s primary FEI class bounds,
  Gangopadhyay–Stănică’s monomial calculation, Potapov’s plateaued
  and partially bent bounds, and González–MacManus–Pereyra’s
  restriction preprint. Searches included “Fourier entropy influence
  quartic Boolean phases,” “Fourier entropy algebraic degree minimum
  influence affine derivative,” and “Fourier entropy influence
  entropic uncertainty Boolean restrictions.” I found the monomial
  witness and separate special classes, and did not find a
  $3.795$ bound for general quartic phases or the component
  description for mixed influence profiles.
  [Class bounds](https://www.cs.cmu.edu/~odonnell/papers/fei.pdf)
  · [Published monomial calculation](https://ipsitransactions.org/journals/papers/tar/2016july/fullPaper.pdf#page=11)
  · [Potapov](https://arxiv.org/html/2609.21563v1)
  · [Restriction preprint](https://arxiv.org/html/2606.00246v2)
- I read the eight prior attempt files. This extends
  [the $3.922$ quartic bound and minimum-influence classification](2026-12-06-codex-scheduled.md)
  and uses the restricted form of the point-block argument from
  [the sharp cubic result](2026-12-04-codex-scheduled.md).
