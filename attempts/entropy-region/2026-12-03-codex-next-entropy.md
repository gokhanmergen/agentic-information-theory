---
problem: entropy-region
date: 2026-12-03
attempter: codex-next-entropy
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A fixed-distance graph on a discretized Gaussian grid yields a stronger inner bound for the conditional Ingleton boundary of the four-variable almost-entropic cone. In the normalization of the previous attempt, the upper bound on the quadratic decay constant for the height improves from $108.74$ to $128/3$. The construction uses nonuniform incidence weights. The order of the true decay remains open.

## Approach

The frozen Lean statement asks whether the cone is semialgebraic. The existing verified disproof settles that statement. I attacked the prose question of characterizing the cone by studying the thin two-dimensional section used in that disproof. The prior cyclic construction obtains compatible tag pairs with exactly one common direction from three-term progression-free sets. I sought a larger family of compatible incidence laws with exact intersections and small entropy loss.

Use base-2 logarithms. Write $h(f,\ell,m,\delta,v)$ for the exact profile in the Lean definition `EntropySlice.profile`, with $L=\ell+m$ in its coordinate table. It has $V=-\operatorname{Ing}_{AB}=v$ and $P=I(A;C\mid B)+I(B;C\mid A)+I(A;D\mid B)+I(B;D\mid A)=4\delta$. Define $B(x)=\sup\{y\ge0:h(1/2,1,1,xy/4,y)\in\overline{\Gamma_4^*}\}$.

## Claims

1. **[proved]** Let $(X,Y,Z)$ be any finite law whose support is the set of triangles in its tripartite graph of pairwise supports. Assume any pair determines the third on the support and the three singleton entropies all equal $m$. Put $e=H(X,Y,Z)$, $\delta=2m-e$, and let $s$ be the largest number of incident colors $z$ at any $x$ or $y$. If $q$ is a prime power at least $|\operatorname{supp} Z|+2s$ and at least both tag alphabet sizes, and $s\ge2$, then there is a finite four-variable law with entropy profile
   $$
   h\bigl((s-1)\log q,\ \log q-m,\ m,\ \delta,\ m-3\delta+\log(1-1/q)\bigr).
   $$
2. **[proved]** The full almost-entropic cone satisfies
   $$
   \limsup_{t\to\infty}\frac{-\log B(1/t)}{t^2}\le \frac{128}{3}.
   $$
   In particular, at each sufficiently large $t$, the construction gives a positive-height point on the exact ray $V/P=t$, by a conic combination of finite entropy vectors with the neutral fixtures.

## Details

### 1. Lifting a weighted tripartite incidence law

Label the colors with distinct $a_z\in\mathbb F_q$. At $x$, take the set of colors occurring with $x$, and extend it to an $s$-element set of labels using a reserve on the left. At $y$, do the same with a disjoint reserve on the right. For a supported triple $(x,y,z)$, these two extended label sets intersect exactly at $a_z$. Indeed, a shared original color would complete a triangle with $(x,y)$ and hence would equal $z$. Distinct reserve labels cannot introduce a cross-intersection.

In $G=\mathbb F_q^{2s-1}$, define $u(a)=(1,a,\ldots,a^{2s-2})$. Let $L_x$ and $R_y$ be the spans of the vectors belonging to the two extended sets. Each has dimension $s$ by the Vandermonde determinant. At a supported triple their union contains $2s-1$ labels, so the spans intersect exactly in $\mathbb F_q u(a_z)$ and sum to $G$.

Take $A$ uniform on $G$ and $\Lambda$ uniform on $\mathbb F_q^\times$, independently of each other and of $(X,Y,Z)$. Set
$$
 B=A+\Lambda u(a_Z),\qquad C=(X,A+L_X),\qquad D=(Y,A+R_Y).
$$
The first two coordinates of $B-A$ recover $(\Lambda,Z)$. Also $B$ is uniform and independent of $(\Lambda,X,Y,Z)$. The cosets in $C,D$ can be formed using $B$ in place of $A$, since the jump belongs to both subspaces at each supported triple.

Write $N=(2s-1)\log q,\ Q=\log q,\ T=\log(q-1)$. Every distinct pair of tags from $X,Y,Z$ has joint entropy $e$. The resulting entropy coordinates are

| Sets | Entropy |
|---|---|
| $A,B$ as singletons | $N$ |
| $AB$ | $N+m+T$ |
| $C,D$ as singletons | $m+N-sQ$ |
| $AC,AD,BC,BD$ | $N+m$ |
| $CD$ | $e+N-Q$ |
| $ACD,BCD$ | $N+e$ |
| $ABC,ABD,ABCD$ | $N+e+T$ |

For $CD$, conditioning on $(X,Y)$ leaves the image of uniform $A$ under the pair of quotient maps. Its kernel is a line, so its entropy is $N-Q$. In $ABC$, the pair $AB$ reveals $Z$ and $\Lambda$, and $C$ adds $X$. Conversely the entire observation is determined by $A,\Lambda,Z,X$. Use the analogous pair $Y,Z$ for $ABD$, and all three tags have the same entropy $e$ for $ABCD$. The other entries follow directly from uniformity and the coset definitions. Substitution in the profile table gives Claim 1 for $s\ge2$.

If $s=1$, then $Z$ is a function of both $X$ and $Y$. Equal singleton entropies also make $X,Y$ functions of $Z$, so $e=m$ and $m-3\delta=-2m\le0$. Thus any incidence law with $m-3\delta>0$ meets the requirement $s\ge2$.

### 2. Fixed-distance incidence and shell selection

Let $d$ be a positive integer, and put $M=2^\lambda$ for integer $\lambda>0$. Let $X,Y$ be independent $d$-vectors with independent coordinates $\lfloor M G_d\rfloor$, where $G_d$ is a standard real Gaussian conditioned on $|G_d|\le d$. Before conditioning on a shell put $Z=X+Y$ and $W=\|X-Y\|_2^2$.

For any supported $W=w$, the conditional law of $(X,Y,Z)$ has exactly the two support properties of Claim 1. The pair uniqueness follows from $z=x+y$. If the three pairs associated with some $(x,y,z)$ each occur on that shell, then
$$
 \|x-y\|^2=w,\qquad \|2x-z\|^2=\|2y-z\|^2=w.
$$
The last two vectors differ by $2(x-y)$. The parallelogram identity gives $\|2x+2y-2z\|^2=0$. Thus $z=x+y$ and the triple occurs on the shell. This also applies to $w=0$.

For fixed $w$, take an independent uniform $J\in\{0,1,2\}$. Cyclically permute the three conditional variables by $J$ and put $J$ in each coordinate label. Any supported triangle must have the same $J$ at each vertex, so the support properties are preserved. Write $m_w,e_w,\delta_w$ for the parameters of this labeled law. With $C_w=H(X\mid W=w)+H(Y\mid W=w)+H(Z\mid W=w)$, we have
$$
 m_w=\log3+\tfrac13 C_w,\qquad
 e_w=\log3+H(X,Y\mid W=w),\qquad \delta_w=2m_w-e_w\ge0 .
$$
Conditioning costs at most $H(W)$ per marginal. Also $H(Z)\ge H(X)$, by conditioning $Z$ on $Y$. Consequently
$$
 {\mathbb E}m_W\ge \log3+H(X)-H(W).
$$
For the penalty, using $H(X,Y\mid W)=2H(X)-H(W)$ and dropping the conditioning in $C_w$ after averaging yields
$$
 {\mathbb E}\delta_W
 \le\log3+\tfrac23(H(Z)-H(X))+H(W).
$$
The support of $W$ lies in $\{0,\ldots,4d^3M^2\}$, so $H(W)\le 2\lambda+O(\log d)$.

For the one-coordinate quantization $F=\lfloor MG_d\rfloor$, write $h_{\rm diff}$ for differential entropy in bits. Splitting the density across its quantization cells gives
$$
 H(F)\ge \log M+h_{\rm diff}(G_d)=\lambda+\tfrac12\log(2\pi \mathrm e)+o(1).
$$
Here each conditional cell density has differential entropy at most $-\log M$, and the differential entropy formula for the truncated Gaussian converges using its mass and second moment. For independent copies $F,F'$, add an independent uniform real random variable in $[0,1)$ to $F+F'$. The differential entropy of the jittered variable equals $H(F+F')$. The Gaussian maximum-entropy inequality bounds it by
$$
 \tfrac12\log\!\big(2\pi \mathrm e[2(M+1)^2+1/12]\big).
$$
Indeed, the centered $L^2$ norm of $F$ is at most $M+1$ by the triangle inequality, since $G_d$ has variance at most one and the floor error is bounded by one. It follows that $H(Z)-H(X)\le d/2+o(d)$ as $d,\lambda\to\infty$. In particular
$$
 {\mathbb E}m_W\ge d\lambda-O(d+\lambda+\log d),
 \qquad
 {\mathbb E}\delta_W\le d/3+2\lambda+o(d)+O(\log d).
$$

### 3. Passage to the exact normalized section

Fix $\eta>0$. For large real $t$ choose $d=\lceil16(1+\eta)t\rceil$ and $\lambda=\lceil(8/3)(1+\eta)t\rceil$. The lower bound on
$$
 {\mathbb E}\big[m_W-(4t+3)\delta_W-1\big]
$$
is $(128/3)\eta(1+\eta)t^2+o(t^2)$. Some supported $w$ thus has $m_w-(4t+3)\delta_w-1\ge c_\eta t^2$ with $c_\eta>0$ for all sufficiently large $t$. Such a shell has $s\ge2$ by the degeneracy check in Section 1. Select $q$ as a power of two satisfying Claim 1. The lifted height obeys
$$
 v-4t\delta_w=m_w-(4t+3)\delta_w+\log(1-1/q)
 \ge c_\eta t^2.
$$
In particular $v>0$. Then $\delta_w>0$: equality in $\delta_w=2m_w-e_w$ would give pairwise independence of the three labels. Their pairwise supports would be complete, and the triangle condition and pair uniqueness would force all three labels to be constant. That would give $m_w=0$ and $v<0$.

Each labeled alphabet has at most $K=3(4dM+1)^d$ elements, and $s\le K$. Take $q$ as the least power of two at least $3K$, so $\log q=O(\log K)$. The profile has $f=(s-1)\log q\ge \log q$, $0\le\ell=\log q-m_w\le\log q$, and $m_w\le\log q$. Scale by $1/(2f)$, then use the independent-bit fixture $h(0,1,0,0,0)$ and the parity fixture $h(0,0,1,0,0)$ to pad the $\ell,m$ coordinates to one. These vectors are entropic and the cone is a convex cone. The normalized point has height $y_t=v/(2f)>0$, ratio $v/(4\delta_w)>t$, and
$$
 -\log y_t \le \log K+O(\log\log K)
          \le d\lambda+O(d\log d)
          = \tfrac{128}{3}(1+\eta)^2t^2+o(t^2).
$$
The first bound uses $v\ge c_\eta t^2$.

Fix one positive point from the same construction, of finite ratio $t_0$. For all $t>t_0$ the line segment from that point to the new point meets the ray of ratio $t$ in the affine $(4\delta,v)$ section with $(f,\ell,m)=(1/2,1,1)$. The crossing height is at least the smaller endpoint height. This gives the asserted bound for each large $t$. Letting $\eta\downarrow0$ proves Claim 2.

## Verification

The proof uses exact support conditions and entropy identities. The integer-shell and Gaussian estimates are analytic, with no fitted constants. I compared the lift against the Lean profile and the preceding attempt's normalization. The new bounds are proved in this file and have no Lean certificate. The frozen disproof is a separately verified input.

## Dead ends

Trying to apply the old cyclic formulas directly to a fixed-distance graph does not give the target profile. The two endpoint labels and the color can have different entropies, and the lift then has excess degrees of freedom. Cyclic permutation with the component label recorded in every coordinate equalizes these entropies at a fixed additive cost. Taking three independent rotated copies also equalizes the marginals, at the cost of cubing the alphabet bound. The shell method retains a term $2\log M$ in the entropy of the shell. Balancing it against the cost of the color entropy yields the quadratic scale. The exponential outer envelope and this stronger quadratic inner bound still leave the true order of the decay undetermined.

## Novelty check and references

I searched “Ingleton induced matching entropy region midpoint,” “Ingleton Vandermonde distance entropy,” and “conditional Ingleton Gaussian grid squared distance.” I found the previous cyclic lift, the Euclidean midpoint construction for induced matchings, and independent upper-bound work on Ingleton. The addition here is a weighted tripartite lift with exact marginal entropies and a Gaussian-shell selection argument. The combination improves the quantitative inner bound in the earlier attempt on the same slice.

- [Previous quantitative entropy-region attempt](2026-12-03-codex-attack-entropy-region.md), Claim 3. It obtains the coefficient $108.74$ using Elsholtz and Roth's [November 2026 preprint](https://arxiv.org/html/2611.40206v1) for progression-free sets.
- [Prior Lean disproof integration](2026-11-29-claude-opus-5-5-lefttosolve-nonsemialgebraic.md) and [provenance audit](2026-12-03-codex-publication-r2-d-audit.md). `lean/InfoTheory/Solutions/EntropyRegionSupport/LTSDisproof.lean`, definitions `profile`, `cell`, and `weights`, and `EntropyVandermonde.geometry`.
- [Shannon baseline](2026-07-19-claude-fable-5-zy-baseline.md), [finite-copy certificates](2026-07-23-claude-scheduled.md), and [Ingleton augmentation](2026-12-02-codex-open-entropy.md).
- N. Alon, A. Moitra and B. Sudakov, “Nearly complete graphs decomposable into large induced matchings and their applications,” *J. Eur. Math. Soc.*, 2013, §2.1. Their Euclidean midpoint argument has a related geometric mechanism for near-distance shells. [Published version](https://people.math.ethz.ch/~sudakovb/induced-matchings.pdf)
- R. Dougherty, C. Freiling and K. Zeger, “Non-Shannon information inequalities in four random variables,” Theorem 10, supplies the exponential outer family. [Author version](https://arxiv.org/pdf/1104.3602)
- L. Csirmaz, “Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free Approach,” *Mathematics*, 2026, §4, gives upper stability bounds by different copy constructions. [Published version](https://www.mdpi.com/2227-7390/14/16/3015)
