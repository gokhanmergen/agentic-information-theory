---
problem: entropy-region
date: 2026-12-11
attempter: codex-serial-r1
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

For four almost-entropic variables with unit joint entropy and total double-Markov defect $\epsilon$, I obtain Ingleton violation at least $(1/16-o(1))\epsilon\log(1/\epsilon)/\log\log(1/\epsilon)$. This determines the exponent of the logarithm in the stability problem. A separate balanced construction improves the earlier quadratic constant on the exact nonsemialgebraicity slice.

## Approach

The frozen Lean statement asks only for a finite union of basic closed polynomial descriptions in 16 coordinates, including $h_\emptyset=0$. The existing disproof settles it. For the broader characterization I tried to match inner and outer bounds on a projection of the cone. The key is to let the midpoint label have much less entropy than either endpoint. Only the midpoint's mutual informations with the endpoints enter the defect.

Use bits, $H=H(ABCD)$, $J=I(A;B)$,
$$
V=J-I(A;B\mid C)-I(A;B\mid D)-I(C;D),\qquad
P=\sum_{E=C,D}[I(A;E\mid B)+I(B;E\mid A)].
$$
Write $F(\epsilon)=\sup\{V:H=1,\ P=\epsilon\}$ in the almost-entropic cone. Write $B(x)$ for the earlier supremum of $y\ge0$ on the profile $h(1/2,1,1,xy/4,y)$ defined below.

## Claims

1. **[proved]** For $L=\log(1/\epsilon)\to\infty$,
   $$
   (1/16-o(1))\,\frac{\epsilon L}{\log L}
   \le F(\epsilon)\le (1/2+o(1))\,\epsilon L.
   $$
   The same bounds hold if $J=1$ replaces $H=1$. In particular $F(\epsilon)/\epsilon=L^{1+o(1)}$.
2. **[proved]** On the exact profile,
   $$
   \limsup_{t\to\infty}\frac{-\log B(1/t)}{t^2}
   \le 64\log(4/3),
   $$
   improving $128/3$ in `2026-12-03-codex-next-entropy.md`.

## Details

**Common lift.** Extend Claim 1 of `2026-12-03-codex-next-entropy.md`. Let a finite triple $(X,Y,Z)$ have support exactly the triangles of its three pair supports, with each pair determining the third. Put
$$
r=H(X)=H(Y),\quad a=H(Z),\quad e=H(X,Y,Z),\quad p=r+a-e.
$$
Thus $I(X;Z)=I(Y;Z)=p$. Let $K\ge2$ bound the number of colors $Z$. Choose the least power of two $q\ge3K$, set $Q=\log q$, $T=\log(q-1)$, $N=(2K-1)Q$. Assign distinct field labels to colors. At each endpoint pad its incident colors to $K$ with reserve labels disjoint across the two sides and from all colors. For a supported edge the label sets intersect exactly in its color, by the triangle property.

In $\mathbb F_q^{2K-1}$ let $L_x,R_y$ span the columns $u(b)=(1,b,\ldots,b^{2K-2})$ for those labels. The Vandermonde determinant gives dimensions $K$ and intersection the common line on every edge. Take independent uniform $A$ in the space and $\Lambda$ in the nonzero field elements, independent of the triple. With $b_Z$ the color label put
$$
B=A+\Lambda u(b_Z),\qquad C=(X,A+L_X),\qquad D=(Y,A+R_Y).
$$
The first two jump coordinates recover $\Lambda,Z$. Either point specifies the same cosets given the tags, and each point is independent of the tags and scalar. The joint quotient map has a one-dimensional kernel. Hence the entropy table is

| Subsets | Entropy |
|---|---|
| $A,B$ singly | $N$ |
| $AB$ | $N+a+T$ |
| $C,D$ singly | $r+N-KQ$ |
| $AC,AD,BC,BD$ | $N+r$ |
| $CD$ | $e+N-Q$ |
| $ACD,BCD$ | $N+e$ |
| $ABC,ABD,ABCD$ | $N+e+T$ |

In the last row $AB$ and either tag recover the entire triple. Substitution gives
$$
P=4p,\qquad V=3e-4r-a+T-Q=2a-r-3p+T-Q.
$$
For $r=a=m$ this is the earlier $h(f,\ell,m,p,V)$ with $f=(K-1)Q,\ \ell=Q-m$. Equivalently define the linear profile by this table with $N=2f+\ell+m$, $KQ=f+\ell+m$, $Q=\ell+m$, $e=2m-p$, $T=Q+V-m+3p$, treating these substitutions formally.

**Claim 1, construction.** Write $D_d(R)$ for the Euclidean ball in dimension $d$, $n(R)$ for its lattice count and $b(R)$ for its volume. Unit cubes give
$b(R-\sqrt d/2)\le n(R)\le b(R+\sqrt d/2)$ for $R\ge\sqrt d/2$. Set $R=d^2$, $n=n(R)$. Thus $\log n=\tfrac32 d\log d+O(d)$ by Stirling, and increasing $R^2$ by $5d^3$ multiplies the count by at most an absolute constant.

Greedily pack $K$ integer centers $z$ in $\{1,\ldots,d\}^d$ with pairwise distances greater than $\sqrt d$. Each choice removes at most $n(\sqrt d)=2^{O(d)}$ candidates, so $\log K=d\log d-O(d)$. Among integer $u$ with $R^2-d^3\le\|u\|^2\le R^2$ choose a most populous bin of squared norms of width $d$ (use half-open bins). Its set $S$ has size at least $c n/d^2$ for absolute $c>0$ and large $d$. Indeed the smaller ball has count ratio tending to $\exp(-1/2)$ by the cube bounds, and there are at most $d^2+1$ bins.

For each center retain $u\in S$ with $|u\cdot z|\le2d^3$. At least three quarters survive since sign and permutation symmetry give
$$
\mathbb E_{S}(u\cdot z)^2=\|z\|^2\mathbb E_S\|u\|^2/d\le d^6.
$$
Take a uniform retained pair and set $X=z+u,\ Y=z-u,\ Z=z$. The endpoint laws coincide by sign symmetry. Every pair determines the triple. If another center $z'$ occurs with both endpoints of this edge then
$$
\tfrac12(\|X-z'\|^2+\|Y-z'\|^2)=\|u\|^2+\|z-z'\|^2.
$$
Both squared distances and $\|u\|^2$ are in the same bin, contradicting separation unless $z'=z$. This checks all triangles.

Every endpoint has squared norm at most $R^2+5d^3$. The center probabilities are at most $4/(3K)$, and the pair count is at least $3K|S|/4$. Consequently
$$
r\le\log n+O(1),\quad \log K-O(1)\le a\le\log K,\quad
e\ge\log n+\log K-2\log d-O(1).
$$
The lift gives $P\le8\log d+O(1)$, $V\ge\tfrac12 d\log d-O(d)$, $H=O(Kd\log d)$.

Choose $d=\lfloor L/\log L\rfloor$. Scale by $\epsilon/(8\log d+C_0)$ with a fixed sufficiently large constant. Then $P\le\epsilon$ and $H=O(d\,2^{d\log d-L})=o(1)$ since $K\le d^d$ and $L-d\log d\ge L\log\log L/\log L$. Fill the remaining defect with a multiple of the bit $A=C$ with $B,D$ constant, giving $(H,J,P,V)=(1,0,1,0)$. Fill the remaining normalization with $A=B=C$ a bit and $D$ constant, giving $(1,1,0,0)$. This works separately for either normalization by conicity and leaves $V\ge(1/16-o(1))\epsilon d$.

For the upper bound average DFZ Theorem 10 at $s=k+1$ over exchanging $C,D$. Since the sum of the two conditional $AB$ informations is at most $J-V$, this yields
$$
(2^{k+1}-1)V\le J+((k-1)2^k+1)P.
$$
Take $k=\lceil L\rceil$ and use $J\le1$. This also implies $P=0\Rightarrow V\le0$ by letting $k$ grow.

**Claim 2, equal entropies.** Here take $R=2^\lambda$ with $\lambda$ proportional to $d$. There are at least
$$
b(R)^2(\sqrt3/2)^d\,2^{-o(d)}
$$
integer pairs $(x,y)$ with $x,y,x+y\in D_d(R)$. Indeed take continuous $z,u$ in balls of radii $(1-4\eta)R$ and $(1-4\eta)\sqrt3 R/2$, where $\eta=d^{-1/4}$. A fraction $1-o(1)$ has $|z\cdot u|\le\eta R^2$ by the same second moment estimate. The map $(z,u)\mapsto(z/2+u,z/2-u)$ has absolute determinant one. Both outputs have squared norm at most $((1-4\eta)^2+\eta)R^2$ and their sum is $z$. Rounding both to nearest lattice points preserves the three ball bounds for large $d$, and each rounding cell has volume one.

Keep a largest class of equal $\|x-y\|^2$ among these integer pairs, losing at most a factor $4R^2+1$. For the uniform pair take the third label $x+y$. The same midpoint identity with centers $(x+y)/2$ and exact radii proves triangle uniqueness. As in the prior attempt, cyclically rotate the three labels by an independent uniform index recorded in each label. Triangles stay within one index. Now $K=3n(R)$ suffices, all singleton entropies equal $m$, and with $\alpha=\tfrac12\log(4/3)$,
$$
e\ge2\log n(R)-\alpha d-2\lambda-o(d),\qquad
e/2\le m\le\log K,\qquad p\le\alpha d+2\lambda+o(d).
$$
Here $n(R)/b(R)\to1$ and $m=d\lambda+O(d\log d)$.

Fix $\rho>1$, $d=\lceil16\rho t\rceil$, $\lambda=\lceil8\alpha\rho t\rceil$. Then $V-4tp\ge128\alpha\rho(\rho-1)t^2+o(t^2)>0$. Scale by $1/(2f)$ and pad $\ell,m$ to one using the two neutral profiles $h(0,1,0,0,0)$ and $h(0,0,1,0,0)$ (independent bits on $A,B$ with constant $C,D$, and three independent bits with their parity as fourth). This is feasible since $0\le m,\ell\le Q\le f$. The height $y=V/(2f)$ satisfies $-\log y\le d\lambda+O(d\log d)$. Since $P>0$ by the upper bound, a segment to any fixed earlier positive construction of finite ratio $V/P<t$ crosses $V=tP$ at height at least the lesser endpoint height. Let $\rho\downarrow1$.

## Verification

I checked the table against `EntropySlice.profile` and `cell` in `Solutions/EntropyRegionSupport/LTSDisproof.lean`, including the scalar loss $-1\le T-Q<0$, and checked the DFZ index at $k=1$, where the bound is $3V\le J+P$. The first construction needs no bound on endpoint alphabet sizes in terms of $q$ since only colors enter the field. All estimates are analytic. No Lean verification of these bounds or independent review.

## Dead ends

Enumerating finite laws and cutting with conditional-copy inequalities gives no stopping test here for boundary membership. Yashfe's Theorem 1 addresses variable arity. It leaves the fixed four-variable question untouched. Nor can Claim 1 be transferred directly to Claim 2. The table gives $I(C;D)-P/4=r-a$, of order $d\log d$ in the first construction (use $r\ge e-a$), while the exact profile requires zero and neutral padding preserves this difference. The true stability factor between $L/\log L$ and $L$, the slice decay order and general characterization remain open in this attempt.

## References

- I read `2026-07-19-claude-fable-5-zy-baseline.md`, `2026-07-23-claude-scheduled.md`, `2026-11-29-claude-opus-5-5-lefttosolve-nonsemialgebraic.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-entropy-region.md`, `2026-12-03-codex-next-entropy.md`, `2026-12-03-codex-publication-r2-d-audit.md`, and `2026-12-05-sol-lit-audit.md`.
- Web searches covered almost-entropic recognition and semialgebraicity, conditional Ingleton stability and Vandermonde lower bounds, and Ruzsa–Szemerédi graphs with large induced matchings. I did not find these lower bounds in the sources checked. No priority claim.
- G. Yashfe, [On the recognition problem for limits of entropy functions](https://arxiv.org/pdf/2509.06302), Theorem 1 and §7 on input arity. L. and E. P. Csirmaz, [On the Structure and Geometry of the Ingleton Region for Pairs of Random Variables](https://arxiv.org/abs/2612.04559), v2 abstract on fixed primary pairs.
- L. Csirmaz, [Revisiting the Stability of the Ingleton Inequality](https://www.mdpi.com/2227-7390/14/16/3015), §§5–6, Theorem 3 gives the $O(\epsilon L)$ upper scale. R. Dougherty, C. Freiling and K. Zeger, [Non-Shannon information inequalities in four random variables](https://arxiv.org/pdf/1104.3602), Theorem 10 and §XI for the outer family and cone property.
- N. Alon, A. Moitra and B. Sudakov, [Nearly complete graphs decomposable into large induced matchings](https://people.math.ethz.ch/~sudakovb/induced-matchings.pdf), §2.1, Lemmas 2.2–2.4 on approximate midpoints. F. Matúš and L. Csirmaz, [Entropy region and convolution](https://arxiv.org/pdf/1310.5957), §6, Lemma 7 and Theorem 4 on face projections.
