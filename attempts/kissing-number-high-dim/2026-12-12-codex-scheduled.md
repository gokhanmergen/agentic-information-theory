---
problem: kissing-number-high-dim
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For $d\ge17$, the largest kissing code whose **only allowed positive inner product is $1/2$** has exactly $2d(d-1)$ points. The normalized roots of $D_d$ are the unique maximizer up to orthogonal transformations. The dimension threshold for this combined conclusion is sharp. For unrestricted codes I obtain a finite obstruction to improving the lower exponent by independent blocks of vanishing energy share. The strict limsup question remains open.

## Approach

The frozen statement asks for a fixed gain over $\log_2(2/\sqrt3)$ along arbitrarily large dimensions. I tried products of growing, heterogeneous constellations to escape the fixed-alphabet hypotheses of the earlier energy arguments. At an exponential tilt where exactly half the pairs conflict, resampling one block forces mass just above the threshold. This gives a finite bound even when the blocks have no common distribution or fixed dimension.

I then pursued the restricted extremal problem in [the December 8 attempt](2026-12-08-claude-opus-5-5-obtuse-shell-quadratic.md), which left the upper constant at $3$ against a lower constant of $2$. The polynomial $t(t+1/2)^2$ vanishes at both $0$ and $-1/2$, so it counts the $D_d$ inner products efficiently. To remove its remaining linear error, I prove a sharp local classification and bound the number of missing antipodes by counting missing contacts.

## Claims

Write $C\subset S^{d-1}$ for a finite set with off-diagonal inner products in $[-1,0]\cup\{1/2\}$. A contact is a pair at inner product $1/2$. Write $N(x)$ for the contact neighbors of $x$.

1. **[proved]** For $d\ge17$, every $x\in C$ has at most $K=4(d-2)$ contacts. If equality holds, in suitable orthonormal coordinates
   $$
   x=(e_1+e_2)/\sqrt2,\qquad
   N(x)=\{(e_i\pm e_j)/\sqrt2:i=1,2,\ 3\le j\le d\}.
   $$
   In particular $y\in N(x)$ implies $x-y\in N(x)$ at every such $x$.
2. **[proved]** For $d\ge17$, $|C|\le 2d(d-1)$, with equality precisely for orthogonal images of $\{(\pm e_i\pm e_j)/\sqrt2:1\le i<j\le d\}$. At $d=16$ there are two noncongruent examples of size $2d(d-1)$.
3. **[proved]** Let $X=(\sqrt{w_i}X_i)_{i=1}^k$ have independent blocks, each with an arbitrary probability law on a unit sphere of dimension $d_i-1$, where $\sum_i d_i=d$, $w_i>0$ and $\sum_i w_i=1$. For an independent copy $Y$, $0<s<1$, and $r=s+2\max_i w_i<1$,
   $$
   \Pr(\langle X,Y\rangle>s)\ \ge\ \frac{(1-r^2)^{d/2}}{4k}.
   $$
   Thus at $s=1/2$, if $\max_i w_i=o(1)$, the reciprocal conflict probability has limsup exponent at most $\log_2(2/\sqrt3)$ in bits per dimension.

## Details

### 1. The local classification

Project a neighbor $y$ to $v=2y-x\in x^\perp$. These distinct vectors have squared norm $3$ and mutual inner products $4\langle y,z\rangle-1$ equal to $1$ or at most $-1$. Work in $\mathbb R^n$ with $n=d-1$. Write $V$ for the projected set. Call a subset with all mutual inner products $1$ a positive clique, and let $h$ be the largest size of such a clique. The empty set is trivial. We show that either $|V|\le56$ or $|V|\le4(n-1)$ with a rigid equality case.

**Small cliques.** Any subset in which every vector has inner product at least $1$ with the same unit vector $a$ has at most $2h$ elements. Indeed a negative pair $v,w$ there has
$$
2\le\langle v+w,a\rangle\le\|v+w\|\le2,
$$
so $w=2a-v$. Negative edges form a matching, and at least half the subset forms a positive clique.

Suppose $h\le9$. If there are no negative edges, the result is clear. For a negative edge $b,c$, let its two groups consist of those positive to both and those negative to both, respectively (using the actual signs, including on the diagonal). Each group lies in a cap of the preceding kind with direction $\pm(b+c)/\|b+c\|$, since $\|b+c\|\le2$. When $b+c=0$ both groups are empty. If there is no negative triangle, the negative neighborhoods of $b$ and $c$ are positive cliques and together with the common positive group cover $V$. Hence $|V|\le4h$.

Otherwise fix a negative triangle. At most two vectors see all three vertices with the same sign. Indeed the triangle sum has squared norm at most $3$, so an absolute inner product of at least $3$ with it forces equality in Cauchy–Schwarz. Every other vector has two like signs and belongs to one of the six groups from the three edges. Thus if $|V|>56$, some group has at least ten vectors.

**Ten vectors in one group.** Choose ten. They include a negative pair because $h\le9$. Equality in the cap argument forces $\|b+c\|=2$ for the defining edge (the two members of the pair each have projection exactly $1$ onto the cap direction). Write $a=\pm(b+c)/2$ with sign chosen toward the group. Every chosen vector has projection $1$ on $a$, since those outside the pair have inner product $1$ with both its members. Hence the ten are of the form
$$
a+\sqrt2\,u_i\quad\text{or}\quad a-\sqrt2\,u_i,\qquad 1\le i\le r,
$$
with orthonormal axes in $a^\perp$. Indeed distinct residuals are opposite or orthogonal by the matching argument. There are $p=10-r$ doubled axes and $r-p$ single axes, with $5\le r\le9$. Each chosen vector has equal inner products with $b,c$ (they have the same sign and absolute sum $2$), so $u_0=(b-c)/\sqrt8$ is another unit axis orthogonal to all these and to $a$.

Consider any $z\in V$ with $|\langle z,a\rangle|<1$. Such a vector exists since the two caps of projections at least $1$ and at most $-1$ together hold at most $4h$. On a doubled axis the two inner products have opposite signs, one equal to $1$ and the other at most $-1$. Thus $\langle z,a\rangle=-t$ with $0\le t<1$. The absolute component of $z$ along each doubled axis is $(1+t)/\sqrt2$, and along each single axis it is at least $(1-t)/\sqrt2$. The edge $b,c$ itself gives absolute component $(1+t)/\sqrt2$ along $u_0$, since the mean of the two inner products is $\pm t$ and must be nonpositive, hence equals $-t$. Bessel's inequality gives
$$
6\ \ge\ 2t^2+(p+1)(1+t)^2+(r-p)(1-t)^2
 = r+1+2(21-3r)t+(r+3)t^2.
$$
For $r=6,7,8,9$ the minima over $t\ge0$ are $7,8,9-9/11,7$, respectively. Thus $r=5$ and $t=0$, with equality in Bessel. Every such $z$ lies in the span of the six axes $u_0,\ldots,u_5$ with coordinates $\pm1/\sqrt2$. There are at most $32$ such vectors since two sign patterns differing in one position would have inner product $2$.

Each of the two caps with directions $a,-a$ and projection threshold $1$ has size at most $12$. With no negative pair this follows from $h\le9$. With a negative pair, all members have projection exactly $1$ on the cap direction and again have orthogonal residual axes, each used at most twice. A fixed middle vector has absolute component at least $1/\sqrt2$ on every such axis, so there are at most six. Thus $|V|\le32+24=56$, a contradiction.

**Large cliques.** Now take ten members $b_i$ of a positive clique. Each $v\in V$ has the same sign on at least nine of them. In fact, writing $q_i=\langle v,b_i\rangle$ and $\bar q$ for their average, we have
$$
\sum_i(q_i-\bar q)^2\le 2\|v\|^2=6
$$
since the clique Gram matrix is $2I+J$ and its restriction to the zero-sum space is $2I$. A split of $j$ versus $10-j$ signs contributes at least $4j(10-j)/10$ by the pairwise formula for variance, excluding $2\le j\le8$.

Partition by majority sign. Within each class the negative edges form a matching. Also each point has at most one positive edge into the opposite class. Indeed in either violation let $v$ be the center and $w,z$ the two other points. Use $2v+w+z$ in the first case and $2v-w-z$ in the second. Its squared norm is at most $18-8+2=12$. On seven common majority positions it has inner products of the same sign and magnitude at least $4$. The sum of those seven clique vectors has squared norm $7\cdot9$, giving a contradictory lower bound $28^2/63>12$.

In one class with at most one negative edge, deleting at most one vertex leaves a positive clique of size at most $n$ by rank. Otherwise each negative pair has midpoint of norm at most $1$, and two such midpoints have inner product $1$. Hence all coincide at a unit vector $a$. As above the class consists of points $a\pm\sqrt2\,u_i$ on at most $n-1$ orthogonal residual axes. Each class therefore has size at most $2(n-1)$, and for $n\ge16$ equality requires every axis of a basis of $a^\perp$ with both signs.

In equality for $V$, take one matched pair in the first class. There is a matched pair in the second class with all four cross inner products negative, by the cross-degree bound. Hence the two unit midpoints have inner product at most $-1$ and are opposite. The two residual bases agree up to signs and permutation. Indeed for any two of their axes $u,w$, the cross products $-1\pm2\langle u,w\rangle$ must be at most $-1$ or equal to $1$, so $\langle u,w\rangle\in\{0,\pm1\}$. Since $4(n-1)>56$ for $n=d-1\ge16$, this proves the bound and exhausts equality. Undoing the projection by $y=(x+v)/2$ gives Claim 1 with $e_1,e_2=(x\pm a)/\sqrt2$ and the remaining coordinates the common basis.

### 2. From local structure to the exact maximum

Call a vertex full if it has $K$ contacts, and paired if its negative belongs to $C$. Put $m=|C|>0$, let $U$ count unpaired vertices and let
$$
D=\sum_{x\in C}(K-|N(x)|).
$$
With $F(t)=t(t+1/2)^2$ we have
$$
\frac{m^2}{d}
\le\sum_{x,y\in C}F(\langle x,y\rangle)
\le \frac94m+\frac12(Km-D)-\frac14(m-U)
=(2d-2)m+\frac{U-2D}{4}.
$$
Indeed the linear and cubic power sums are squared norms of $\sum x$ and $\sum x^{\otimes3}$, while the quadratic sum is the squared Frobenius norm of $\sum xx^\top$, of trace $m$. The upper bound retains the diagonal, contacts and ordered antipodes, since $F$ is nonpositive on the rest.

**Counting missing antipodes.** Write $A$ for the number of full unpaired vertices and $B_u,B_p$ for the numbers of nonfull unpaired and nonfull paired vertices. For each full unpaired $x$ and each $y\in N(x)$ assign an ordered contact as follows.

- If $y$ is nonfull, assign $(y,x)$.
- If $y$ is full, put $z=y-x$. By Claim 1 at $y$, $z\in N(y)$, and by Claim 1 at $x$, $-z\in C$. But $z$ cannot be full, since then $z-y=-x\in C$. Assign $(z,y)$.

Each rule separately is injective, since in the second rule $x=y-z$. Counting the two images separately even if they overlap yields
$$
KA\le(K-1)(B_u+B_p)+(K-1)B_p.
$$
Consequently $U=A+B_u\le2(B_u+B_p)\le2D$, strictly in the first inequality if there is any nonfull vertex. This proves $m\le 2d(d-1)$ and shows that equality forces every vertex full and paired.

Take the coordinates of Claim 1 at any vertex in equality. For $v=\sqrt2\,z$, $z\in C$, every $v_i\pm v_j$ with $i=1,2$ and $j\ge3$ is integral, since both signs of every shell vector are in $C$ and all inner products with a paired vector lie in $\{0,\pm1/2,\pm1\}$. Thus the coordinates are either all integers or all half-odd-integers. The latter would imply $\|v\|^2\ge d/4>2$. The integral vectors of squared norm $2$ are exactly the signed sums of two distinct coordinate vectors. All $4\binom d2$ are needed, and after normalization these indeed satisfy the restriction.

At $d=16$ the same construction has $480$ points, as does the orthogonal union of two normalized $E_8$ root systems. Before normalization each copy consists of the $112$ signed two-coordinate roots in dimension eight and the $128$ sign vectors divided by two with an even number of minus signs. The latter have mutual even Hamming distances, giving the required inner products directly. The union has disconnected contact graph, whereas the $D_{16}$ contact graph is connected. For instance two disjoint supports can be joined through a root using one coordinate from each with matching signs, and overlapping supports can first be connected to a common disjoint support. Thus the combined size and uniqueness conclusion cannot start at $16$.

### 3. A finite product obstruction

Let $T=\langle X,Y\rangle$, $P$ the joint law and $Z(\lambda)=\mathbb E_P e^{\lambda T}$. For every $\lambda\ge0$ and $0<r<1$,
$$
Z(\lambda)\ge e^{\lambda r}(1-r^2)^{d/2}.
$$
Here is the tensor-power argument from [the first attempt](2026-12-02-codex-open-codes.md) specialized to this inequality. Concatenate $N$ independent copies, scaled by $1/\sqrt N$. The exponential kernel with parameter $N\lambda$ has energy $Z(\lambda)^N$ on the resulting law. Its energy on any signed measure is nonnegative by the power series and squared tensor moments. Subtracting uniform measure therefore shows that uniform measure minimizes energy, since its potential is constant. In dimension $Nd$ the uniform inner product has density proportional to $(1-u^2)^{(Nd-3)/2}$. Integrating on $[r,r+\delta]$ with $r+\delta<1$ gives a lower bound
$$
Z(\lambda)^N\ge (\delta/2)e^{N\lambda r}(1-(r+\delta)^2)^{(Nd-3)/2}
$$
for $Nd\ge3$. Take $N$th roots, let $N\to\infty$, then $\delta\downarrow0$.

If $P(T>s)\ge1/2$ we are done. Otherwise choose $\lambda>0$ so that under $dQ=e^{\lambda T}dP/Z(\lambda)$ we have $Q(T>s)=1/2$. This follows by continuity and the energy bound with $r>s$, which makes $Q(T\le s)\to0$ as $\lambda\to\infty$. Since $T$ is additive across block pairs, these pairs remain independent under $Q$.

Resample block pair $i$ independently under $Q$, writing $T^{(i)}$ for the new inner product. Variance tensorization for $f=\mathbf1_{\{T>s\}}$ gives
$$
1/4\le\sum_i Q(T>s,\ T^{(i)}\le s)\le kQ(s<T\le r).
$$
For the first inequality, reveal pairs successively. The $i$th martingale difference is the conditional expectation given the first $i$ pairs of $f-\mathbb E[f\mid\text{all pairs except }i]$, by independence. Its squared norm is bounded by the expected conditional variance, which equals the displayed crossing probability by independent resampling. Sum by orthogonality. The second inequality uses $|T-T^{(i)}|\le2w_i$. Returning to $P$ gives
$$
P(T>s)\ge Z(\lambda)e^{-\lambda r}Q(s<T\le r).
$$
This proves Claim 3, including the exponent since $k\le d$.

## Verification

The proofs above are mathematical arguments, unrefereed and without Lean certification. Run `python3 attempts/kissing-number-high-dim/code/scheduled_20261212.py` from the repository root with Python 3.10 or newer. It uses integer coordinates scaled by $\sqrt8$ and checks the cubic inequalities, contact counts and the two counting rules on fixed examples. One projected $E_8$ shell realizes the split $12+32+12$ in the small-clique proof. The $D_{17}$ example with two orthogonal roots deleted gives 8 direct and 112 indirect assignments. The two dimension-16 examples have component sizes $480$ and $240+240$. These tests do not certify the universal bounds.

## Dead ends

- The cubic alone gives $m\le 2d(d-1)+d/4$ if one discards antipodes. Its diagonal contribution is too large. Even knowing the sharp shell size leaves this loss without control of missing antipodes.
- A mixed-sign condition on a negative edge does not give a unit projection bound along its difference. The difference can have length $\sqrt{12}$. The small-clique proof uses like signs and the sum instead.
- Independent growing blocks cannot improve the exponent via reciprocal average conflict when all energy shares vanish. The resampling argument loses control with a macroscopic block and does not bound the largest independent subset. On a uniform law supported on a kissing code the conflicts are just identical pairs, so a single unrestricted block already contains the original question. Claims 1–2 require the full gap $(0,1/2)$ and do not bound the unrestricted exponent.

## References and novelty check

- [Campos, Jenssen, Michelen and Sahasrabudhe, Theorem 1.2 and Appendix A](https://arxiv.org/html/2312.10026v1) give the $d\log d$ cap-normalized improvement. [Gil Fernández, Kim, Liu and Pikhurko](https://pikhurko.github.io/E/GilfernandezKimLiuPikhurko25ajm.pdf) give an earlier fixed-angle lower bound. Neither establishes a strict exponential gain.
- [Balla, Dräxler, Keevash and Sudakov, Theorem 3.1](https://arxiv.org/pdf/1606.06620) bound the projected shell asymptotically. [Lepsveridze, Saatashvili and Zhao, Corollary 5.4, Lemma 6.1 and Proposition 6.3](https://arxiv.org/pdf/2311.17734) give the matching and midpoint approach and $4(n-1)$ for sufficiently large $n$ at the projected parameter $1/3$. The local constant is theirs. The argument here gives an explicit threshold and equality form at that parameter. The global result concerns an interval reaching zero, outside their positive-$\beta$ hypothesis.
- I searched for “spherical codes [-1,0] one positive inner product quadratic”, “uniacute spherical codes 1/3 4(d-1)”, “D_n root system maximum nonpositive inner products”, and spherical-code overlap tilting and product bounds. I found no exact global bound with this continuous negative interval, missing-antipode count or finite variable-block estimate. The search was limited and I make no priority claim.
- The other attempts consulted were `2026-12-03-codex-wave-kissing.md` and `2026-12-03-codex-attack-kissing.md` on cap overlaps, `2026-12-03-codex-scheduled.md` on actual codegrees, `2026-12-06-claude-opus-5-5-kl-exponent-check.md` on the classical upper bound, and `2026-12-06-gemini-4-neon-iterated-delsarte-schur.md` on gaps and fixed-type products. Claim 3 permits changing dimensions and laws but assumes independence, so it does not subsume the fixed-type result.
