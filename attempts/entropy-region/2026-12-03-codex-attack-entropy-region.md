---
problem: entropy-region
date: 2026-12-03
attempter: codex-attack-entropy-region
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

On the normalized four-variable conditional Ingleton slice, a finite outer description using polynomials of degree at most $D$ has an optimal approximation order of $x^{D-1}$, while the actual positive height is exponentially small in $1/x$. A uniform determinant bound quantifies the failure of all copy programs with a bounded number of auxiliary variables. In the other direction, the cyclic Vandermonde construction and all its conic mixtures obey a superlinear bound on their logarithmic height. The latest progression-free lower construction gives a numerical upper bound on the quadratic constant for that family.

## Approach

The frozen semialgebraicity question already has a kernel-checked negative answer [2]. I investigated the stronger explicit characterization from both sides of its proof. The polynomial sign argument can give a sharp degree-dependent obstruction, and the sparse integer rows of copy programs give a uniform quantitative version at degree one. For the inner construction I asked whether convex mixtures of the existing incidence family can approach the exponential copy-lemma envelope.

Use base-2 logs unless indicated. Write $v=-\mathrm{Ing}_{AB}$ and $P=I(A;C|B)+I(B;C|A)+I(A;D|B)+I(B;D|A)$. Use the linear five-parameter profile $h(f,\ell,m,\delta,v)$ of [2], where $P=4\delta$. Write $L=\ell+m$. In bitmask order of subsets of $A,B,C,D$, its nonempty coordinates are specified by

| masks | value |
|---|---|
| 1, 2 | $2f+L$ |
| 3 | $2f+2L+3\delta+v$ |
| 4, 8 | $f+m$ |
| 5, 6, 9, 10 | $2f+L+m$ |
| 12 | $2f+2m-\delta$ |
| 13, 14 | $2f+L+2m-\delta$ |
| 7, 11, 15 | $2f+2L+m+2\delta+v$ |

Set $h_x(y)=h(1/2,1,1,xy/4,y)$. Write $B(x)$ for the supremum of $y\ge0$ for which $h_x(y)$ is almost entropic. Results from [2] used below are that $h_x(0)$ is almost entropic, every $x>0$ has $B(x)>0$, and the incidence counts yield the stated weight vector in Claim 3. The earlier copy-lemma certificate and augmentation attempts [1, 3] address different bounds.

## Claims

1. **[proved]** Fix $D\ge1$. For every set $S$ given by a finite Boolean formula in signs of entropy-coordinate polynomials of degree at most $D$, if $S$ contains the almost-entropic slice, then $h_x(c x^{D-1})\in S$ for some $c>0$ and all sufficiently small $x>0$. This power is attained by a single polynomial outer inequality on the slice. The exact upper envelope of the symmetrized Dougherty–Freiling–Zeger Theorem 10 family on the slice is
   $$B_{10}(1/t)=\frac{t\,2^{-\lfloor 2t\rfloor}}{1+\{2t\}},\qquad t\ge1.$$
   In particular the true profile satisfies $-\log B(1/t)\ge 2t-\log t+O(1)$.
2. **[proved]** Take the intersection of the projected Shannon cones with copy constraints for every finite standard conditional-copy program on at most $N\ge4$ variables, including the original four. Each projected cone is exactly the linear relaxation for that program. Their intersection contains $h_0(2^{-2^N-1})$. It also contains $h_x(c_0 2^{-2^N-1})$ for $0<x\le1$ with an absolute $c_0>0$ independent of $N$. Consequently a fixed finite variable limit cannot certify conditional Ingleton on this slice, and attaining the scale of the Theorem 10 envelope at $x=1/t$ requires $N\ge\log_2 t-O(1)$.
3. **[proved]** Let $\mathcal K$ be the closed conic hull of the neutral fixtures of [2] and all of its Vandermonde incidence tables based on progression-free sets of size $s\ge2$ in odd cyclic groups of order $M$, with field size $q\ge M$. Let $B_{\mathcal K}(x)$ denote the profile height restricted to $\mathcal K$. For sufficiently large $t$,
   $$
   c\,\frac{t^{6/5}}{(\log t)^{1/5}}
      \le -\log B_{\mathcal K}(1/t) \le (108.74+o(1))t^2,
   $$
   where the lower bound uses Raghavan [6, v3, Theorem 1.4] and the upper bound uses Elsholtz–Roth [7, v1, Theorem 1.2]. With the published Kelley–Meka bound [5], the left side can be replaced by $c't^{12/11}$. The right side holds for the full cone as well. The superlinear bound concerns the specified construction family and its mixtures.

## Details

### 1. Sharp polynomial degree and the exact DFZ envelope

The restricted profile has the form $h_x(y)=h_0+y a+xy b$ for fixed vectors. Substituting it in a polynomial of degree at most $D$ gives a polynomial $\sum_{j=0}^D a_j(x)y^j$, where $\deg a_j\le j$. If it is identically zero its sign is fixed. Otherwise let $k$ be the first index with $a_k$ nonzero. For every sufficiently small $x>0$, the sign of $a_k(x)$ is constant and $|a_k(x)|\ge c_1 x^k$, because the vanishing order at zero is at most $k$. If $k<D$, the higher terms after factoring out $y^k$ are bounded in magnitude by $c_2y$ on $0\le x,y\le1$. Thus the sign of the whole polynomial at every $0<y\le c_3 x^{D-1}$ is the first coefficient's sign. If $k=D$ there are no higher terms. Take the minimum of the positive constants and neighborhoods for the finitely many polynomials. The Boolean formula then has constant truth value over that interval at each fixed $x$. The interval contains positive almost-entropic points since the ray contains one and the cone is convex with the zero-height point. Hence the claimed endpoint lies in $S$.

For the exact copy-lemma envelope, write $k=s-1$ in [4, Theorem 10], and average the inequalities with $C,D$ exchanged. On the profile the coefficient of $P$ after averaging is $(k-1)2^{k-1}+1/2$, and $I(A;B|C)=I(A;B|D)=f-2\delta-v$. The resulting inequality simplifies to
$$v\le 2^{-k}f+\frac{k-1}{2}P\qquad(k\ge0).$$
At $P=v/t$ and $f=1/2$, the nonvacuous bound minimizes $t 2^{-k}/(2t+1-k)$ over integers $0\le k<2t+1$. Put $u=2t+1-k$. The function $2^u/u$ at two successive lattice points decreases when advancing from $u<1$ to $u+1$, and increases when advancing from $u>1$ to $u+1$. The minimum has $u=1+\{2t\}$, with a tie at integral $2t$. This gives the exact formula for this family of inequalities. For the sharpness of the degree exponent, the bound and $I(A;B|C)\ge0$ give a finite $K_D$ with $B(x)\le K_D x^{D-1}$ for all $x>0$. In entropy coordinates the outer inequality $V^D\le K_D P^{D-1}$ has degree $D$, where $V$ is the linear Ingleton violation. On the positive-height slice this gives exactly $y\le K_D x^{D-1}$, and at zero height it holds as well. For $D=1$ read $P^0$ as $1$.

### 2. A uniform obstruction over all bounded-size copy programs

Fix one conditional-copy program with $j\le N$ total variables. Its exact linear relaxation consists of the elemental Shannon inequalities and equalities matching copied marginal entropy coordinates and imposing conditional independence of each copy from the existing variables given the prescribed conditioning variables. This extends entropic points by actual conditional copies. Its projection is a closed polyhedral cone, so also contains every almost-entropic vector. Add the affine constraints for the profile with the first three weights fixed and restrict to $P,v\ge0$. The projection to $(P,v)$ is a polyhedron. If it had no point $(0,v>0)$, every one of its finitely many generators in a vertex-and-recession representation would either have positive $P$ or zero $v$. In that case all its points would satisfy $v\le cP$ for some finite $c$. The known almost-entropic points on every positive ray contradict this. Thus the section $P=0$ has a positive feasible $v$ in the original extended linear program.

At $P=0$, use its $2^j-1$ nonempty joint entropy variables and the coordinate $v$ as the unknowns. The matrix is integral, and the right-hand sides belong to $(1/2)\mathbb Z$. Each row has Euclidean norm at most 2. This uses the four distinct terms of elemental or copy conditional mutual information, the two terms of entropy matching, and the profile equalities $h_S=a_S+b_Sv$ with $b_S\in\{0,1\}$. A vacuous conditional independence with an empty tuple can be discarded. The feasible polyhedron is pointed since each entropy coordinate and $v$ is nonnegative. Maximizing $v$ is bounded by $I(A;B|C)=1/2-v\ge0$. It therefore attains a positive maximum at a vertex. A full-rank active system and Cramer's rule give $v=a/(2\det M)$ for an integer $a\ne0$. Hadamard bounds $|\det M|\le2^{2^j}$. The zero-height point extends and convexity supplies every height from zero up to $2^{-2^N-1}$, for every program separately. The extensions need not coincide across programs.

Fix a positive almost-entropic point $h_1(y_1)$ on the ray $P=v$. The segment between it and the common $x=0$ point is in all the projections, and meets each ray $P=xv$ with $0\le x\le1$ at height at least $\min(y_1,2^{-2^N-1})$. Convexity with the neutral point lowers this to $c_0 2^{-2^N-1}$ for $c_0=\min(y_1,1)$. Comparison with Claim 1 gives the lower bound on $N$. This argument controls the total number of labeled variables used in each extended linear program. An inductive proof can invoke lower-order inequalities as black boxes, which requires a separate count if converted to one joint extension.

### 3. The limit of cyclic Vandermonde mixtures

For an admissible label set $S\subseteq\mathbb Z_M$, let $L=\log M$, $\Delta=L-\log s$, and take $q\ge M$ a prime power. The Vandermonde table in [2] has
$$
(f,\ell,m,\delta,v)=((s-1)\log q,\log q-L,L,\Delta,L-3\Delta+\log(1-1/q)).
$$
The only label properties used to obtain its counts are injectivity of the two endpoint tags and uniqueness of their common direction. Since $M$ is odd, a compatible tag pair determines the label midpoint, and progression freedom implies that the two sets of included directions have exactly one common index. The Vandermonde embedding in dimension $2s-1$ gives two $s$-dimensional spans whose intersection is exactly that direction. The regular marginal counts of [2] apply for every such $S$. In particular $P=4\Delta>0$ and $f\ge (s-1)L$.

View $S$ as an integer progression-free set of size $s$ in an interval of length $M$. Raghavan [6, Theorem 1.4] gives $\Delta\ge c L^{1/6}/(\log L)^{1/6}$ for large $L$. Any table with positive $v$ and $v/P\ge t$ therefore satisfies
$$L\ge c_1t^{6/5}(\log t)^{-1/5}.$$
Indeed, the ratio is bounded by $C L^{5/6}(\log L)^{1/6}$, and for $L\le t^{6/5}$ substitute the resulting bound on $\log L$ before rearranging. The alternative $L>t^{6/5}$ already suffices. Small $M$ cannot have an unbounded ratio because $s<M$ and $v\le L$. Also $4t\Delta\le v\le L-3\Delta$ implies $s\ge 2^{L(1-1/(4t+3))}$. Hence $v/f\le1/(s-1)\le C_2\exp[-c_2t^{6/5}(\log t)^{-1/5}]$. With the published $1/12$ progression exponent of [5], the same argument gives $L\ge c_3 t^{12/11}$.

The bound survives arbitrary conic mixtures. If $v>0$ and $v/P\ge t$, write the weighted contributions as $v_i,P_i,f_i$. Positive contributions with $v_i/P_i<t/2$ total at most $(t/2)\sum_iP_i\le v/2$. Zero or negative contributions cannot supply any of the rest. Thus at least $v/2$ comes from tables with ratio at least $t/2$, whose combined contribution is bounded by the corresponding exponential factor times $\sum_i f_i$. On the normalized slice this sum is $1/2$. For a limit point with $v>0$ and $P=v/t$, apply the same bound to approaching mixtures with ratio at least $t/2$ and $f$ approaching $1/2$. This proves the lower bound on the negative logarithm for the closed cone. The neutral fixtures have $P=v=0$ and nonnegative $f$.

For the reverse direction, Elsholtz–Roth [7, Theorem 1.2] give, for all sufficiently large $J$, integer progression-free sets of size at least $J2^{-(b+o(1))\sqrt{\log J}}$ with $b<2.60685$. Embed an interval of length $J$ in an odd cyclic group of size $M=2J+1$ so no progression wraps. Take $q$ prime between $M$ and $2M$. For fixed $b'>b$, choose $J$ so $\log M=(16(b')^2+o(1))t^2$. The table then has $\Delta\le(b+o(1))\sqrt L$, $v=L-O(\sqrt L)$, and $v/P>t$ for all large $t$. Scale all weights by $1/(2f)$ and pad the $\ell$ and $m$ coordinates to one with neutral fixtures. This is possible since $f\ge\log q\ge\max\{\ell,m\}$. The resulting height $y=v/(2f)$ obeys $-\log y\le L+O(1)$, using $s\le M$, $q<2M$ and $v\sim L$. To obtain the exact ratio $t$, combine this point with any fixed normalized positive table of finite ratio. The resulting height is at least the smaller of the two heights, and hence satisfies the same asymptotic lower bound on $y$. Let $b'\downarrow b$ and use $16(2.60685)^2<108.74$.

## Verification

Checked the support formulas against [2], including bits normalization, and checked the $s-1$ indexing and the $C,D$ symmetrization against [4, Theorem 10]. The homogeneous inequality in Claim 1 concerns outer approximation on the affine profile. The determinant proof counts the full copy extension, and the mixtures argument uses nonnegativity of all penalties before passing to closure. For [6] I used the explicit theorem in the v3 text and its rearrangement $\log M=O(\Delta^6\log\Delta)$. The abstract of the same version states a weaker logarithmic factor. The bounds using [6] and [7] depend on their unrefereed results. The published [5] suffices for a weaker superlinear obstruction.

## Dead ends

The bound from progression-free sets constrains tables with the specified cyclic labels and Vandermonde dimensions. It yields no necessary condition for a general distribution close to the conditional Ingleton face. Likewise the determinant proof does not control an unbounded sequence of copy programs, and the exact envelope of Theorem 10 supplies one outer family. These approaches leave the true asymptotic exponent and an explicit description of the four-variable cone open.

## Novelty check and references

I checked the source for each of the existing outer and inner ingredients, the bounded-program computations in [8], and searches for “conditional Ingleton copy complexity auxiliary variables,” “normalized entropy slice bounded degree polynomial description,” and “Vandermonde entropy 3-progression-free quantitative stability.” The exact degree tradeoff, the uniform all-program bound, and the obstruction across conic mixtures are the additions. The hypothesis `tropical-geometry-non-shannon-cone-boundary.md` anticipated a progression-free obstruction but did not derive one for mixtures. A progression-free density upper bound restricts the incidence construction, and the density lower bound gives the opposite direction.

- [1] `2026-07-19-claude-fable-5-zy-baseline.md` and `2026-07-23-claude-scheduled.md`, base Shannon and finite-copy certificates.
- [2] `2026-11-29-claude-opus-5-5-lefttosolve-nonsemialgebraic.md`, `lean/InfoTheory/Solutions/EntropyRegionSupport/LTSDisproof.lean`, definitions `profile`, `cell`, `weights`, and theorem `EntropyVandermonde.geometry`.
- [3] `2026-12-02-codex-open-entropy.md`, Ingleton augmentation.
- [4] R. Dougherty, C. Freiling, and K. Zeger, “Non-Shannon information inequalities in four random variables,” arXiv:1104.3602, Theorem 10. [Author version](https://arxiv.org/abs/1104.3602).
- [5] T. F. Bloom and O. Sisask, “The Kelley–Meka bounds for sets free of three-term arithmetic progressions,” *Essent. Number Theory*, vol. 2, pp. 15–44, 2023. [Published version](https://msp.org/ent/2023/2-1/ent-v2-n1-p02-p.pdf).
- [6] R. Raghavan, “Improved bounds for 3-progressions,” arXiv:2603.27045v3, May 2026, Theorem 1.4. [Author version](https://arxiv.org/html/2603.27045v3).
- [7] C. Elsholtz and A. Roth, “A tower of reducible sets and new lower bounds for three-term progression-free sets in $\mathbb F_p^n$ and in the integers,” arXiv:2611.40206v1, Nov. 2026, Theorem 1.2. [Author version](https://arxiv.org/html/2611.40206v1).
- [8] J. Chang, “Improved bounds on the Ingleton score of four random variables,” arXiv:2610.05168v1, Oct. 2026, Sections V–VIII. [Author version](https://arxiv.org/html/2610.05168v1).
