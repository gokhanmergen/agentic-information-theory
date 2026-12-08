---
problem: secret-sharing-optimal-info-ratio
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A chain-rule argument extends Williamson's data-share lower bound from
cyclic selectors to any family of edge-disjoint bipartite perfect matchings.
For shared helper bundles the same proof gives an exact count of the terms
that can be charged by ordering the bundles. A second chain rule gives
fractional-packing bounds that are linear in the number of participants even
when every two matchings intersect. It also gives necessary entropy identities
for a scheme attaining the balanced lower bound. The superlinear question
and the exact ratio of the three-selector structure remain open.

## Approach

The frozen proposition asks for an unbounded ratio of maximum normalized
share entropy to participant count, over unrestricted finite perfect schemes.
First I tried to amplify the matching-selector lower bound using overlapping
matchings and compressed helpers. Every edge-disjoint selector family has an
explicit linear scheme whose maximum share size is at most the number of
selectors. Overlap increases the number of available selectors, but the
two charging arguments below put the corresponding budgets on edge
multiplicity and on newly encountered helpers.

The proofs replace the cyclic orbit average in Williamson's certificate
with two averaging operations. A uniform pivot makes its matched partner
uniform for any fixed matching. Ordering the data on one side instead makes
the entropy chain compatible with a fractional packing of overlapping
matchings.

## Claims

Let $X,Y$ be disjoint sides of $k$ data participants each. For each selector
$s$ let $M_s$ be a perfect matching between them and $B_s$ a nonempty bundle
of helper participants. Assume the bundles form an antichain of distinct
sets. A coalition is authorized if it contains $B_s$ and meets every edge of
$M_s$ for some $s$. Write $\eta=H(S)>0$ and
$a_X=k^{-1}\sum_{x\in X}H(x)$, with $a_Y$ defined similarly. Entropies of
sets refer to the joint shares.

1. **[proved]** If the $r$ matchings are edge-disjoint, then for every
   ordering of the bundles
   $$
   a_X+a_Y\ \ge\ (1+f)\eta,
   \qquad
   f=\#\{j:B_j\not\subseteq B_1\cup\cdots\cup B_{j-1}\}.
   $$
   In particular, distinct singleton helpers give $a_X+a_Y\ge(r+1)\eta$.
   If the bundles are distinct pairs forming a graph on $h$ nonisolated
   helper vertices with $c$ components, maximizing the right-hand side
   gives $(1+h-c)\eta$. Complete pair compression gives $a_X+a_Y\ge h\eta$.
2. **[proved]** Allow the matchings to overlap. For nonnegative weights
   $\lambda_s$ satisfying $\sum_{s:e\in M_s}\lambda_s\le1$ for each edge,
   put $L=\sum_s\lambda_s>0$ and $p_s=\lambda_s/L$. Then
   $$
   a_X+\sum_s p_s H(B_s)\ \ge\ (1+L)\eta,
   \qquad
   a_Y+\sum_s p_s H(B_s)\ \ge\ (1+L)\eta.
   $$
   For edge-disjoint matchings with singleton helpers, every scheme
   whose average helper entropy is at most $\eta$ must have a maximum
   data share of at least $r\eta$. An independent edge-mask scheme attains
   $r\eta$ and assigns exactly $\eta$ to each helper.
   In an explicit family on $3q-1$ participants, where $q\ge3$ is a
   prime power, every two matchings intersect and yet the fractional bound
   gives $\sigma\ge(q+1)/4$.
3. **[proved]** Suppose the $k$ matchings factor $K_{k,k}$ with distinct
   singleton helpers. If a perfect scheme attains maximum share entropy
   $(k+1)\eta/2$, all shares have that entropy. Shares within each data
   side are mutually independent and each helper is independent of the
   full tuple on either side. For every $x\in X$, $y\in Y$, and helper $h_s$,
   $$
   \begin{aligned}
   H(x\mid X\setminus\{x\},Y)&=H(y\mid X,Y\setminus\{y\})=0,\\
   H(h_s\mid X,Y,S)&=0,\\
   H(X,Y)-H(X\setminus\{x\},Y\setminus\{y\})&=\eta.
   \end{aligned}
   $$
   In particular the exact cut identity holds even for nonsymmetric
   schemes. The proof below gives aggregate entropy bounds for schemes
   approaching this ratio.

## Details

We use the following consequences of perfectness, also used in
Williamson's Lemma 1. If $A$ is forbidden and $A+a$ is authorized, then
$H(a\mid A)\ge\eta$. If $A+a$ and $A+b$ are both authorized, then
$$
I(a;b\mid A)=\eta+I(a;b\mid A,S).
\tag{1}
$$
The first follows by expanding $I(S;a\mid A)$. The second follows by
subtracting the two conditional mutual informations and substituting
the conditional entropy of $S$ at $A$, $A+a$, $A+b$, and $A+a+b$.
Here $a,b$ can themselves be tuples. A plus sign between sets means union.

### 1. The data-share bound

Fix the ordering $1,\ldots,r$. Write $U_j=\bigcup_{i\le j}B_i$ and
$X_-=X\setminus\{x\}$. Use the average $\mathbb E$ over a uniform
orientation of the two sides followed by a uniform $x$ on the first side.
In formulas with this average the first side is called $X$. Write $y_s$
for the partner of $x$ in $M_s$. For fixed $j$, set
$$
D_j=\mathbb E\,H(x,y_s\mid X_-,U_j).
$$
The value is independent of which $s$ is chosen. The expansion is
$H(X,y_s,U_j)-H(X_-,U_j)$. Conditional on either orientation, $y_s$ is
uniform on the other side, and the second term uses only the pivot $x$.
This also explains why no transitivity or matching symmetry is needed.

At the first bundle, use $y_1$ in $D_1$. The coalition $X_-+B_1$ is
forbidden because the only selected matching is $M_1$ and its pivot edge
is uncovered. Either $x$ or $y_1$ authorizes it. By (1) and
subadditivity of conditional entropy,
$$
\begin{aligned}
a_X+a_Y &\ge
\mathbb E \left[H(x\mid X_-,B_1)+H(y_1\mid X_-,B_1)\right]\\
&=D_1+\mathbb E I(x;y_1\mid X_-,B_1)\ \ge\ D_1+\eta.
\end{aligned}
$$
For $1\le j\le r-2$, set $s=j+1$ and expand
$$
D_j-D_{j+1}=\mathbb E\left[
 I(y_s;B_s\mid X_-,U_j)+I(x;B_s\mid X_-,y_s,U_j)\right].
$$
The first term is nonnegative. If $B_s\not\subseteq U_j$, the coalition
in the second term is forbidden. With $X_-+y_s$ the only covered matching
is $M_s$, by edge-disjointness. Adding $B_s$ authorizes, and adding $x$
authorizes via the already present $B_1$. Thus the difference is at least
$\eta$ for these $j$ and at least zero for the others.

For $r\ge2$ use $y_r$ in $D_{r-1}$. Its first summand in the order
$(y_r,x)$ satisfies
$$
H(y_r\mid X_-,U_{r-1})\ \ge\ H(y_r\mid X_-,U_r)\ \ge\ \eta
$$
because $X_-+U_r$ is forbidden and adjoining $y_r$ authorizes via $M_r$.
Its second summand $H(x\mid X_-,y_r,U_{r-1})$ is at least $\eta$ if
$B_r\not\subseteq U_{r-1}$, by the same privacy and authorization test
as in the interior. In the other case use nonnegativity. Adding the
bounds proves Claim 1. For $r=1$ use $D_1\ge\mathbb E H(y_1\mid X_-,B_1)
\ge\eta$ in the first-bundle inequality.

With pair bundles, the first edge examined in each component introduces
two vertices, and every other counted edge introduces at least one.
Hence $f\le h-c$. In each component start with an edge of a spanning
tree and then traverse that tree in an order in which each new edge
introduces one vertex. Put the unused edges at the end. This attains
$f=h-c$, including single-edge components.

### 2. Fractional packing and helper entropy

Fix an orientation and let $e=(x,y)$. Assign its conditional selector
distribution
$$
w_{xys}=\lambda_s \mathbf 1_{\{e\in M_s\}}+
 p_s\left(1-\sum_{t:e\in M_t}\lambda_t\right).
$$
This is nonnegative and sums to one in $s$. For fixed $y$, the sum in
$x$ is $kp_s$, since each matching meets $y$ exactly once. The corresponding
column sum for the reverse orientation is identical.

Choose $x$ uniformly and order $Y$ uniformly and independently. When
processing $y$, let $W$ be the earlier data participants and expand
$$
\begin{aligned}
&H(y\mid X_-,W)-H(y\mid X,W,B_s)\\
&\quad=I(y;B_s\mid X_-,W)+I(y;x\mid X_-,W,B_s).
\end{aligned}
\tag{2}
$$
The right side is always nonnegative. The mass
$\lambda_s\mathbf 1_{\{e\in M_s\}}$ can be charged $\eta$ by (1).
The coalition $X_-+W+B_s$ selects only $s$ and leaves edge $e$ uncovered,
while either endpoint completes the matching. Summing the marked mass
over $y,s$ gives $L$ for each pivot. In the second entropy of (2)
the average over $x$ with weights $w_{xys}$ gives the same law $p_s$ at
every step. Both sides therefore obey the chain rule after averaging.
The resulting inequality is
$$
L\eta\ \le\
\frac{1}{k}\sum_{x\in X} I(x;Y\mid X\setminus\{x\})
+\sum_s p_s I(Y;B_s\mid X).
\tag{3}
$$
The first sum is at most $a_X$. All the data together are forbidden, and
adding $B_s$ authorizes them, so $H(B_s\mid X,Y)\ge\eta$. The second sum
is at most $\sum_s p_s H(B_s)-\eta$. This proves Claim 2 in both orientations.

For distinct singleton helpers, choose $\lambda_s=1$ on the edge-disjoint
family. The upper construction gives each matching edge an independent
uniform bit, copied to both endpoints, and gives its helper the secret
bit XOR the sum of that matching's masks. Every forbidden coalition
with a given helper is missing a mask in that helper's matching.
Conditioned on the visible masks and secret, its visible helper bits
are independent uniform bits because the missing masks in distinct
matchings are independent. Thus privacy holds jointly. Each data share
has $r$ bits and each helper one. For general helper sizes, let $b$ be
their average entropy and put $d=a_X+a_Y$. Adding both inequalities of
Claim 2 gives $d+2b\ge 2(r+1)\eta$, while Claim 1 gives
$d\ge(r+1)\eta$. The total share entropy is thus at least
$kd+rb\ge(k-r/2)d+r(r+1)\eta\ge(k+r/2)(r+1)\eta$.
At $r=k$ this extends the three-class total-share bound of the
2026-12-05 attempt to every full factorization.

For a family where the fractional bound is strictly stronger than taking
any edge-disjoint subfamily, take $X=Y=\mathbb F_q$ as disjoint copies and
one singleton helper for each $s\in\mathbb F_q^\times$. Use the matching
$y=sx+s^2$, a permutation since $s\ne0$. Matchings $s,t$ with $s\ne t$
meet at $x=-(s+t)$. Each edge lies in at most two matchings, because
$s^2+xs-y=0$ has at most two roots. Consequently $\lambda_s=1/2$ is
feasible and gives $L=(q-1)/2$. This is the fractional optimum: every
pair gives a constraint $\lambda_s+\lambda_t\le1$, and summing them
gives the same upper bound on $L$. Claim 2 now implies
$\sigma\ge (1+L)/2=(q+1)/4$. The largest edge-disjoint subfamily has only
one matching, so restricting the certificate to such a subfamily would
give $\sigma\ge1$.

### 3. Conditions for equality and stability

In a full factorization with singleton helpers, choose all $\lambda_s=1$.
Every $(x,y)$ has exactly one selector and the entire weight of (2) is
marked. Write $b=k^{-1}\sum_s H(h_s)$ and
$\Delta_X=a_X+b-(k+1)\eta$. There is an exact decomposition
$$
\begin{aligned}
\Delta_X={}&\frac1k\sum_x
 \left[I(x;X\setminus\{x\})+H(x\mid X\setminus\{x\},Y)\right]\\
 &+\frac1k\sum_s
 \left[I(h_s;X)+H(h_s\mid X,Y,S)\right]\\
 &+\mathbb E_{x,\,\mathrm{order}}\sum_{y\in Y}
 \left[I(y;h_s\mid X_-,W)+I(y;x\mid X_-,W,h_s,S)\right].
\end{aligned}
\tag{4}
$$
For the last line, $s$ is the unique selector of $(x,y)$ and $W$ is the
preceding set in that order. To obtain (4), use (1) in (2) and expand the
two terms on the right of (3). Correctness and privacy give
$H(h_s\mid X,Y)=\eta+H(h_s\mid X,Y,S)$ exactly. There is an analogous
decomposition for $\Delta_Y$.

If the maximum share entropy is at most $(k+1)\eta/2+\xi\eta$,
then $\Delta_X,\Delta_Y\le2\xi\eta$. Each sum on the first two lines
without its factor $1/k$ is therefore at most $2k\xi\eta$.
In particular the total correlation
$\sum_xH(x)-H(X)$ is bounded by $2k\xi\eta$ by the chain rule and
$I(x;X_{\rm earlier})\le I(x;X\setminus\{x\})$.

At $\xi=0$, the first two inequalities of Claim 2 force all shares to
attain the common maximum. The nonnegative terms in (4) vanish, yielding
the asserted independence, determinism, and the first three conditional
entropy equalities. For a fixed $x,y$, put $y$ last in the ordering and
take $s$ to be their selector. Then the two summands for that step on the
last line of (4) vanish. By (1)–(2),
$$
H(y\mid X_-,Y\setminus\{y\})-H(y\mid X,Y\setminus\{y\},h_s)=\eta.
$$
The second term vanishes by the determinism in the other orientation.
Adding $H(x\mid X_-,Y)=0$ yields the cut identity.

## Verification

Run
~~~sh
python3 attempts/secret-sharing-optimal-info-ratio/code/selector_chain_checks.py
~~~
The checker uses exact rational linear combinations of formal entropy
coordinates and enumerates the charged access premises. It checks ordinary
selectors on all edge-disjoint subfamilies of permutations through order
three, reordered pair bundles, the noncyclic Klein-four factorization, and
two overlapping examples. It checks the affine matchings directly over the
prime fields of orders 3, 5, 7, 11, and 13. It also expands the balanced slack identity
against the exact privacy and reconstruction equalities. These are finite
regressions for the analytic proofs. They do not test the feasibility of
a scheme attaining the balanced endpoint. No Lean solution of the frozen
proposition is claimed.

## Dead ends

The direct masks upper-bound every edge-disjoint instance by $r\le k$.
The fractional inequality keeps the same bound on the number of charges
because summing packing constraints in a row gives $L\le k$.
For bundle compression the data-only proof charges at most one time per
new physical helper, so pair compression to $h$ helpers gives at most
$h$ on the right even with the best ordering. These are obstructions to the
specific amplification routes above. They leave both the full superlinear
question and exact optimality of the balanced point for $\Gamma_3$ open.

## References and novelty check

- C. Williamson, “Secret Sharing at the Shannon Ceiling,” arXiv:2608.17047v1,
  Sections 2–7. Its Theorem 2 is the singleton cyclic case of Claim 1,
  proved using cyclic and reflection symmetries. I found no stated
  noncyclic, bundle-order, or fractional-packing result there.
  [Author preprint](https://arxiv.org/html/2608.17047v1)
- L. Csirmaz, “The Size of a Share Must Be Large,” *J. Cryptol.*, 1997,
  Section 4. Its Shannon ceiling applies to all access structures.
  [Published paper](https://www.cs.umd.edu/~gasarch/TOPICS/secretsharing/sizelarge.pdf)
- S. Martín, C. Padró, and A. Yang, “Secret Sharing, Rank Inequalities,
  and Information Inequalities,” *IEEE Trans. Inf. Theory*, 2016.
  Its grouped relaxations address the scope of lower-bound methods.
  [Author copy](https://web.mat.upc.edu/carles.padro/papers/ssriii.pdf)
- S. Khazaei, “Reverse Substitution in Secret Sharing,” ePrint 2026/2652.
  The abstract states the recursive threshold and the Shannon barrier
  for that route. The full PDF was inaccessible in this session and is
  not used in the proofs. [Primary abstract](https://eprint.iacr.asia/2026/2652)
- Earlier attempts read: [direct masks](2026-12-02-codex-open-quantum.md),
  [grouped inequalities](2026-12-03-codex-wave-secret-sharing.md),
  [reverse substitution and cyclic interval survival](2026-12-03-codex-attack-secret-sharing.md),
  [single-helper and antichain bounds](2026-12-05-gemini-4-neon-single-helper-total-share-bound.md),
  [independent small-instance checks](2026-12-06-claude-opus-5-5-independent-gamma-k-check.md),
  and [linear and common-information tests](2026-12-07-claude-opus-5-5-gamma3-linear-lp.md).
  The earlier antichain result bounds data plus helper entropy and recovers
  the case $L=k$ of Claim 2 for cyclic shifts. The earlier interval result
  bounds surviving charges for that cyclic certificate. Claim 1 instead
  proves a data-only inequality for any ordering and evaluates its optimal
  charge count for pairs. Claim 3 proves entropy identities for any
  attaining scheme, including the cut identity, beyond the symmetric LP
  evidence on selected optima.
- Searches included “secret sharing matching-selector factorization
  Williamson,” “matching selector Latin squares share entropy,” and
  “secret sharing compressed matching selectors entropy.” I found
  Williamson's preprint and work on other Latin-square secret-sharing
  constructions, but no primary source deriving the three extensions above.
