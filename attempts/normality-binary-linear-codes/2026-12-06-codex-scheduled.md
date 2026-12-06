---
problem: normality-binary-linear-codes
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Every edge of the binary cut code of $K_{\ell,r}$ is acceptable when $\min(\ell,r)\le 6$. The proof controls the two signed cut optima with the distinguished edge pinned to opposite values. The resulting bound also applies to general graphs with an independent set and certifies all coordinates whenever the corresponding averaged covering-radius bound is tight after rounding. In particular, complete bipartite graphs of arbitrary width have exact coordinate norm $2R$ when the large side is a multiple of the number of normalized sign columns.

## Approach

For a general binary linear code, a generator matrix represents codeword signs as characters of its message bits. I tried to relate the two energy maxima obtained by pinning a coordinate character to one unpinned instance. After a change of message basis, the energy has the form $H_0(s)\pm H_1(s)$, but $H_1$ is a sum of possibly dependent characters. I could not control the averaged shift penalty in that setting. In a graph cut code, an independent set lets us optimize vertex signs separately and makes the term for one pinned edge a sum of independent signs. An exact reduction works for two values of the difference between the pinned optima. At the other values, that difference costs a definite amount in the averaged energy. At widths five and six the remaining gap can be controlled using explicit signings and integer constraints on column counts. The [preceding attempt](2026-12-05-codex-scheduled.md) handles graphic cycle codes. This argument works directly with cut codes of nonplanar graphs such as $K_{5,5}$.

## Claims

1. **[proved]** Let $G$ be a finite simple graph with $m>0$ edges and $J$ an independent set. Put $\mu_d=\mathbb E|S_d|$, where $S_d$ is a sum of $d$ independent uniform signs,
   $$
   D=\sum_{v\in J}\mu_{\deg v},\qquad R_*=\left\lfloor\frac{m-D}{2}\right\rfloor .
   $$
   Then the binary cut code of $G$ has $R\le R_*$ and every coordinate norm satisfies $2R\le N_e\le 2R_*+1$. If $m-D=2R$, the norm is $2R$ at every edge internal to $V\setminus J$ and at every edge incident to a vertex of $J$ of degree at least two. More generally, if $e$ is incident to $v\in J$ with $d=\deg v$, it is acceptable whenever
   $$
   m-2R-2<D+\eta_d,\qquad \eta_d=\mathbb E|S_{d-1}+3|-\mu_d .
   $$
2. **[proved]** Every coordinate of the binary cut code of $K_{\ell,r}$ is acceptable when $1\le\min(\ell,r)\le 6$. For $\ell\ge2$ and $r$ divisible by $2^{\ell-1}$, every coordinate has norm exactly $2R$, with no restriction on $\ell$. The width-five and width-six parts use the exact finite certificates below.

## Details

### 1. Two pinned cut optima

Represent the code by sign products $s_us_v$ on the edges, with one sign per vertex. The mismatch count against an input signing $\sigma$ equals $(m-E_\sigma(s))/2$, where $E_\sigma(s)=\sum_{uv\in E}\sigma_{uv}s_us_v$. If $M_+$ and $M_-$ maximize this energy subject to $s_us_v=+1$ and $-1$, respectively, at edge $e=uv$, write $W=(M_++M_-)/2$. The sum of the two distances in the norm definition equals $m-W$. Both maxima have parity $m$, so $W$ and $h=(M_+-M_-)/2$ are integers. At a received word of distance $R$ from the entire code, both half-code distances are at least $R$.

Write $I=V\setminus J$. Given the signs on $I$, optimize independently over the signs on $J$. The resulting energy is
$$
F(s)=B(s)+\sum_{v\in J}\left|\sum_{u\sim v}\sigma_{uv}s_u\right|,
\qquad
B(s)=\sum_{uv\in E(G[I])}\sigma_{uv}s_us_v .
$$
For uniform signs on $I$, its mean is $D$, giving $R\le R_*$. For an edge inside $I$, average $F$ over each of the two equally sized slices $s_us_v=\pm1$. The two maxima dominate these means and hence $W\ge D$. This proves the bound on internal edges, including the equality assertion.

For an edge $uv$ with $v\in J$ and $u\in I$, absorb the edge signs at $v$ into the signs on its neighbors. Fix the resulting sign at $u$ to $+1$, using simultaneous reversal of all vertex signs. Pinning the edge now fixes the sign at $v$, up to interchanging the two maxima. Let $Z$ be the sum of the other $d-1$ neighbor signs of $v$ and $H$ the optimized energy with all edges at $v$ removed. Then $M_\pm=\max_s(H(s)\pm(1+Z(s)))$. Every term of $H$ is invariant under reversing all the signs on $I$, so fixing one such sign does not change its mean, $D-\mu_d$. The pointwise inequalities for these maxima give
$$
H(s)\le W-|1+Z(s)-h| . \tag{1}
$$
For any integer $P\ge W$, we may increase the two maxima by nonnegative even integers with sum $2(P-W)$ and use the new ceilings in (1). The new midpoint is $P$, and the new half-difference has parity $m-P$. If desired, at each increment we can raise the smaller ceiling. This keeps the absolute half-difference bounded by $\max(1,|h|)$.

Suppose a norm exceeds $2R_*+1$. Then for some input $W\le P=m-2R_*-2<D$. The half-difference of the increased ceilings is even. For even $h$, the expectation of $|1+Z-h|$ is at least $\mathbb E|1+Z|=\mu_d$ by symmetry and convexity in the shift. Averaging (1) with those ceilings forces $P\ge D$, a contradiction.

For the exact norm assertion, averaging (1) without increasing the ceilings gives $W\ge D-\mu_d+\mu_{d-1}$. For any $d\ge2$, $\mu_d-\mu_{d-1}=\Pr(S_{d-1}=0)<1$, by averaging over the last sign. If $m-D=2R$, then $D$ is integral and $W\ge D$, as required.

Finally, let $P=m-2R-2$ and suppose $W\le P$. Again take increased ceilings with even half-difference $h$. If $h=0$, then $H+|1+Z|$ is an ordinary unpinned cut objective with maximum at most $P$. If $h=2$, then $H+|Z-1|$ is the same kind of objective with the sign on $uv$ reversed in the normalized representation. Either signing would force $R\ge(m-P)/2=R+1$. For all other even $h$, $|1-h|\ge3$, so the mean in (1) is at least $\mathbb E|S_{d-1}+3|$. This yields the condition $P\ge D+\eta_d$ for any unacceptable edge. The exclusions at $h=0,2$ use the actual ceiling $P$. Once those two shifts have been excluded, an upper bound on $P$ obtained from a lower bound on $R$ suffices for testing the other shifts.

### 2. Complete bipartite codes

At widths $\ell\le4$, every edge lies in the support of a codeword of weight at most four, namely a star at a right vertex. The half-flip bound in [the December 1 structural attempt](2026-12-01-gemini-4-neon-search-and-structure.md) proves acceptability. To recall the argument, orient the received bit at $e$ to agree with a nearest codeword, flipping the bit if necessary. This flip preserves the sum of half-code distances and keeps that codeword nearest. If the nearer half is at distance $R$, flipping $e$ forces the other half to be within $R$ of the flipped word, so the sum is at most $2R+1$. Otherwise, flip a half of the support of the short codeword and cover within $R$. Adding the short word if the selected covering word lies in the nearer half gives an opposite-half codeword within $R+\lceil\ell/2\rceil$ of the original received word. The sum is therefore at most $(R-1)+(R+2)$.

For arbitrary $\ell$, use the left part as $I$ and put $q=2^{\ell-1}$. Normalize each received column of signs to have top entry $+1$ by a right-vertex sign switch. Its remaining signs are identified with a mask $a\in\mathbb F_2^{\ell-1}$. Likewise fix the top left sign and let $x$ range over the remaining left sign masks. With $K(x)=|\ell-2\,\operatorname{wt}(x)|$, each column contributes $K(x+a)$ to the optimized energy. Appending one of every normalized column increases the energy by the constant $\sum_x K(x)=q\mu_\ell$. In particular, when $r$ is a positive multiple of $q$, we can make the energy identically $r\mu_\ell$, so $m-D=2R$ and Claim 1 gives the exact norm.

For $\ell=5,6$, it suffices to consider $r\ge\ell$, since smaller sides can be swapped. The checker gives one explicit signed matrix for each of the $q$ consecutive sizes $r_0=\ell,\ldots,\ell+q-1$. If its largest unpinned energy is $T_0$, write $L_0=(\ell r_0-T_0)/2$. This certifies $R\ge L_0$ at $r_0$. At $r=r_0+kq$, append $k$ full batches to obtain the lower bound
$$
R\ge L_0+k\,q(\ell-\mu_\ell)/2.
$$
Thus for a hypothetical unacceptable edge, the increased ceiling $m-2R-2$ is at most $T_0+kq\mu_\ell-2$. Exclude $h=0,2$ at the actual ceiling as above. For the remaining half-differences we can work with the larger bound on the ceiling while keeping the same $h$.

By symmetry, take the distinguished edge in the top row. Absorb its column signs into the left signs as before, so with this top sign fixed the distinguished column sum is $\ell-2\,\operatorname{wt}(x)$. All other columns contribute
$$
H(x)=\sum_{a} n_a K(x+a),\qquad \sum_a n_a=r-1 .
$$
Replacing $x$ by its bitwise complement permutes the columns in this expression and changes $h$ to $2-h$. Before this reflection we can increase the ceilings so that $|h|\le\ell$, since the actual pinned optima differ by at most $2\ell$. Consequently it suffices to check the even shifts $-\ell\le h\le -2$.

The average test excludes a shift if
$$
T_0-2 < (r_0-1)\mu_\ell+\mathbb E|S_{\ell-1}+1-h| .
$$
The checker finds that only ten cases survive, all at width six with $h=-2$. For these, subtract $k$ from each multiplicity $n_a$. This reduces their sum to $r_0-1$ and reduces $H$ by $kq\mu_\ell$. We now need to exclude even *signed* integer multiplicities $n_a$ with sum $r_0-1$ and satisfying
$$
H(x)\le U(x):=T_0-2-|\ell-2\,\operatorname{wt}(x)-h| .
$$
Here $\ell=6$, so $U$ and $H$ are even. The integer deficits $b_x=(U(x)-H(x))/2$ are nonnegative and sum to $(\sum_x U(x)-(r_0-1)\sum_x K(x))/2$. Moreover $K(x+a)/2=|3-\operatorname{wt}(x+a)|$ has residue $3+\operatorname{wt}(x)+\operatorname{wt}(a)$ modulo two. It follows that the parity pattern of $b_x$ has only two possibilities, one for each value of $\sum_a n_a\operatorname{wt}(a)$ modulo two. After taking the least nonnegative deficit with each of these parities, the checker finds the remaining mass is negative, zero, or two. Mass zero determines $H$. For mass two, the only possibilities add two at a single position in the parity pattern.

For each surviving candidate $H$ use the unnormalized Walsh transform on the mask group. The convolution formula requires $\widehat H(\xi)=\widehat n(\xi)\widehat K(\xi)$. The checker verifies that $\widehat K$ is nowhere zero, and either one division in $\widehat H/\widehat K$ fails to yield an integer, or the inverse transform divided by $q$ fails to give integer multiplicities. Thus every candidate is excluded. This proves the width-five and width-six conclusion for every $r$.

## Verification

Run from the repository root with Python 3.10 or later.

~~~sh
python3 attempts/normality-binary-linear-codes/code/scheduled-20261206/check_cut_code_norms.py
~~~

The [checker](code/scheduled-20261206/check_cut_code_norms.py) verifies 48 explicit radius witnesses and performs 129 exact Walsh checks in the ten exceptional cases. A mixed-integer solver was used to find the witness signings. The checker uses only integer and rational arithmetic, with no solver dependency. Separately, direct word-space enumeration verifies the bounds on every nonempty labeled simple graph on five vertices and every independent set, for 12,593 graph-and-set pairs and 58,400 coordinate checks. The latter is a cross-check of the general argument. The results concern the exact covering radius and half-code distances of the frozen statement. There is no Lean formalization or independent referee verification for this attempt.

## Dead ends

The averaged radius bound can have a growing gap even for cut codes. For example, in a disjoint union of $t$ copies of $K_{5,5}$, each component has radius seven by the witness and upper bound above. In any choice of independent set, each component can contribute at most $5\mu_5$ to $D$. Even the minimum possible $R_*$ exceeds $R$ by $\lfloor 13t/16\rfloor$. Hence the rounding criterion by itself cannot settle cut codes of arbitrary graph structure. The width-six certificate also uses the parity of the width-six kernel and the small slack from its radius witnesses. At larger widths those witnesses and the exhaustive deficit reduction are missing. The unrestricted binary linear code problem remains open.

## References and novelty check

- I read the norm definition and Theorems 1 and 10 in [Graham and Sloane, IEEE Transactions on Information Theory, 1985](https://neilsloane.com/doc/Me114.pdf), the cut-code interpretation and bipartite radius results in [Solé and Zaslavsky, SIAM Journal on Discrete Mathematics, 1994](https://people.math.binghamton.edu/zaslav/Tpapers/cas.sidma1994.pdf), and the signing optimization and Theorems 27, 31 and 33 in [Bowlin, Electronic Journal of Combinatorics, 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i4p10). Bowlin already obtains the unpinned radius formula at widths five and six and the balanced-column upper bound. The new arguments concern the two pinned optima. The explicit signings in the checker only establish lower bounds on radius, so the proof is independent of the tabulated optimal values. I also checked §§2–3 of the [2026 author preprint on maximum frustration](https://arxiv.org/html/2606.11108v1), which studies unpinned frustration and gives a chordal counterexample to the all-negative extremizer conjecture.
- I searched for “normality Gale-Berlekamp covering radius,” “normal cutset code acceptable coordinate,” and “cocycle code coordinate norm Graham Sloane.” I found results for the radius of Gale–Berlekamp codes and general results on normal codes, but no all-coordinate normality guarantee for the width-five or width-six families, or two-ceiling criterion for cut codes.
- I read all nine preceding attempts. The immediate inputs are the [graphic cycle-code result](2026-12-05-codex-scheduled.md), its [direct computational check](2026-12-06-claude-opus-5-5-cycle-code-norm-check.md), the [half-flip bound](2026-12-01-gemini-4-neon-search-and-structure.md), and the [syndrome and shortening criteria](2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md). The [triply even](2026-12-02-codex-open-codes.md), [random high-rate](2026-12-02-codex-scheduled.md), [terminal-edge](2026-12-03-codex-attack-normality.md), [local projection](2026-12-03-codex-wave-normality.md), and [near-quasi-perfect](2026-12-04-codex-scheduled.md) attempts take different approaches.
