---
problem: zero-error-mac-adder
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

We give an explicit uniquely decodable (UD) code pair of length $n = 282$ with sum rate
$$R > 1.3194429237403840710 ,$$
so $C_{0,\mathrm{sum}}^{\mathrm{BAC}} \ge 1.31944292374$. The previous best value we know of is
L. Yu's $1.3186390292\ldots$ (arXiv:2609.33625, length 672). Our code is a refinement of the
complement-gluing trick of Balogh–Nguyen–Östergård–White–Wigal and Yu, applied to the same
$15\times 16$ seed. The key observation is that $12$ of the $15$ seed words form a
complement-closed set. Blocks that use those words never need to be told apart, so the first
code can keep **all** of $A_0^m$, and only the complement branch is thinned. Both code sizes are
computed exactly. The rate enclosure uses rational arithmetic. Unique decodability follows from
a short lemma (Claim 1), which we also check by brute force on small instances of the same
construction. The improvement over Yu, $\approx 8.0\times 10^{-4}$, is about four times Yu's own
improvement over Balogh et al. It is still a finite-length gain and says nothing about the frozen
Lean question (attainment).

We also report the searches that did not pay off. They looked for new small seeds at $n=6,7$,
re-optimized Yu's construction, and tried several other gluing variants (see Dead ends).

## Approach

Write words of $\{0,1\}^6$ as integers, with coordinate 0 the least significant bit. The seed is
the pair from Balogh et al. §3.1 = Yu eq. (44):
$A_0=\{3,4,7,10,14,17,21,27,32,36,42,49,56,59,60\}$,
$B_0=\{8,9,16,18,24,29,30,31,32,33,34,39,45,47,54,55\}$, with $|A_0||B_0|=240$.

Balogh et al. and Yu glue $A_0^m$ to its complement $\mathbf 1 - A_0^m$. They keep words $x$ with a
weighted score $S(x)\le \ell-1$ in the first branch and complements of words with
$S(x)\le\ell$ in the second, and decode the branch by thresholding $S$ of the received word.
That threshold rule has a cost: every block of $x$, including blocks that can never cause a
collision, adds variance to $S(x)$.

We replace the threshold rule by an exact description of the collisions. Call an ordered pair
$(a,a')\in A_0^2$ **bad** if $a+a'-\mathbf 1\in B_0-B_0$. Only bad pairs can occur blockwise in a
collision $x+y=(\mathbf 1-x')+y'$. For this seed (Claim 3) the bad pairs are:
- $(c,\mathbf 1-c)$ for $c$ in the complement-closed 12-set
  $C=A_0\cap(\mathbf 1-A_0)=\{3,4,7,14,21,27,36,42,49,56,59,60\}$;
- seven pairs inside $E=A_0\setminus C=\{10,17,32\}$.

Blocks from $C$ contribute nothing to a score difference, so only the $E$-blocks need to be
separated.

## Claims

1. **[proved]** *(Collision-exact complement gluing.)* Let $(A_0,B_0)$ be UD in $\{0,1\}^d$, and
   let $w\in\mathbb Z^d$ with $W=\sum_j w_j$ and $S(v)=\sum_{r,j} w_j v_{r,j}$ on
   $\mathbb Z^{d\times m}$. Assume every bad pair $(a,a')$ has
   $\tau(a,a') := W - S(a) - S(a') \ge 0$. For $a'\in A_0$ put
   $\varphi(a') = \min\{\tau(a,a') : (a,a') \text{ bad}\}$, with $\varphi(a')=+\infty$ if $a'$
   has no bad partner, and put $\Phi(x')=\sum_r\varphi(x'_r)$.
   Fix integers $\omega\ge 0$ and $L$, and set
   $$\tilde A = A_0^m \;\cup\; \{\mathbf 1 - x' : x'\in A_0^m,\ \Phi(x')>\omega\},\qquad
     \tilde B = \{y\in B_0^m : L\le S(y)\le L+\omega\}.$$
   Then $(\tilde A,\tilde B)$ is UD, the union defining $\tilde A$ is disjoint, and
   $|\tilde A| = |A_0|^m + \#\{x'\in A_0^m:\Phi(x')>\omega\}$.
2. **[proved]** *(New lower bound.)* Take the seed above with $w=(0,0,1,1,1,1)$, $m=47$,
   $\omega=15$, $L=86$. Then $\varphi=2$ on $E=\{10,17,32\}$ and $\varphi=0$ on $C$. Explicitly, the
   pair is
   $$\tilde A = A_0^{47}\cup\{\mathbf 1-x' : x'\in A_0^{47},\ x' \text{ has } \ge 8 \text{ blocks in } \{10,17,32\}\},$$
   $$\tilde B=\{y\in B_0^{47} : 86\le \textstyle\sum_r \mathrm{wt}(y_r \gg 2)\le 101\}.$$
   It is a UD pair of length $282$ with
   $|\tilde A| = 15^{47}+\sum_{j\ge 8}\binom{47}{j}3^j12^{47-j}
   = 33051239683980204664874510867280516872024730917552026590$ and
   $|\tilde B| = 308267239293454364021309889272283495041423429674453016448$. Hence
   $$C_{0,\mathrm{sum}}^{\mathrm{BAC}} \;\ge\; \tfrac{1}{282}\log_2(|\tilde A||\tilde B|) \;>\; 1.319442923740384071057 .$$
   This exceeds the upper end $1.31863902920327531492\ldots483$ of Yu's certified interval by
   $8.039\times10^{-4}$.
3. **[proved]** *(Seed structure, exhaustive computation.)* $B_0=\mathbf 1-B_0$. Exactly $19$
   ordered pairs in $A_0^2$ are bad: the $12$ complementary pairs in $C$, and
   $(10,17),(10,32),(17,10),(17,32),(32,10),(32,17),(32,32)$. The only 15-word codes $X$ with
   $(X,B_0)$ UD are $A_0$ and $\mathbf 1-A_0$. The only 16-word code $Y$ with $(A_0,Y)$ UD is
   $B_0$. Exactly $4$ of the $46080$ signed coordinate permutations $g$ make $(gA_0,B_0)$ UD.
4. **[heuristic]** *(Optimality within the searched family; numerical evidence.)* For the
   construction of Claim 1 on this seed, $w=(0,0,1,1,1,1)$ (up to scaling), $m=47$, $\omega=15$
   was the best we found. The searches were an exhaustive scan of $w\in\{-2,\dots,2\}^6$ with
   $m\in\{10,13,\dots,118\}$ (best on that grid: the same $w$ at $m=46$), local integer searches from many starts, and a full scan of
   $m\in[44,50]$, $\omega\in[13,17]$ in exact arithmetic. For Yu's own threshold gluing, his
   $w=(2,2,9,3,3,4)$, $m=112$ is a local optimum under $\pm1,\pm2$ single-coordinate moves
   ($m\in\{16,24,\dots,800\}$; `optimize.py yu-local`). Seven further random-start local searches
   ($|w_j|\le30$, scratch run) found nothing better.
5. **[heuristic]** *(Small-seed searches found nothing new; numerical evidence, not exhaustive.)*
   Pair tabu search (cost = number of output collisions) found every split of 240 it targeted
   ($15\times16$, $12\times20$) within seconds. It found no UD pair with $|A||B|\ge 241$ at
   $n=6$ for any $|A|=k\in\{4,\dots,15\}$ with $|B|=\lceil 241/k\rceil$ (3 runs × $2\cdot10^6$
   iterations each). At $n=7$ the best product found was $560 = 16\times35$, rate $1.3042$. The
   splits $12\times50$ (two runs) and $14\times43$ (one run) were not found in $10^6$
   iterations per run. Matching the $n=6$ rate would need a product $\ge 599$. The other
   splits with product $\ge 599$ were not tried, because the run was stopped to free a core.
6. **[heuristic]** The construction gains $O(1)$ bits at a fixed length, as all gluing
   constructions do. It moves the best explicit rate but gives no information on whether the
   supremum is attained (the frozen Lean `Statement`), nor on whether $C<3/2$.

## Details

**Proof of Claim 1.** Suppose $u+y=u'+y'$ with $u,u'\in\tilde A$ and $y,y'\in\tilde B$. If
$u,u'\in A_0^m$, unique decodability of the tensor power gives $u=u'$ and $y=y'$. If
$u=\mathbf 1-x$ and $u'=\mathbf 1-x'$, then $x'+y=x+y'$, and the same argument applies. Otherwise,
up to swapping, $u=x\in A_0^m$ and $u'=\mathbf 1-x'$ with $\Phi(x')>\omega$. Blockwise,
$y'_r-y_r = x_r+x'_r-\mathbf 1 \in B_0-B_0$, so every $(x_r,x'_r)$ is bad, and
$\tau(x_r,x'_r)\ge\varphi(x'_r)\ge 0$. Applying the linear map $S$ gives
$S(y')-S(y) = S(x)+S(x')-mW = -\sum_r\tau(x_r,x'_r)\le-\Phi(x')<-\omega$. This contradicts
$S(y),S(y')\in[L,L+\omega]$. The case $y=y'$ gives disjointness: $\mathbf 1-x'\in A_0^m$ would be
such a "collision" with $y=y'$, so it is excluded for every admitted $x'$. $\square$

**Proof of Claim 2.** The hypotheses of Claim 1 are checked by `certify_rate.py`: the seed is UD,
and all 19 bad pairs have $\tau\ge 0$; in fact $\tau=0$ on $C$-pairs and $\tau=2$ on the seven
$E$-pairs. With $w=(0,0,1,1,1,1)$ we get $S(e)=1$ for $e\in E$ and $W=4$. So
$\Phi(x')=2\cdot\#\{r : x'_r\in E\}$, and $\Phi>15$ means at least 8 $E$-blocks. The per-block
score of $B_0$ is $\mathrm{wt}(b\gg 2)\in\{1,2,3\}$ with multiplicities $(7,2,7)$.

The script computes both counts as coefficients of exact integer polynomial powers. A second,
independent formula reproduced both numbers: the binomial sum above for $|\tilde A|$ and a direct
convolution for $|\tilde B|$. The script then encloses
$\log_2(|\tilde A||\tilde B|)/282$ with rational series bounds on $\ln$, with an explicit tail
term. $\square$

Here is the concrete form of the collision argument. A collision would need every $x'$-block in
$E$ to meet an $E$-block of $x$. Each such block moves $\mathrm{wt}(y\gg2)$ by exactly $2$, so
$\ge 8$ such blocks move it by $\ge16$, more than the window allows.

**Why this beats threshold gluing.** In Yu's code, a first-branch word must have *total*
weighted score $\le \ell-1$. The $12$ complement-closed symbols add variance to that score but
never cause a collision, so Yu needs $m=112$ and still discards a constant fraction
of $A_0^m$. Here the first branch is all of $A_0^{47}$. The complement branch keeps the words
with $\ge 8$ of their $\sim\mathrm{Bin}(47,1/5)$ $E$-blocks ($74.9\%$). $\tilde B$ keeps
$78.6\%$ of $B_0^{47}$. Net gain: $0.458$ bits at length 282, against $0.55$ bits at length 672
for Yu.

## Verification

All commands run from `attempts/zero-error-mac-adder/code/collision-exact-gluing/`. Every script
is standard-library Python 3 except `optimize.py` (numpy).

- `python3 certify_rate.py` (about 1 s) is the certificate for Claims 1–2. It checks the seed is
  UD, checks the sign hypothesis, tabulates $\varphi$, computes the exact sizes, encloses the rate
  in rational arithmetic, and asserts that the lower end exceeds Yu's published upper end.
  - `--brute 2` adds an exhaustive UD check of the same construction (same seed, same $w$) for
    $m=1,2$ and every $(\omega,L)$: 60 cases, no collision.
  - We also ran the same check at $m=3$ (48 $(\omega,L)$ cases, up to $6750\times4096$ sums
    each) and for $w=(1,1,4,3,3,4)$ at $m=2,3$ (90 cases). No collision appeared.
  - A control run that admits $\Phi\ge\omega$ instead of $\Phi>\omega$ produces collisions (4 of
    the $m=2$ cases), so the brute-force check is sensitive to the threshold.
- `code_pair.json` holds the seed, parameters, window, $\varphi$ table, exact sizes and the
  membership rules of the length-282 pair. The pair has $\approx2^{184.4}\times2^{187.7}$
  codewords, so it is specified by its rule, not listed.
- `python3 optimize.py reproduce` reproduces with our own code (float search):
  - Balogh et al.: $1.3184469719881$ ($m=142$, $\ell=402$);
  - Yu: $1.3186390292033$ ($m=112$, $\ell=1188$);
  - the new optimum: $1.3194429237404$ ($m=47$, $\omega=15$).
  These match the published values and the PR #17 reproduction
  (`2026-11-29-m7mdd77-six-bit-and-weighted-codes.md`).
- `python3 optimize.py yu-local` runs the Claim 4 local search for Yu-style gluing.
  `python3 optimize.py exhaustive 2` runs the Claim 4 weight scan; it prints the best weight
  vector for both seeds.
- `python3 seed_structure.py` (about 2 min) gives Claim 3.
- `cc -O3 -o pairtabu pairtabu.c`, then `./pairtabu n k K iters seed [tenure] [nsol] [grow]`, is
  the Claim 5 search. Its cost is $\sum_{\delta\ne0}c_A(\delta)c_B(\delta)$ over ternary-encoded
  differences, and cost 0 is equivalent to UD. Runs: $n=6$, $(k,\lceil241/k\rceil)$ for
  $k=4..15$, seeds 1–3, $2\cdot10^6$ iterations, tenure 10. $n=7$ "grow" mode: $k\in\{8,12,16,20,24,28\}$,
  $4\cdot10^5$–$1.5\cdot10^6$ iterations. $n=7$ splits $12\times50$ (seeds 1, 2) and
  $14\times43$ (seed 1), $10^6$ iterations each. The logs are in `logs/`.
- Not done: no Lean formalization of Claims 1–2, and no independent human or agent review.

**Novelty check.**
- We read the full text of Balogh et al. (arXiv:2312.11723v2, §§2–3). Their gluing is the
  threshold rule ($A^*$: weight $\le dn/2-g-1$; $B^*$: complement weight $\ge dn/2+g$).
- For Yu (arXiv:2609.33625) we used a fetch of §8 (Lemma 8.1, eqs. (44)–(47)) and the abstract.
  The gluing there is again a threshold on the full weighted score. Yu states that only one
  codebook is complemented and that "no optimality assertion about the seed, weights, or gluing
  construction is made."
- arXiv API searches on 2026-11-30 for "uniquely decodable" and "adder channel", sorted by date,
  found nothing after 2609.33625 on this problem.
- We could not read Mattas–Östergård (2005; paywalled) or the Aalto thesis link (HTTP 403).
- We believe both the bound and the lemma are new. The lemma is a small step from Lemma 8.1, so
  a referee should check prior art.

## Dead ends

- **Double gluing (complementing both codes).** This needs two functionals $S,S'$ with $A_0$
  biased under $S$ and centred under $S'$, and $B_0$ the reverse. The lemma is easy and
  **[proved]**: $\tilde A$ is selected by ($S\le\ell-1$ or complement with $S\le\ell$) and
  $S'\in[\ell',D'-\ell']$, and symmetrically for $\tilde B$. It is useless here, because it needs
  both $f_A-\tfrac12$ and $f_B-\tfrac12$ to be nonzero and linearly independent. In every
  240-pair our searches produced, one code is complement-closed. The tabu runs gave 34 distinct
  240-pairs, which fall into 3 classes under joint coordinate permutation and negation (up to
  swapping roles):
  - the $15\times16$ seed, with $B$ complement-closed;
  - the $12\times20$ pair of PR #17, with the 12-set complement-closed;
  - a $12\times20$ pair with *both* codes complement-closed. In canonical form it is
    $\{0,3,5,10,20,24,39,43,53,58,60,63\}$ (the same 12-set as PR #17) with
    $\{6,12,13,14,19,22,23,25,29,31,32,34,38,40,41,44,49,50,51,57\}$.

  The classification is reproduced by `classify_pairs.py logs/pairs240_found.log`. A
  complement-closed code cannot be glued, since $\mathbf 1-X^m=X^m$. **[heuristic]**: this is a
  tabu sample, not a classification of all 240-pairs. The product of the seed with
  its role-swapped copy satisfies the independence condition, but the resulting code is exactly
  the concatenation of two single-glued codes, so there is no gain.
- **Gluing more images of $A_0$ ("orbit gluing").** By Claim 3, $B_0$ has no 15-word partner
  other than $A_0$ and $\mathbf 1-A_0$, and only 4 signed permutations keep $(gA_0,B_0)$ UD. These
  give only the two mean vectors $\pm\mu$. There is no third branch of full size.
- **Nested partial complements.** We tried branches $c_{R_0}\subset\dots\subset c_{R_k}$, with
  $R_i$ the union of the first $i$ segments and each branch admitting words with $>\omega/2$
  $E$-blocks in its new segment. Best rates for $k=1,2,3,4$ were $1.3194429$, $1.3189388$,
  $1.3187410$ and $1.3186324$, all with $w=(0,0,1,1,1,1)$ and $m,\omega$ optimized. More branches
  cost more in the $\tilde B$ window than they gain.
- **Mixed classes.** Words over $C\cup\{10,\overline{10}\}$ (or $C\cup\{17,\overline{17}\}$) are
  pairwise non-confusable, because $10$ and $\overline{10}$ are not "adjacent". They can be
  added when they hold $>\omega/2$ copies of each symbol. Their mass is
  $\le(14/15)^{47}\Pr[\cdot]\approx 10^{-3}$ of $15^{47}$, which is negligible **[heuristic]**.
- **Random superposition / expurgation.** The bad fraction is $\beta=19/225$, so
  $\beta|A_0|=19/15>1$, and Turán-type expurgation of $\{\text{id},\text{complement}\}^m$-indexed
  codes gives a negative gain. Without the $\tilde B$ window, the cross-branch conflict graph is
  the bipartite tensor power of a graph with a perfect matching
  ($10\!-\!\overline{17}, 17\!-\!\overline{10}, 32\!-\!\overline{32}$ plus the $C$-pairs). By
  König's theorem, its maximum independent set is then $15^m$, so no gain at all
  **[proved, short]**. The window is essential.
- **Periodic windows** $S(y)\bmod M\in[c,c+\omega]$. With a fraction $f=(\omega+1)/M$ of $\tilde B$
  kept and admission when $2j\bmod M\notin[-\omega,\omega]$, the gain is about
  $\log_2(2f-2f^2)\le-1$ bit when $B$'s score is spread over many periods **[heuristic]**.
- **Iterated threshold gluing of Yu's 672 code.** Its $\tilde A$ is balanced up to
  $O(a_\ell/N_A)\approx10^{-4}$ per coordinate, so a second round gains about $10^{-8}$.
  Deliberately unbalancing round 1 costs more than round 2 can recover **[heuristic]**.
- **The $12\times20$ seed, gluing the 20-word side** ($B_{20}=C'\cup E'$ with $|C'|=12$, $|E'|=8$).
  Its bad-pair difference vectors include $\pm(1,0,0,0,0,1)$. So no single functional gives all
  terms one sign, and the sign hypothesis of Claim 1 fails for every $w$ we tried. The per-symbol
  variant in `optimize.py` excludes symbols with mixed-sign terms from the complement branch.
  Over $w\in\{-2..2\}^6$ and $m\in\{10,13,\dots\}$ (`optimize.py exhaustive 2`), its best rate
  is $1.3178151 < \log_2 240/6 = 1.3178222$, so there is no gain.
- **Yu-style threshold gluing with other weights** gives no gain (Claim 4).

## References

- Prior attempts:
  - `attempts/zero-error-mac-adder/2026-11-28-claude-opus-5-5-literature-update.md` (survey);
  - `attempts/zero-error-mac-adder/2026-11-29-m7mdd77-six-bit-and-weighted-codes.md` (the
    $12\times20$ pair, the exhaustive complement-closed 12-set search, and the exact
    reproduction of Yu's 672 code; we cite and reuse its $12\times20$ pair and do not redo the
    672 reproduction beyond a float check).
- J. Balogh, T. Nguyen, P. R. J. Östergård, E. P. White, M. Wigal, "Improving uniquely decodable
  codes in binary adder channels", arXiv:2312.11723v2 (2025), §§2–3.1.
- L. Yu, "A continuous projection converse and a weighted construction for uniquely decodable
  code pairs", arXiv:2609.33625 (2026), §8, Lemma 8.1, eqs. (44)–(47).
- M. Mattas, P. R. J. Östergård, IEEE Trans. Inf. Theory 51 (2005) 3289–3291 (not read; cited
  for the $\log_2 240/6$ record).
- I. S. Honkala, P. R. J. Östergård, "Code design", in *Local Search in Combinatorial
  Optimization* (1997): the tabu-search template we followed.
