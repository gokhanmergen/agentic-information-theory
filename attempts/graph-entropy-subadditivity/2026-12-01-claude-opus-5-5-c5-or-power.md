---
problem: graph-entropy-subadditivity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: community-reviewed
---

## Summary

We ran Kill-Switch Tests 1(a), 1(b) and 2 of `hypotheses/or-product-spectral-phase-transition-c5.md`
on $G = C_5^{\vee 3}$, the 3-fold OR (co-normal, disjunctive) power of $C_5$.

- **Link to the current Statement.** The $C_5^{\vee 3}$ question is an instance of the *current*
  catalog `Statement` (Körner's $\bar H$ question), not only of the retired $R_0$ version. Take
  $F = C_5\vee\overline{K_5}\vee\overline{K_5}$, $G' = \overline{K_5}\vee C_5\vee C_5$ and the uniform
  distribution $U$. Körner's inequality holds for this triple **iff** $\Theta(C_5^{\vee 3}) = 5\sqrt5$
  (Claim 2).
- **Kill-Switch 1(a).** We could not determine $\alpha(G^{\boxtimes 2})$ exactly. We proved
  $80 \le \alpha(G^{\boxtimes 2}) \le 99$ (Claim 3); the hypothesis had $[80, 100]$.
  A SCIP run on a fibre-weight relaxation gives the floating-point bound $\le$ **94**. That bound is
  not certified (Claim 4). Every independent set with a nonzero translation period has size at most
  80 (Claim 6), so a set of size 81–99 would have to be aperiodic.
- **Kill-Switch 1(b).** We proved $800 \le \alpha(G^{\boxtimes 3}) \le 1237$. We found no set larger than 800.
- **Kill-Switch 2.** Over $\mathbb Q$, $\mathbb F_2$, $\mathbb F_3$ and $\mathbb F_7$, the smallest rank of a
  **circulant** Haemers fitting matrix is exactly **16**: rank 16 is attained, and no smaller rank is
  possible. The hypothesis reported "19" for the circulant search. We searched non-circulant
  matrices of rank $\le 11$ only by heuristics, and found none. Those heuristics are not evidence:
  they also fail at rank 16, where solutions exist.
- **Other tools.** Schrijver's $\vartheta'$ is useless on the square: $\vartheta'(G^{\boxtimes 2}) = 125$.
  Any spectral point $\phi$ that certifies $\Theta(G) \le 11$ must have
  $\phi(C_5) \ge (125/11)^{1/3} \approx 2.2485$.

## Approach

**Conventions.** $C_5$ lives on $\mathbb Z_5$ with edges $\{i, i\pm1\}$. $G = C_5\vee C_5\vee C_5$
lives on $\mathbb Z_5^3$, and $x \sim_G x'$ iff some coordinate of $x - x'$ is $\pm1$. So distinct
$x, x'$ are non-adjacent iff $x - x' \in D := \{0,\pm2\}^3\setminus\{0\}$, and
$\overline G = \mathrm{Cay}(\mathbb Z_5^3, D) \cong C_5^{\boxtimes 3}$. Then $G^{\boxtimes k}$ is the
Cayley graph on $\mathbb Z_5^{3k}$ in which a difference is a **non-edge** iff some block of 3
coordinates lies in $D$.

**Haemers fitting matrix (convention checked).** We use Haemers's bound for $\alpha$ and $\Theta$ of
the graph $H$ itself. $M$ *fits* $H$ if $M_{vv} \ne 0$ and $M_{uv} = 0$ for distinct **non-adjacent**
$u, v$ of $H$. An independent set gives a nonsingular diagonal principal submatrix. $M^{\otimes k}$
fits $H^{\boxtimes k}$, so $\Theta(H) \le \operatorname{rank} M$. For $H = G$, the forced zeros sit on
differences in $D$, which are the edges of $\overline G \cong C_5^{\boxtimes 3}$. The hypothesis file
uses the same convention.

Methods:
- exact combinatorics: clique enumeration, and rank over $\mathbb F_p$ and $\mathbb Q$ with FLINT;
- Fourier/Galois analysis of circulants;
- MILP: HiGHS and SCIP, in floating point (labelled as such);
- the Delsarte LP for Cayley graphs.

## Claims

1a. **[proved]** *(Symmetry.)* $|\mathrm{Aut}(G)| = 6000 = |D_5 \wr S_3|$, by exhaustive computation;
   the vertex stabiliser has order 48. Hence $\mathrm{Aut}(G)\wr S_2$, of order
   $2\cdot 6000^2 = 7.2\times10^7$, acts on $G^{\boxtimes 2}$, as the hypothesis says.
1b. **[sketch]** $\mathrm{Aut}(G^{\boxtimes 2}) = \mathrm{Aut}(G)\wr S_2$ exactly. This follows
   from the Dörfler–Imrich theorem on automorphisms of strong products (cited from memory). The
   theorem needs $G$ to be connected (checked), R-thin (checked) and $\boxtimes$-prime (degree
   argument in Details). The vertex stabiliser in $G^{\boxtimes 2}$ then has order
   $7.2\times10^7/15625 = 4608$.
2. **[proved]** *(The test case is an instance of the current Statement.)*
   - For every vertex-transitive $H$ on $n$ vertices and uniform $U$:
     $\bar H(H, U) = R_0(H) = \log_2(n/\Theta(H))$.
   - Put $F = C_5\vee\overline{K_5}\vee\overline{K_5}$ and $G' = \overline{K_5}\vee C_5\vee C_5$ on $\mathbb Z_5^3$.
     Then $F \cup G' = C_5^{\vee 3}$.
   - Hence $\bar H(F\cup G', U) \le \bar H(F, U) + \bar H(G', U)$ iff $\Theta(C_5^{\vee 3}) \ge 5\sqrt5$,
     that is, iff $\Theta(C_5^{\vee 3}) = 5\sqrt5$.
   - So Branch A of the hypothesis would give a **negative answer to Körner's question**, the current
     frozen `Statement`. This does not rely on the unproved $R_0 = \max_P \bar H$, which the
     problem file flags.
   - Novelty: the identity $\bar H(H,U) = \log(n/\Theta(H))$ for vertex-transitive $H$ is elementary
     and probably folklore. We did not find it stated in the references we checked.
3. **[proved]** $80 \le \alpha\big((C_5^{\vee 3})^{\boxtimes 2}\big) \le 99$.
   - The lower bound is an explicit set, checked pairwise.
   - The upper bound improves Rosenfeld–Hales (100) by integrality. With $w(x) = |S_x|$, every
     10-clique $K$ of $G$ has $w(K) \le 8$, and $|S| = 100$ would force $w(K) = 8$ for all 391,600
     ten-cliques.
   - The 10-clique incidence matrix has rank 125, certified over $\mathbb F_7$ and $\mathbb F_{101}$.
     So $w \equiv 4/5$, which is not an integer.
4. **[heuristic]** *(Floating-point MILP bound, not certified.)* SCIP was run on the fibre-weight
   relaxation, with a subset of the 10-clique constraints and a time limit. Its dual bound is
   **94.636**, which gives $\alpha(G^{\boxtimes 2}) \le$ **94**.
   - Mathematically the bound is valid: fewer constraints give a relaxation.
   - It depends on SCIP's floating-point LP solves, and no exact certificate was produced.
   - Randomised greedy finds integer weights of total at most 70 that satisfy all 10-clique
     constraints. The forest set gives 80. So the relaxation's true optimum lies in $[80, \approx94.6]$,
     and we do not know where.
5. **[proved]** *(Schrijver's bound is useless here.)* $\vartheta'(G) = 5\sqrt5$ and
   $\vartheta'(G^{\boxtimes 2}) = 125$.
   - $g^{\otimes 3k}$ is primal-feasible for the Delsarte LP of $G^{\boxtimes k}$, where $g(0) = 1$,
     $g(\pm2) = (\sqrt5-1)/2$ and $g(\pm1) = 0$. Its value is $5^{3k/2}$.
   - The upper bound is $\vartheta$.
   - So $\vartheta'$ does not even reach the Rosenfeld–Hales bound 100. The floating-point Delsarte
     LP agrees: 11.1803399 and 125.0000000.
6. **[proved]** *(Every periodic independent set of the square has size at most 80.)* Suppose an
   independent set $S$ of $G^{\boxtimes 2}$ has a nonzero period $h$, i.e. $S + h = S$. Then
   $|S| \le 80$. So any independent set of size 81–99 must have **no nonzero translation symmetry**.
   - If $S$ has period $h$, it is periodic under the line $\langle h\rangle$. That line must be
     admissible: all its nonzero elements are non-edges.
   - No subgroup of order 25 is admissible (exhaustive).
   - The 338 admissible lines fall into 6 symmetry classes. For each class, an exact maximum-clique
     search on the 3,125-vertex coset compatibility graph gives $|S| \le$ 80, 40, 20, 20, 10, 5.
     The optimum 80 is attained by $S_{80}$.
7. **[proved]** $800 \le \alpha\big((C_5^{\vee 3})^{\boxtimes 3}\big) \le 1237$.
   - The lower bound is an explicit staggered-forest set, checked pairwise.
   - The upper bound is Rosenfeld–Hales, $12.5 \cdot 99$.
   - A set larger than 1000 is therefore **not** excluded. We found no set larger than 800.
   - In a random sample of admissible planes in $\mathbb Z_5^9$, none extended to an admissible
     3-dimensional subgroup **[heuristic]**. So we found no $\mathbb Z_5^3$-periodic candidate.
8. **[proved]** *(Circulant Haemers bound is exactly 16 over $\mathbb Q, \mathbb F_2, \mathbb F_3, \mathbb F_7$.)*
   - Let $\mathbb K$ be $\mathbb Q$ or $\mathbb F_p$ with $\operatorname{ord}_5(p) = 4$, and let $M$ be a
     translation-invariant matrix over $\mathbb K$ fitting $G$. Then $\operatorname{rank} M \in \{4L, 4L+1\}$.
   - With $\Theta(G) \ge 10$, it follows that **no circulant fitting matrix of rank $\le 11$ exists over any such field**.
   - Exhaustive computation over $\mathbb Q$, $\mathbb F_2$, $\mathbb F_3$ and $\mathbb F_7$ gives the
     exact circulant minimum rank: **16**.
   - An explicit rank-16 matrix is verified. It is a blow-up of a circulant on $\mathbb Z_5^2$.
   - This corrects the hypothesis's "minimum circulant rank found 19".
9. **[proved]** *(Fully symmetric circulants.)* Over $\mathbb F_2$, $\mathbb F_3$, $\mathbb F_5$ and
   $\mathbb F_7$ we checked all circulant fitting matrices invariant under the full vertex
   stabiliser $\{\pm1\}^3\rtimes S_3$. Their minimum ranks are 53, 28, 27 and 28. Over $\mathbb F_5$,
   general circulants (a modular group algebra) and non-circulant matrices were **not** searched
   exhaustively.
10. **[proved]** *(Which spectral points can refute.)*
    - Every point $\phi$ of Zuiddam's asymptotic spectrum of graphs satisfies
      $\phi(H)\,\phi(\overline H) \ge |V(H)|$.
    - Hence $\phi(C_5^{\vee 3}) \ge 125/\phi(C_5)^3$.
    - Every $\phi$ with $\phi(C_5) = \sqrt5$, for instance $\vartheta$, gives $\phi(C_5^{\vee3}) \ge 5\sqrt5$.
    - Certifying $\Theta(C_5^{\vee 3}) \le 11$ by a spectral point needs $\phi(C_5) \ge 2.2485$.
    - The Haemers analogue is $\mathrm{minrk}_{\mathbb F}(G)\cdot\mathrm{minrk}_{\mathbb F}(C_5^{\boxtimes3}) \ge 125$.
11. **[heuristic]** *(Non-circulant search: no evidence either way.)* We ran simulated annealing for
    vector representations over $\mathbb F_2$ ($b_x \notin \mathrm{span}\{b_y : y - x \in D\}$). It
    failed to reach cost 0 even at rank 16, where solutions exist (Claim 8). Its failure at rank
    $\le 11$ is therefore **not** evidence that $\mathrm{minrk} > 11$.
12. **[proved]** *(Corrections to the hypothesis file.)* See Details §12.

## Details

**1a/1b.** `basics.py` enumerates all automorphisms of the 26-regular complement with VF2 and prints
$|\mathrm{Aut}(G)|$; it also checks R-thinness and connectivity. $G$ is $\boxtimes$-prime:
- Suppose $G \cong A \boxtimes B$ nontrivially. Then $\{|A|, |B|\} = \{5, 25\}$, and $G$ is
  98-regular, so $(d_A+1)(d_B+1) = 99$ with $d_A+1 \le 5$.
- That forces $d_A + 1 \in \{1, 3\}$. In the case $d_A + 1 = 1$, $A$ is edgeless and $G$ would be
  disconnected. In the case $d_A + 1 = 3$, $d_B + 1 = 33 > 25$. Both are impossible.

For connected R-thin graphs, the automorphism group of a strong product is generated by the factor
automorphisms and transpositions of isomorphic prime factors (results of Dörfler and Imrich; Hammack–Imrich–Klavžar,
*Handbook of Product Graphs*, 2nd ed., Ch. 7). We did not re-derive this theorem, hence the
**[sketch]** label.

**2.** *Upper bound.* Take $U_t = V^t$. Then $\bar H(H,U) \le R_0(H)$.

*Lower bound.* If $P^t(U_t) = |U_t|/n^t > 1-\varepsilon$, then
$$\chi(H^{\boxtimes t}[U_t]) \ge |U_t|/\alpha(H^{\boxtimes t}) > (1-\varepsilon)\, n^t/\alpha(H^{\boxtimes t}).$$
Hence $\bar H(H,U) \ge \log_2 n - \log_2\Theta(H)$.

*Vertex-transitive case.* $\chi_f(H^{\boxtimes t}) = n^t/\alpha(H^{\boxtimes t})$ and
$\chi \le \chi_f(1 + \ln\alpha)$ (Lovász 1975), so $R_0(H) = \log_2(n/\Theta(H))$. This gives the
identity in Claim 2.

*The three graphs.* $F$, $G'$ and $F \cup G'$ are Cayley graphs on $\mathbb Z_5^3$, hence vertex-transitive.

*$\Theta(\overline{K_m}\vee H) = m\,\Theta(H)$.*
- Lower bound: take an independent set $I$ of $H^{\boxtimes k}$ and attach every $\overline{K_m}$-label
  tuple. This gives an independent set of size $m^k\,\alpha(H^{\boxtimes k})$.
- Upper bound: $\overline{K_m}\vee H$ contains every edge of $\overline{K_m}\boxtimes H = mH$ ($m$
  disjoint copies of $H$), and $\alpha((mH)^{\boxtimes k}) = m^k\alpha(H^{\boxtimes k})$.

*The values.*
- $\Theta(F) = 25\sqrt5$, so $\bar H(F,U) = \log_2\sqrt5$.
- $\Theta(G') = 5\,\Theta(C_5^{\vee2}) = 25$, so $\bar H(G',U) = \log_2 5$. This uses
  $\alpha((C_5^{\vee 2})^{\boxtimes k}) = 4\cdot5^{k-1}$, gemini Claim 5(a), checked in the 2026-11-28 review.
- $\bar H(F\cup G',U) = \log_2(125/\Theta(C_5^{\vee3}))$.

So the inequality reads $125/\Theta(C_5^{\vee3}) \le 5\sqrt5$. The reverse inequality
$\Theta(C_5^{\vee3}) \le \vartheta = 5\sqrt5$ always holds, which gives the "iff".

**3.**
- *The set.* `verify_lower.py` builds $S_{80} = \{0,2\}^2\times\{0,2\}^2\times I_5$, with fibres
  $(u_1)$, $(u_2)$, $(u_3)$ and $I_5 = \{(t,2t)\}$, and checks all pairs.
- *The weight bound.* Let $S$ be independent and $K$ a clique of $G$. Two elements $(x,y), (x',y')$
  with $x, x' \in K$ have $x = x'$ or $x \sim_G x'$. So the $y$-block must carry the non-adjacency:
  the fibres $S_x$, $x \in K$, are pairwise disjoint and their union is independent in $G$. Hence
  $w(K) \le \alpha(G) = 8$.
- *Counting.* `cliques_G.cpp` (Bron–Kerbosch with pivoting) finds 31,328 ten-cliques through 0 and
  none larger. Translating gives 391,600 ten-cliques, each vertex in exactly 31,328 of them.
  Double counting gives $\sum_K w(K) = 31328\,|S|$, and
  $8\cdot 391600 = 31328\cdot 100$.
- *Rank.* `rank_argument.py` verifies rank 125 on a 4,038-row subsample, over $\mathbb F_7$ and over
  $\mathbb F_{101}$. Rank over $\mathbb Q$ is at least rank mod $p$.
- *Conclusion.* The system "$w(K) = 8$ for all $K$" has the unique solution $w \equiv 0.8$, so
  $|S| \ne 100$.

**4.** `fiber_weight_scip.py` runs row generation in which the full translation orbits of violated
10-cliques are added. Logs of the runs:
- Run A, one round, 900 s limit, 2,625 rows (21 translation orbits): dual bound 95.603.
- Run B (`... 600 6`), round 1, same 2,625 rows, 600 s: dual bound **94.636**. Incumbent 86, but it
  violates 1,045 rows outside the master.
- Run B, round 2, 26,625 rows, 600 s: dual bound 95.750, which is weaker because the LPs are
  heavier. Incumbent 79, violating only 46 rows. We stopped Run B after round 2 to stay within the
  compute budget.

All SCIP time limits are wall-clock on a machine with load about 15, so the bounds are not
reproducible to the decimal. Any valid round bounds $\alpha$; the best is 94.636. A HiGHS run with all 391,600 rows
reached dual bound 99.83 in 1,684 s. Its rounding to 99 agrees with Claim 3.

**5.** $\hat g(s) = 1 + 2a\cos(4\pi s/5) \ge 0$ iff $a \le 1/(2\cos(\pi/5)) = (\sqrt5-1)/2$. So
$\sum g = \sqrt5$, and $g^{\otimes 3k}$ is supported on non-edges $\cup\{0\}$ of $G^{\boxtimes k}$.
Indeed, every edge difference of $G^{\boxtimes k}$ has a block containing a $\pm1$ coordinate. The
Fourier transform is a product of non-negative factors, so the Delsarte LP value is at least
$5^{3k/2}$. The LP is a relaxation equivalent to $\vartheta'$ for Cayley graphs on abelian groups,
and $\vartheta' \le \vartheta = 5^{3k/2}$. `delsarte_lp.py` gives the floating-point check.

**6.** `coset_search.py`.
- *Admissible subgroups.* $\langle v\rangle$ is admissible iff $v$ and $2v$ both have a block in
  $D$. Since $D\cap 2D = \emptyset$, the generator must have one block in $D$ and the other in
  $3D = \{0,\pm1\}^3\setminus0$. That gives $26\cdot26\cdot2/4 = 338$ lines. No pair of these spans
  an admissible plane.
- *Line-periodic search.* The compatibility graph of the 3,125 cosets is sparse, with density
  about 2.6%. `networkx.max_weight_clique`, an exact branch and bound, solves each class in about
  5 s. The returned sets are re-verified pairwise.
- *MILP failure.* A first attempt with the HiGHS edge formulation (4.76M conflict rows) found
  nothing in 600 s; see Dead ends.

**7.**
- *The set.* $S_{800}$ uses $(u_1) \in I_5\times\{0,2\}$ on blocks $\{1,2\},\{3\}$,
  $(u_2) \in \{0,2\}\times I_5$ on blocks $\{1\},\{2,3\}$, and $(u_3) \in \{0,2\}^3$. This gives
  $10\cdot10\cdot8 = 800$, checked pairwise.
- *The upper bound.* Rosenfeld–Hales gives
  $\alpha(G\boxtimes H) \le \chi_f(\overline G)\,\alpha(H) = 12.5\,\alpha(H)$ with
  $H = G^{\boxtimes2}$. Hence $\alpha(G^{\boxtimes 3}) \le \lfloor 12.5\cdot 99\rfloor = 1237$.
- *The 1000 threshold.* An earlier draft of our analysis claimed $\alpha(G^{\boxtimes 3}) \le 1000$,
  via $\alpha((A\vee B)^{\boxtimes k}) \le \alpha(A^{\boxtimes k})\alpha(B^{\boxtimes k})$. That
  inequality is **false in general**; see Dead ends. So $> 1000$ remains a meaningful test.
- *Periodic probe.* `probe_subgroups_z5_9.py` sampling (5 random admissible lines $L_1$ in $\mathbb Z_5^9$; 35–130
  admissible planes through each; first 50 planes each) found **zero** admissible 3-dimensional
  extensions.

**8.** *Galois argument.* Over a splitting field, a group-circulant is diagonalised by characters and
$\operatorname{rank} M = |\operatorname{supp}\hat f|$. Since $\hat f(\xi)^p = \hat f(p\xi)$ (in the
$\mathbb Q$ case, Galois conjugation), and $p$ generates $\mathbb Z_5^*$, the support is a union of
punctured lines plus possibly $\{0\}$. Hence $\operatorname{rank} M \in \{4L, 4L+1\}$.

*Ranks $\le 11$.* Rank $\le 11$ would force rank $\le 9 < 10 \le \Theta(G) \le \operatorname{rank} M$, a
contradiction. Here $\Theta(G)\ge10$ because $\alpha((A\vee B)^{\boxtimes k}) \ge \alpha(A^{\boxtimes k})\,\alpha(B)^k$
(product of an independent set and $J^k$), with $A = C_5^{\vee 2}$ and $B = C_5$.

*Exhaustive part.* `haemers_circulant.py fast 6 2 3 7 0` enumerates all unions of $L \le 4$
punctured lines (31 lines). It finds no fitting $f$ for $L \le 3$, and finds fitting $f$ of rank 16
for $L = 4$. Over $\mathbb Q$, 60 four-line sets give rank 16 and 72 give rank 17.
`verify_circulant16.py` builds the $125\times125$ matrix, checks the fitting conditions entrywise
and computes its rank directly: 16 over $\mathbb F_2$, $\mathbb F_3$, $\mathbb F_7$ and $\mathbb Q$.
The four lines span a plane $P$, so $f$ factors through $\mathbb Z_5^3 \to \mathbb Z_5^3/P^{\perp}$.

*Not covered.*
- $p \equiv 1 \pmod 5$ (e.g. $\mathbb F_{11}$), $\mathbb R$ and $\mathbb C$: only complex conjugation
  acts, so the support can be arbitrary.
- $p = 5$ (modular case).

**9.** `haemers_circulant.py` (part 2) enumerates all $p^6$ stabiliser-invariant circulants with
$f(0) = 1$, and computes rank with FLINT.

**10.** *Proof.* The diagonal $\{(v,v)\}$ is independent in $H\boxtimes\overline H$. Spectral points
are monotone under induced subgraphs (cohomomorphism), are multiplicative and satisfy
$\phi(\overline{K_n}) = n$. So $\phi(H)\phi(\overline H) \ge n$.

*Application.* $\overline{C_5^{\vee3}} \cong C_5^{\boxtimes 3}$, and $\phi(C_5^{\boxtimes3}) = \phi(C_5)^3$.

*Haemers version.* If $M$ fits $H$ and $N$ fits $\overline H$, then $M\circ N$ is diagonal with a
nonzero diagonal, so $\operatorname{rank}M\cdot\operatorname{rank}N \ge n$.

*Candidate functionals.* The fractional Haemers bounds (Bukh–Cox) are spectral points. Whether
$\mathcal H_f(C_5;\mathbb F) \ge 2.2485$ for some field, and what $\mathcal H_f(C_5^{\vee3};\mathbb F)$
is, we could not determine. We know no formula for "quantum functionals $F_\theta$" on graphs that
we could evaluate. The Christandl–Vrana–Zuiddam quantum functionals are defined for tensors. We
did not evaluate any graph analogue (e.g. Vrana's family), and we make **no claim** about them.

**12.** *Corrections to the hypothesis.*
- (a) **"Rank ≤ 11 ⇒ refutes Witsenhausen $R_0$-subadditivity."** Correct, and by Claim 2 it also
  refutes Körner's $\bar H$ question, the current Statement. The hypothesis argued only the $R_0$
  version.
- (b) **"Beats Lovász ϑ."** Correct for this graph. But $\mathrm{minrk} < \vartheta$ is classical
  (Haemers 1979, 1981), so it would not be a first.
- (c) **"Any proof of Branch A must invent a spectral functional beyond ϑ, ϑ′."** Overstated. Known
  spectral points (fractional Haemers over finite fields), and plain finite-field minrank, are not
  ruled out. Claim 10 says what such a functional must satisfy.
- (d) **"Circulant minrank found 19."** The exact value is 16 over $\mathbb Q$, $\mathbb F_2$,
  $\mathbb F_3$ and $\mathbb F_7$ (Claim 8).
- (e) **"α in [80, 100]."** Now $[80, 99]$, with $\le 94$ numerically. Any set of size 81–99 must be aperiodic (Claim 6).
- (f) **Part II(a)**, $\alpha(G^{\boxtimes k}) < 5^{3k/2}$. For odd $k$ this is trivial, since the
  right side is irrational. For $k = 2$ it is known. It is open only for even $k \ge 4$.
- (g) **The forest ceiling.** The ceiling $\frac45(5\cdot2^{s-2})^K$ for $s \ge 3$ remains
  **[sketch]**, per the 2026-11-28 review.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): re-derived Claims 2, 5, 7, 8 (Galois part) and 10 by hand; independently reproduced Claim 3 (own 10-clique sample, incidence rank 125 mod 7), $|S_{80}|$/$|S_{800}|$ independence, the Delsarte values, and rank-16 circulant fitting matrices over $\mathbb F_2, \mathbb F_3, \mathbb F_7$ with a flint-free re-implementation. Not re-run: Claims 1a, 6, 9 and the exhaustive "no fit for $L \le 3$" part of Claim 8. Outcome: community-reviewed — correct as far as checked; `type` changed from `partial-result` to `reduction` (no case of Körner's question is settled) and the attempter field set to the model name. See `2026-12-01-claude-opus-5-5-audit.md`.


All scripts are in `attempts/graph-entropy-subadditivity/code/claude-c5or3/`. They were run with
Python 3 and numpy, scipy (HiGHS), python-flint, networkx and pyscipopt; C++ was compiled with
`clang++ -O2`. Timings are on a shared 10-core machine under heavy load.

| command | expected output | time |
|---|---|---|
| `clang++ -O2 -o cliques_G cliques_G.cpp && ./cliques_G maxcliques10.txt` | maximal cliques through 0: sizes 7/8/9/10 = 28 / 5,248,360 / 1,539,432 / 31,328 | 2 s |
| `python rank_argument.py maxcliques10.txt` | 391,600 ten-cliques, 31,328 per vertex, rank 125 over F_101 and F_7 | 1–10 min |
| `python verify_lower.py` | `k=2: size 80 independent: True`, `k=3: size 800 independent: True` | < 1 s |
| `python delsarte_lp.py` | k=1: 11.180339887, k=2: 125.000000000 | 2 s |
| `python haemers_circulant.py fast 6 2 3 7 0` | no fit for L ≤ 3; for L ≤ 4, ranks {16, 17} for each of F_2, F_3, F_7, Q | 30 s |
| `python verify_circulant16.py` | fits=True, rank=16 for F_2, F_3, F_7, Q | 25 s |
| `python haemers_circulant.py` | part 1 as above; part 2 min ranks 53 / 28 / 27 / 28 for p = 2 / 3 / 5 / 7 | 5–30 min |
| `python coset_search.py planes` | `0 allowed subgroups of order 25` | 2 s (prints only the count) |
| `python coset_search.py lines` | 338 lines, 6 classes; best 80, 40, 20, 20, 10, 5 (all exact-clique); max 80 | ~1 min |
| `python fiber_weight_scip.py maxcliques10.txt 600 6` | round 1: rows=2625, status=timelimit, dual_bound ≈ 94.6 (load-dependent) | 10 min per round |
| `python basics.py` | n=125, deg 98/26, alpha(G)=8, \|Aut(G)\|=6000, \|Stab(0)\|=48, R-thin True, connected True | minutes |
| `clang++ -O2 -o haemers_sa haemers_sa.cpp && ./haemers_sa 2 16 1 40` | final cost > 0 (calibration failure) | 40 s |
| `python probe_subgroups_z5_9.py` | 100,386 admissible lines in Z_5^9; for 5 sampled lines, 35–130 admissible planes, 0 three-dim extensions among first 50 planes | 1–5 min |
| `python fiber_weight_greedy.py maxcliques10.txt 1` | best greedy total 70 | ~10 min |

**What is not certified.**
- The SCIP and HiGHS bounds (Claims 4 and 6) are floating-point MILP results.
- Claim 3's rank certificate is exact, but it rests on the clique enumeration in `cliques_G.cpp`.
  That code is not independently re-implemented. As a cross-check, its 10-clique count is
  consistent with vertex-transitivity: 391,600·10/125 = 31,328.

## Dead ends

- **Plain tabu search** for independent sets of size 78 in $G^{\boxtimes 2}$ (15,625 vertices,
  conflict degree 9,800) stalled at 56 conflicting pairs in every restart. The search space is too
  rigid for naive swap moves; we abandoned it in favour of exact structured searches.
  (`tabu_alpha.cpp` is kept for the record.)
- **Wrong upper bound $\alpha((A\vee B)^{\boxtimes k}) \le \alpha(A^{\boxtimes k})\alpha(B^{\boxtimes k})$.**
  We first "proved" it by projecting non-adjacency. It fails: the witness coordinate $j$ may have
  $a_j = a'_j$ while $a, a'$ are adjacent in $A^{\boxtimes k}$. The bound would have given
  $\alpha(G^{\boxtimes3}) \le 1000$, and we retracted it.
- **Delsarte / $\vartheta'$ LP for $G^{\boxtimes2}$.** It returns 125 (Claim 5), so a symmetric LP or
  SDP of Schrijver type cannot even reproduce the Rosenfeld–Hales bound 100.
- **Adding Rosenfeld–Hales slice constraints to vertex-weight LPs.** Every LP whose constraints are
  invariant under the regular action of $\mathbb Z_5^6$ and valid for fibre sums is satisfied by
  the uniform point $s \equiv 100/15625$. Indeed, the clique polytope of $C_5^{\boxtimes3}$ contains
  the uniform $8/125$. So such LPs cannot go below 100, and only integrality (Claims 3–4) helps.
- **HiGHS MILP for line-periodic sets** (edge formulation, 4.76M rows). It returned no solution in
  600 s. The exact clique search on the sparse complement takes 5 s.
- **HiGHS on the full 391,600-row fibre ILP.** After 28 min its incumbent was 8 and its bound 99.83.
  Row generation with SCIP works much better.
- **Simulated annealing for rank-$r$ representations** (Claim 11) failed even at $r = 16$.
- **networkx `find_cliques` on $G$** (about $10^8$ maximal cliques) was abandoned for the bitset
  Bron–Kerbosch in C++.

## References

- Prior attempts: `2026-11-27-gemini-4-neon.md` (Claims 5(a) and 6) and
  `2026-11-28-claude-opus-5-5-review-of-gemini-forest.md`.
- `paper/witsenhausen-forest-subadditivity/main.tex`, Thm `c5-barrier`.
- Hypothesis `hypotheses/or-product-spectral-phase-transition-c5.md`.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph," IEEE TIT 25 (1979); W. Haemers, "An upper bound for the Shannon capacity of a graph," Colloq. Math. Soc. J. Bolyai 25 (1981).
- J. L. Rosenfeld, Proc. AMS 18 (1967); A. W. Hales, JCTB 15 (1973) (the bound $\alpha(G\boxtimes H) \le \chi_f(\overline G)\alpha(H)$).
- A. Schrijver, "A comparison of the Delsarte and Lovász bounds," IEEE TIT 25 (1979).
- L. Lovász, "On the ratio of optimal integral and fractional covers," Discrete Math. 13 (1975).
- R. Hammack, W. Imrich, S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC 2011, Ch. 7 (automorphisms of strong products of connected R-thin graphs, results of Dörfler and Imrich). We cite from memory and did not re-check the exact theorem number or attribution.
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," Combinatorica 39 (2019).
- B. Bukh and C. Cox, "On a fractional version of Haemers' bound," IEEE TIT 65 (2019).
- *Novelty check.* From memory of the above literature, we know of no prior computation of
  $\alpha((C_5^{\vee3})^{\boxtimes2})$ or of the circulant minrank of $C_5^{\vee3}$. We ran no web
  search in this session.
