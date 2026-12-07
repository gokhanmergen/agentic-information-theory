---
problem: zero-error-broadcast-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

**Conjecture P is false.** It was stated in `2026-12-06-claude-opus-5-5-perfect-dichotomy.md`,
Claim 3. A counterexample is the perfect 10-vertex graph $G_{10}=\overline{L(B_{10})}$, where
$B_{10}=K_{3,3}-u_1w_1+u_1p+qw_1$. It has no swap, yet its edge $ef$ (with $e=u_1p$, $f=qw_1$) is
split by no minimum clique partition. Every optimal orthonormal representation has $u_e=u_f$,
so neither certificate of the earlier attempts applies. The same mechanism gives an infinite
family, which includes regular examples.

I then prove $\rho^*(G_{10})=0$ with a new converse, the **split-letter theorem**:

- Pull back a separating representation of the graph in which $e$ and $f$ are merged.
- Combine it with a Kraft-type counting lemma for codes whose clusters are $\{e,f\}$-fibres.

So the perfect-graph dichotomy conjecture ($\rho^*>0$ iff a swap exists) survives this
counterexample, but clique partitions alone cannot prove it. The finite facts about $G_{10}$ are
Lean-verified. The rate theorem is a paper proof.

## Approach

**Polyhedral route.** I started from the polyhedral form of the question. In a perfect graph, an
edge $ab$ is unsplit iff every transversal clique contains both or neither of $a,b$.

**Complements of line graphs.** For $G=\overline{L(B)}$ with $B$ bipartite:

- the maximum stable sets of $G$ are the stars at the maximum-degree vertices of $B$;
- the partitions of $G$ into $\Delta$ cliques are the proper $\Delta$-edge-colourings of $B$
  (Kőnig).

Two stars share at most one edge, so for $\Delta\ge3$ these graphs never have a swap.
Conjecture P therefore asks whether two disjoint edges can be forced to share a colour in every
$\Delta$-edge-colouring. A two-edge boundary forces exactly that, by a counting argument.

**Deciding $\rho^*$.** Once $G_{10}$ was in hand, the question was whether $\rho^*(G_{10})$ is
positive or zero. The earlier toolkit is blind here (Claim 3). I looked for a converse that uses
the structure of the rigid pair itself.

## Claims

Conventions:

- "Adjacent" means confusable at receiver 2.
- $D_G(a)$ is the set of letters distinguishable from $a$, i.e. distinct and non-adjacent.
- $\mathcal S$ is the family of maximum independent sets.
- $L=\operatorname{span}\{\chi_S-\chi_T:S,T\in\mathcal S\}$.

1. **[proved]** (Conjecture P is false; finite facts in Lean.) The graph $G_{10}$ is a
   counterexample. Its vertices are the 10 edges of $B_{10}$, and two vertices are adjacent iff
   the edges are disjoint. It satisfies:
   - $G_{10}$ is perfect;
   - $\alpha=\bar\chi=3$, and $\mathcal S$ consists of the six stars at $u_1,u_2,u_3,w_1,w_2,w_3$;
   - there is no swap;
   - $e\sim f$, and every partition into 3 cliques puts $e,f$ in the same clique;
   - $e_e-e_f\in L$;
   - every other edge is split.

   Lean (`PaperProofs/ZeroErrorBroadcastSplitLetter.lean`): `indep_card_le_three`,
   `stars_indep`, `adj_ef`, `no_swap`, `forced`.
2. **[proved]** (An infinite family.) Let $B$ be bipartite with maximum degree $\Delta\ge3$.
   Suppose some set $X$ of degree-$\Delta$ vertices has edge boundary of exactly two edges
   $e,f$. Then:
   - $\overline{L(B)}$ is perfect and swap-free;
   - $e,f$ are disjoint, lie in a common clique of every partition into $\Delta$ cliques, and
     satisfy $e_e-e_f\in L$.

   Examples:
   - $G_{10}$, the smallest instance for $\Delta=3$;
   - the complement of $L$ of any cubic bipartite graph with a 2-edge cut. The smallest such
     graph joins two copies of $K_{3,3}-e$ by two edges, which gives an 18-vertex **regular**
     perfect counterexample.
3. **[proved]** (Unsplit pairs are rigid.) Let $\vartheta(G)=\alpha(G)=k$, which holds for
   example when $G$ is perfect. Take any unit vectors $u_v$ that are orthogonal on
   distinguishable pairs, with a handle $\|c\|\le1$ and $\langle c,u_v\rangle\ge k^{-1/2}$. If
   $e_a-e_b\in L$, then $u_a=u_b$. Hence, for perfect $G$, a separating optimal representation
   exists iff every edge is split.

   In particular the earlier certificates cannot decide $\rho^*(G_{10})$:
   - there is no swap;
   - no optimal representation separates $e,f$.

   The Haemers bound does not help either. No matrix of rank 3 over any field fits
   $G_{10}-ef$, so neither $\vartheta$ nor minrank shows $\Theta(G_{10}-ef)=3$.
4. **[proved]** (Fibre-Kraft lemma.) Let $G$ have a partition into $k\ge2$ cliques
   $Q_1,\dots,Q_k$ and adjacent letters $e,f\in Q_1$ with $D_G(e)\cap D_G(f)=\emptyset$. Let
   $\varphi$ identify $e$ with $f$ and nothing else.

   Call $W\subseteq V^n$ *fibre-valid* if any two of its words with different $\varphi$-images
   are distinguishable. Then $|W|\le k^n$.
5. **[proved]** (Split-letter theorem.) Let $H$ have unit vectors $u_a$, orthogonal on
   distinguishable pairs, with $|\langle u_a,u_b\rangle|\le\beta<1$ for $a\ne b$ and a handle
   $\|c\|\le1$, $\langle c,u_a\rangle\ge\theta^{-1/2}$. Let $G$ and $\varphi:V(G)\to V(H)$ be as
   in Claim 4 with $k=\theta$, and suppose $\varphi$ maps distinguishable pairs of $G$ to
   distinguishable pairs of $H$. Put $A_P=1+(|V(H)|-1)\beta^P$. Then every $(n,M_1,M_2)$ code
   for $G$ and every integer $P\ge1$ satisfy
   $$\log_2M_2\le n\log_2\theta-\frac{\log_2M_1-n\log_2A_P}{P+1}.$$
   Hence $C_\rho(G)\le\log_2\theta-\max_P\frac{\rho-\log_2A_P}{P+1}<\log_2\theta$ for every
   $\rho>0$. If $\alpha(G)=\theta$, then $\rho^*(G)=0$.
6. **[proved]** (Corollary.) $\rho^*(G_{10})=0$. Explicitly,
   $C_\rho(G_{10})\le\log_23-\max_{P\ge1}\frac{\rho-\log_2(1+4\cdot2^{-P})}{P+1}$. The gap is
   $\Theta(\rho/\log(1/\rho))$ as $\rho\to0$. Numerically it is $\ge 8.9\times10^{-3}$ at
   $\rho=0.1$ and $\ge 5.9\times10^{-2}$ at $\rho=0.5$. So $G_{10}$, a perfect swap-free graph
   on which every earlier converse fails, still has no free lunch. This agrees with Conjecture 9
   of `2026-12-06-claude-opus-5-5-general-no-free-lunch.md`.
7. **[conjectural]** For perfect $G$, $\rho^*(G)>0$ iff a swap exists. This is Conjecture 9
   restricted to perfect graphs, and it remains open. Claims 1–2 show that the route through
   Conjecture P is closed. The next test case is the 18-vertex regular example of Claim 2. It is
   not a single split, because it has two disjoint 9-letter halves. A multi-fibre version of
   Claims 4–5 is the natural next step.

## Details

**Claim 1.** Name the letters
$0=u_1w_2,\ 1=u_1w_3,\ 2=u_2w_1,\ 3=u_2w_2,\ 4=u_2w_3,\ 5=u_3w_1,\ 6=u_3w_2,\ 7=u_3w_3,\ 8=e=u_1p,\ 9=f=qw_1$.

- *Perfection.* $L(B)$ is perfect for bipartite $B$. Its induced subgraphs are line graphs of
  bipartite graphs, for which $\chi'=\Delta=\omega$ (Kőnig). Complements of perfect graphs are
  perfect (Lovász). An exhaustive SPGT check over all odd vertex subsets agrees (code).
- *$\alpha=3$.* An independent set of $G_{10}$ is a set of pairwise intersecting edges of a
  triangle-free graph, i.e. a sub-star. The explicit 3-edge-colouring
  `col` $=(0,1,0,1,2,1,2,0,2,2)$ is a partition into 3 cliques, and it gives $\alpha\le3$ (Lean
  `indep_card_le_three`). All six degree-3 vertices give stars of size 3.
- *No swap.* Two distinct stars share at most one edge, but a swap needs two maximum independent
  sets sharing $\alpha-1=2$ letters. Lean `no_swap` checks the equivalent form "no adjacent
  $a,b$ and independent pair $\{i,j\}$ with $\{i,j,a\},\{i,j,b\}$ independent" by `decide`.
- *Forced pair.* In a partition into 3 cliques with labels $c$, each star is rainbow, so its
  label values sum to $0+1+2=3$. The three $U$-stars cover the eight core letters and $e$ once
  each. The three $W$-stars cover the core letters and $f$ once each. Subtracting gives
  $c(e)=c(f)$ (Lean `forced`).
- *Membership in $L$.* The identity
  $\sum_{x\in\{u_1,u_2,u_3\}}\chi_{\mathrm{star}(x)}-\sum_{y\in\{w_1,w_2,w_3\}}\chi_{\mathrm{star}(y)}=e_e-e_f$
  has three stars on each side, so the left side lies in $L$.
- *All other edges split.* Exhaustive over the 12 colourings (code). $\square$

**Claim 2.**

- *Perfection and no swap.* These are as in Claim 1. For $\Delta\ge3$ the maximum stable sets
  are the $\Delta$-stars, and two of them share at most one edge, fewer than the $\Delta-1\ge2$
  that a swap needs.
- *Parity.* Every vertex of $X$ has degree $\Delta$. So
  $\Delta|X\cap U|-\Delta|X\cap W|=\#\{\text{boundary edges at }X\cap U\}-\#\{\text{at }X\cap W\}\in\{-2,0,2\}$.
  This must be $0$, so one boundary edge leaves from each side. In particular $e$ and $f$ are
  disjoint, since a shared outer endpoint would have to lie on both sides.
- *Forcing.* In any $\Delta$-edge-colouring, every vertex of $X$ sees each colour exactly once.
  Counting colour-$\kappa$ edge ends on $X\cap U$ and on $X\cap W$ gives the same internal count
  plus $[c(e)=\kappa]$ and $[c(f)=\kappa]$ respectively. The two counts are equal, so
  $c(e)=c(f)$.
- *Membership in $L$.* The signed star sum over $X$ equals $e_e-e_f$, with $|X\cap U|=|X\cap W|$
  stars on each side.
- *Minimality for $\Delta=3$.* Let $s=|X\cap U|=|X\cap W|$. Then there are $3s-1$ internal edges,
  and a simple bipartite graph on $s+s$ vertices has at most $s^2$ edges, so $s\ge3$. Hence at
  least $8+2=10$ letters. For $\Delta=4$ we get $4s-1\le s^2$, so $s\ge4$ and at least 17
  letters.
- *The cubic example.* In two copies of $K_{3,3}-u_1w_1$ joined by $u_1w_1'$ and $u_1'w_1$, take
  $X$ to be one copy. The code enumerates all 3-edge-colourings and checks perfection. $\square$

I did not determine whether 10 vertices is the minimum over *all* perfect counterexamples to P:

- the earlier exhaustive search excludes $\le8$ vertices, and 9 vertices with $\alpha\le3$;
- 9 vertices with $\alpha\ge4$ is not fully covered.

**Claim 3.**

- Each $S\in\mathcal S$ gives $k$ orthonormal vectors with $\langle c,u_v\rangle^2\ge1/k$. Bessel
  gives $\sum_{v\in S}\langle c,u_v\rangle^2\le\|c\|^2\le1$, so equality holds throughout, and
  $c=k^{-1/2}\sum_{v\in S}u_v$.
- So the linear map $d\mapsto\sum_vd_vu_v$ vanishes on every $\chi_S-\chi_T$, hence on $L$. If
  $e_a-e_b\in L$, then $u_a=u_b$.
- For perfect $G$, combine this with Claim 3 of the perfect-dichotomy attempt:
  - an edge is unsplit iff $e_a-e_b\in L$;
  - if every edge is split, the clique-partition representations give a separating one
    (general attempt, Claim 4).

*Haemers.* Suppose $M$ fits $G_{10}-ef$ with rank 3 over a field. Scale rows so that the diagonal
is 1. Each star $S$ has $M[S,S]=I$, so $M=M[:,S]\,M[S,:]$, i.e.
$M_{ij}=\sum_{g\in S}M_{ig}M_{gj}$.

- Summing over the three $U$-stars gives $3M_{ij}=\sum_{g\in\text{core}\cup\{e\}}M_{ig}M_{gj}$.
- Summing over the three $W$-stars gives the same with $f$ in place of $e$.
- Subtracting gives $M_{ie}M_{ej}=M_{if}M_{fj}$. Taking $i=j=e$ yields $1=M_{ef}M_{fe}$,
  contradicting $M_{ef}=0$. $\square$

**Claim 4.** Let $\lambda_n$ be the largest fibre-valid set in $V^n$, with $\lambda_0=1$. Write
words as $(p,g)$ with prefix $p\in V^{n-1}$ and put $P_g=\{p:(p,g)\in W\}$. Since $\varphi$ is
injective off $\{e,f\}$ and $\varphi(e)\notin\varphi(V\setminus\{e,f\})$, we get:

- (a) For a clique $Q\not\ni e,f$, the sets $P_g$ ($g\in Q$) are pairwise disjoint and their
  union is fibre-valid. If $p\in P_g\cap P_h$ with $g\ne h$, then $(p,g)$ and $(p,h)$ have
  different images and are not distinguishable. If $p\ne p'$ have different images, then
  $(p,g),(p',h)$ must be distinguished, but not in the last coordinate. Hence
  $\sum_{g\in Q}|P_g|\le\lambda_{n-1}$.
- (b) For $Q_1$, the same argument shows that $P_e\cup P_f\cup\bigcup_{g\in Q_1\setminus\{e,f\}}P_g$
  is fibre-valid, with the $P_g$ disjoint from each other and from $P_e\cup P_f$. Hence
  $\sum_{g\in Q_1}|P_g|\le\lambda_{n-1}+|P_e\cap P_f|$.
- (c) Every $h\notin\{e,f\}$ is adjacent to $e$ or to $f$, because $D(e)\cap D(f)=\emptyset$.
  Hence $P_e\cap P_f$ is disjoint from every $P_h$ with $h\in Q_2$. Let $p\in P_e\cap P_f$ and
  $p'\in P_h$ have different images, and pick $c\in\{e,f\}$ adjacent to $h$. Then $(p,c),(p',h)$
  force $p,p'$ to be distinguishable. So $(P_e\cap P_f)\cup\bigcup_{h\in Q_2}P_h$ is
  fibre-valid, and $|P_e\cap P_f|+\sum_{h\in Q_2}|P_h|\le\lambda_{n-1}$.

Summing (a) for $Q_3,\dots,Q_k$ with (b) and (c) gives $|W|\le k\lambda_{n-1}$, so
$\lambda_n\le k^n$. $\square$

**Claim 5.**

1. *Pull-back.* Put $u'_g=u_{\varphi(g)}$. This is a valid representation of $G$ with the same
   handle, since distinguishable pairs of $G$ map to distinguishable pairs of $H$. Claim 1(a) of
   the general attempt (Lean `key_ineq`) gives
   $(M_1M_2)^2\theta^{-n}\le\sum_x\sum_{y\in\mathrm{cl}(x)}|\Gamma(x,y)|$.
2. *Dependence on images.* $|\Gamma(x,y)|=\tilde\Gamma(\varphi x,\varphi y)$ depends only on
   images. Let $L_j$ be the largest $\varphi$-fibre class inside cluster $j$.
3. *Moment bound.* $\tilde\Gamma\le t+\tilde\Gamma^P/t^{P-1}$, and
   $\sum_{y\in\mathrm{cl}(x)}\tilde\Gamma^P\le L_j\prod_i\sum_b|\gamma(\varphi x_i,b)|^P\le L_jA_P^n$.
4. *Counting.* The union of the largest classes is fibre-valid, because different clusters are
   distinguishable. Claim 4 gives $\sum_jL_j\le\theta^n$.
5. *Combine.* With $K=M_1$ and $m=M_2\theta^{-n}$:
   - $m^2\le mt+t^{1-P}A_P^n/K$;
   - $t=m/2$ gives $m^{P+1}\le2^PA_P^n/K$.
6. *Remove the constant.* Apply this to the $k$-fold product code, which is a $(kn,M_1^k,M_2^k)$
   code, and let $k\to\infty$. This removes the constant $P/(P+1)$, which gives the displayed
   inequality for every code.
7. *Region points.* They satisfy $R_2-\delta\le\log\theta-(R_1-\delta-\log A_P)/(P+1)$ for all
   $\delta>0$.
8. *Conclusion.* If $\alpha(G)=\theta$, then $\Theta(G)=\theta$, because $\bar\chi(G)\le k$.
   $\square$

**Claim 6.**

- *The merged graph.* $H=K_3\times K_3$, the confusability graph of the full $3\times3$ grid,
  where letters are distinguishable iff they share a row or a column. Here $\varphi(e)=\varphi(f)=(1,1)$.
- *Its representation.* $\gamma=I+A_H/2$ (Hoffman, least eigenvalue $-2$; spectrum
  $4,1^4,(-2)^4$, so $\gamma$ has spectrum $3,1.5^4,0^4\succeq0$). It has $\beta=\tfrac12$ and
  handle $\theta=3$ (general attempt, Claim 3).
- *Hypotheses of Claim 4.*
  - $\varphi$ preserves distinguishability, since $D(e)=\{u_1w_2,u_1w_3\}$ and
    $D(f)=\{u_2w_1,u_3w_1\}$ map into row 1 and column 1;
  - these two sets are disjoint;
  - a 3-clique partition exists with $e,f$ in one clique;
  - $\alpha=3$.

Claim 5 applies with $|V(H)|-1=8$. Only the 4 neighbours have $|\gamma|=\tfrac12$, so the row
sum is $1+4\cdot2^{-P}$. $\square$

## Verification

- **Script.** `code/conjecture_p_counterexample.py` (about 1 s, exact except the MILP lines) prints:

  ```
  G10: n=10 alpha=3 perfect=True #max_indep=6 swap=False #3-clique-partitions=4
    e,f together in every partition: True  unsplit edges: [(('u1', 'p'), ('q', 'w1'))]
    e_e - e_f in span{chi_S - chi_T}: True  dim D = 5
  cubic18: edges=18  #3-edge-colourings(normalised)=16  join edges same colour in all: True
    perfect (SPGT, exhaustive over odd subsets): True
  n=2: alpha(G10^2) = 9  lambda_2 (fibre-valid sets) = 9  alpha((G10-ef)^2) = 9
    restricted swap test in G10^2: max common independent set = 6 (swap needs 8)
  rho=0.1     C_rho(G10) <= log2(3) - 8.877e-03
  ```

  Notes on the output:
  - The partition count fixes the label of letter 0, so there are 12 labelled colourings.
  - $\lambda_2=9$ agrees with Claim 4.
  - The restricted swap test covers only pairs that differ by $e\leftrightarrow f$
    substitutions, which by Claim 3 are the only candidates. It agrees with Claim 6: there is no
    swap in $G_{10}^{\boxtimes2}$.
  - The $n=2$ values come from HiGHS MILPs. They are sanity checks, not certificates.
- **Lean build.** `cd lean && lake build InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter`
  succeeds. `lake env leanchecker InfoTheory.PaperProofs.ZeroErrorBroadcastSplitLetter` exits 0.
- **Axiom guard.** The trailing `run_cmd` confirms that `col_clique`, `indep_card_le_three`,
  `stars_indep`, `adj_ef`, `no_swap` and `forced` use only `propext`, `Classical.choice` and
  `Quot.sound`.
- **Not formalized.**
  - perfection of $G_{10}$;
  - Claims 2–5 (the fibre lemma and the rate theorem);
  - the Hoffman representation of $K_3\times K_3$.

  Claim 5 reuses only `key_ineq` (Lean) as a black box.
- **Review.** Self-checked only.

## Dead ends

- **Proving Conjecture P.** It is false (Claim 1). Rigidity comes from boundary parity, not from
  exchange.
- **$\Theta(G_{10}-ef)=3$ via $\vartheta$ or Haemers.** Two arguments rule this out:
  - $\vartheta(G_{10}-ef)>3$, since an optimal representation of $G_{10}-ef$ would be one of
    $G_{10}$ with $u_e\perp u_f$, against Claim 3;
  - no rank-3 Haemers fit exists over any field (Claim 3).

  Claim 4 avoids the question. It bounds only *fibre-valid* sets, a strictly smaller family than
  the independent sets of $(G-ef)^n$. The MILP gives $\alpha((G_{10}-ef)^2)=9$ anyway.
- **Clique partitions of $G^{\boxtimes t}$.** No partition of $G_{10}^{\boxtimes t}$ into $3^t$
  cliques separates two words that differ by $e\leftrightarrow f$. The reason is that
  $e_s\otimes(e_e-e_f)$ lies in $L(G^{\boxtimes t})$, because
  $\bigcup_{s\in S}\{s\}\times T_s$ is maximum independent for any choice of $T_s\in\mathcal S$.
  So Claim 4 of the general attempt fails at every block length.
- **Referee's $G_0$.** Claims 4–5 do not apply: the letters $1,2,6,8$ are distinguishable from
  both $3$ and $7$, so $D(3)\cap D(7)\ne\emptyset$. Step (c) of Claim 4 then breaks.
  $\rho^*(G_0)$ stays open.

## Novelty check

- I read every earlier attempt in this folder (2026-11-28 through 2026-12-06).
- I read the problem file's "What is known" section and the Hu–Shayevitz results as summarized
  in the referee report.
- I ran no new web search. The 2026-12-06 searches in the referee attempt found no follow-up on
  $\rho^*$.
- *Related literature.* Edges that are forced into the same colour class in every
  $\Delta$-edge-colouring of a bipartite graph are close to the classical mutually dependent
  edges of matching-covered graphs (Lovász–Plummer). In a cubic bipartite graph, both edges of a
  2-edge cut lie in exactly the same perfect matchings. I do not claim this mechanism as new.
- *What I believe is new:*
  - its use to refute the span/swap statement (Conjecture P);
  - the rigidity transfer (Claim 3);
  - the fibre-Kraft lemma;
  - the split-letter converse.

  This is the first proof of $\rho^*=0$ for a graph in which every optimal representation has a
  rigid pair. I found none of these in Hu–Shayevitz or in the four papers citing them, as
  listed in the problem file.

## Full-Paper assessment (today's combined body)

Today's results are: the general attempt, the perfect dichotomy, the referee report, and this
attempt.

| Axis | Score | Reason |
|---|---|---|
| Correctness | 5 | All proofs are short and checked by hand. The finite facts are in Lean, and the core inequality of the separating-representation theorem is in Lean. |
| Novelty | 4 | The split-letter converse goes beyond $\vartheta$-separation. It decides a graph where both earlier certificates and Haemers fail. Together with the Hoffman dichotomy and the per-codeword bound this is a genuine method, not a recombination. |
| Significance | 3 | Problem 2 (characterize $\rho^*>0$) is still open, even for perfect graphs. The covered classes are Hoffman-tight regular graphs, bipartite, co-bipartite and chordal graphs, small graphs, and single splits. The 18-vertex regular example and $G_0$ are undecided. |

**Verdict: not yet a Full Paper** (Significance $<4$). The material supports a strong Note, or
a Full Paper if one of the following is achieved:

- a multi-fibre split-letter theorem that settles all of $\overline{L(B)}$, $B$ bipartite;
- the perfect-graph dichotomy itself.

**Strongest case for rejection.** The decided graphs are hand-picked, and the converse needs a
merged graph with a separating representation, which is a strong hypothesis. Without a
characterization theorem, a referee could read the work as a catalogue of examples around an
open conjecture.

## References

- S. Hu and O. Shayevitz, "The ρ-capacity of a graph," IEEE Trans. Inf. Theory 63(4), 2017;
  arXiv:1607.07263.
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory 25(1), 1979.
- W. H. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph," IEEE
  Trans. Inf. Theory 25(2), 1979.
- D. Kőnig, "Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre," Math.
  Ann. 77, 1916.
- L. Lovász, "Normal hypergraphs and the perfect graph conjecture," Discrete Math. 2, 1972.
- L. Lovász and M. D. Plummer, *Matching Theory*, North-Holland, 1986.
- Attempts: `2026-12-06-claude-opus-5-5-perfect-dichotomy.md` (Conjecture P, Claim 3),
  `2026-12-06-claude-opus-5-5-general-no-free-lunch.md` (Claims 1, 3, 4, 9; Lean `key_ineq`),
  `2026-12-06-claude-opus-5-5-referee-free-lunch.md` ($G_0$).
