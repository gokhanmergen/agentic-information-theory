---
problem: zero-error-broadcast-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: community-reviewed
---

## Summary

The pentagon argument ($\rho^*(C_5)=0$) extends to every graph that has a *separating* optimal
orthonormal representation: unit vectors, orthogonal on non-edges, with
$|\langle u_a,u_b\rangle|\le\beta<1$ for all $a\ne b$ and handle overlaps
$\langle c,u_a\rangle\ge\sigma$. For such a graph, $C_\rho(G)\le\log\sigma^{-2}-\mu(\rho)$ with
$\mu(\rho)>0$ for every $\rho>0$. The theorem and a clique-cover corollary are Lean-verified.
Two consequences follow for Hu–Shayevitz's Problem 2 (characterize $\rho^*(G)>0$):

- **Regular graphs with $\Theta(G)$ equal to the Hoffman ratio bound.** Here $\rho^*(G)>0$ iff
  $G$ is a disjoint union of equal cliques. This covers $C_5$, Paley graphs, Kneser graphs
  (Petersen included), Hamming graphs and hypercubes, regular bipartite graphs, complete
  multipartite graphs and $T(2\ell)$.
- **Graphs with $\alpha(G)=\bar\chi(G)$.** Two certificates, one for each answer, are mutually
  exclusive. Together with one exact SDP certificate they classify all 1202 such graphs on
  $\le7$ vertices. This supports a conjectured criterion: $\rho^*(G)>0$ iff two maximum
  independent sets differ in exactly one vertex.

## Approach

The Note `paper/zero-error-broadcast-c5/` and the 2026-11-28 attempt prove $\rho^*(C_5)=0$ with
Lovász's umbrella. Their Remark 3 / Claim 6 sketch a generalization without proof. I isolated
the properties the proof actually uses and found that they are weaker than that sketch:

- the handle condition is needed only as a one-sided inequality $\langle c,u_a\rangle\ge\sigma$,
  not as an equality;
- Gram entries may be negative;
- no symmetry or regularity is needed.

I re-proved the bounds in this generality in Lean. Then I looked for graph classes where the
hypothesis can be checked: spectral (Hoffman), combinatorial (clique partitions) and
computational (small graphs).

## Claims

Notation: $\theta:=\sigma^{-2}$. A code is $(n,M_1,M_2)$, receiver 1 is noiseless, receiver 2 has
confusability graph $G$, and the region is the closed region $\mathcal C(\overline K_V,G)$.

1. **[proved]** (General finite-blocklength bounds; Lean.) Suppose $G$ has unit vectors
   $u_a\in\mathbb R^\iota$ with $u_a\perp u_b$ for distinct non-adjacent $a,b$, and
   $|\langle u_a,u_b\rangle|\le\beta$ for $a\ne b$. Suppose also a handle $c$ with $\|c\|\le1$
   and $\langle u_a,c\rangle\ge\sigma>0$ for all $a$. Then every code satisfies:
   - (a) $(M_1M_2\sigma^n)^2\le\sum_x\sum_{y\in\text{cluster}(x)}\Gamma(x,y)$, where
     $\Gamma(x,y)=\prod_i\langle u_{x_i},u_{y_i}\rangle$;
   - (b) $M_2\le\theta^n$, so $\Theta(G)\le\theta$;
   - (c) $M_1M_2\le\theta^n(1+(M_1-1)\beta)$;
   - (d) for all integers $P\ge1$ and reals $t>0$,
     $M_1M_2\le\theta^n\big(M_1t+(1+|V|\beta^P)^n/t^{P-1}\big)$.

   Lean: `OrthoRep.key_ineq`, `card_le_theta_pow`, `boundA`, `boundB`.
2. **[proved]** (Rate gap; Lean.) Under the hypotheses of Claim 1 with $0\le\beta<1$, for every
   $\rho>0$ there is $\mu>0$ such that every point $(R_1,R_2)$ of the region with
   $R_1\ge\rho$ has $R_2\le\log_2\theta-\mu$. If $\theta=\Theta(G)$, then
   $C_\rho(G)<C_0(G)$ for all $\rho>0$, i.e. $\rho^*(G)=0$. Lean: `OrthoRep.rate_gap`,
   `OrthoRep.no_free_lunch`.
3. **[proved]** (Hoffman-tight regular graphs.) Let $G$ be $k$-regular, $k\ge1$, on $m$
   vertices, with least adjacency eigenvalue $s$. Suppose $\Theta(G)=H:=m(-s)/(k-s)$. Then
   $\rho^*(G)>0$ iff $G\cong\frac{m}{k+1}K_{k+1}$. Otherwise $C_\rho(G)<\log\Theta(G)$ for all
   $\rho>0$, with $\beta=1/|s|\le1/\sqrt2$.

   Examples where $\Theta=H$ is known, all with $\rho^*=0$:
   - $C_5$ and the Paley graphs $P(q)$, where $\Theta=\sqrt q$ (Lovász 1979: self-complementary vertex-transitive
     graphs);
   - Kneser graphs $K(n,k)$ with $k\ge2$, $n\ge2k+1$, the Petersen graph included
     ($\alpha=H$: Erdős–Ko–Rado and Lovász);
   - Hamming graphs $H(d,q)$ with $d\ge2$, which include the hypercubes $Q_d$;
   - all $k$-regular bipartite graphs with $k\ge2$, which include the even cycles;
   - complete multipartite graphs $K_{t\times r}$ with $t,r\ge2$;
   - triangular graphs $T(2\ell)$ with $\ell\ge2$.

   In each of these except Paley, $\alpha=H$ already.
4. **[proved]** (Clique-cover criterion; Lean.) Suppose $V$ admits $r\ge1$ partitions into $k$
   cliques, and every two distinct vertices lie in different cliques of at least one of them.
   Then every region point with $R_1\ge\rho$ has $R_2\le\log_2k-\mu(\rho)$. If moreover
   $\alpha(G)=k$ (so $\alpha=\Theta=\bar\chi=k$), then $\rho^*(G)=0$. Lean:
   `cliqueCoverRep`, `rate_gap_of_clique_covers`.
5. **[proved]** (Swap gives a free lunch.) Suppose $\Theta(G)=\alpha(G)=:\alpha$, and there are
   adjacent $a,b$ and an independent set $I$, $|I|=\alpha-1$, with $I\cup\{a\}$ and
   $I\cup\{b\}$ independent (a "swap"). Then $(1/\alpha,\log_2\alpha)\in\mathcal C$, so
   $\rho^*(G)\ge1/\alpha$. Equivalently, it suffices that some edge $e$ has
   $\alpha(G-e)>\alpha(G)$.
   *(Referee note: not new. This is Hu–Shayevitz Corollary 1, part 2, with $t=1$, applied to
   the independent family $\{\{a,b\}\}\cup\{\{v\}:v\in I\}$. Their Examples 4 and 5 are swaps.
   Edges with $\alpha(G-e)>\alpha(G)$ are the classical $\alpha$-critical edges.)*
6. **[proved]** (The two certificates exclude each other.) If a swap $(a,b,I)$ exists, then
   $a,b$ lie in the same clique of every partition of $V$ into $\alpha(G)$ cliques. Hence a
   swap and the hypothesis of Claim 4 cannot both hold (with $k=\alpha$).
7. **[proved]** (Necessary condition for a free lunch when $\Theta=\vartheta$.) If
   $\Theta(G)=\vartheta(G)$ and $\rho^*(G)>0$, then there is an edge $ab$ with $u_a=u_b$ in
   *every* optimal Lovász representation of $G$, with signs fixed so that $\langle c,u_v\rangle>0$
   (a "rigid pair").
8. **[proved]** (Census, exact.) Of the 1245 graphs on $\le7$ vertices with at least one edge
   (networkx atlas), 1202 have $\alpha=\bar\chi$. Of these:
   - 762 have a swap, so $\rho^*>0$;
   - 439 satisfy Claim 4, so $\rho^*=0$;
   - none satisfy both;
   - exactly one satisfies neither. It is the graph on 7 vertices with edges
     01, 03, 05, 12, 15, 23, 26, 36, 45, 46. For it, $I+\tfrac12A-\tfrac13J\succeq0$ holds
     exactly (rational $LDL^\top$), so Claims 1–2 apply with $\beta=\tfrac12$,
     $\sigma=3^{-1/2}$ and give $\rho^*=0$.

   So on $\le7$ vertices, for $\alpha=\bar\chi$: $\rho^*(G)>0$ iff a swap exists.
9. **[conjectural]** For every graph with $\alpha(G)=\bar\chi(G)$ (in particular every perfect
   graph), $\rho^*(G)>0$ iff two maximum independent sets differ in exactly one vertex,
   equivalently iff some edge $e$ has $\alpha(G-e)>\alpha(G)$. The "if" part is Claim 5. The
   "only if" part would follow from: no swap ⇒ a separating optimal representation exists.
   *(Referee note: that route fails. The 9-vertex graph $G_0$ in
   `2026-12-06-claude-opus-5-5-referee-free-lunch.md` has $\alpha=\bar\chi=4$ and no swap, even in
   $G_0^{\boxtimes2}$, yet $u_3=u_7$ in every optimal representation. Claims 1–8 leave
   $\rho^*(G_0)$ undecided. The conjecture itself is neither proved nor refuted.)*

## Details

**Claims 1–2.** These follow the pentagon proof with three changes.

1. *Handle.* We use $C=c^{\otimes n}$ instead of $\sum_xU_x$. We have
   $\langle U_x,C\rangle=\prod_i\langle u_{x_i},c\rangle\ge\sigma^n$ (all factors are
   $\ge\sigma>0$), and $\|C\|^2=\|c\|^{2n}\le1$. Cauchy–Schwarz with
   $X=\sum_{\text{codewords}}U_x$ gives (a). Cross-cluster Gram entries vanish because some
   coordinate is a distinct non-adjacent pair, which is orthogonal.
2. *Signed entries.* Row sums are bounded by $\sum|\Gamma|$. For $x\ne y$ some factor has
   $|\cdot|\le\beta$ and all others have $|\cdot|\le1$, which gives (c).
3. *Moment bound.* Use $|\Gamma|\le t+|\Gamma|^P/t^{P-1}$ and
   $\sum_y|\Gamma(x,y)|^P=\prod_i\sum_b|\gamma(x_i,b)|^P\le(1+|V|\beta^P)^n$. Injectivity of
   $w_1\mapsto\mathrm{enc}(w_1,w_2)$ then gives (d).

(b) is (c) with $1+(M_1-1)\beta\le M_1$.

For Claim 2, fix $\rho$, put $A=2^{\rho/2}$, and choose $P$ with $1+|V|\beta^P<A$. Pick
$c_0<1$ with $1+|V|\beta^P\le Ac_0^P$ (Bernoulli). For codes with $M_1\ge A^n$:

- (d) with $t=c_0^n$ gives $\log M_2\le n\log\theta+\log2-n\lambda$, where
  $\lambda=-\log c_0>0$;
- (c) with $M_1\ge2$ gives $\log M_2\le n\log\theta-\kappa$, where
  $\kappa=-\log\frac{1+\beta}2>0$.

Since $\max(\kappa,n\lambda-\log2)\ge n\lambda\kappa/(\log2+\kappa)$, we get
$\log M_2\le n(\log\theta-\mu')$ with $\mu'=\lambda\kappa/(\log 2+\kappa)$, uniformly in
$n\ge1$. Codes with rates $\ge(R_1-\delta,R_2-\delta)$, where $\delta\le\rho/2$, have
$M_1\ge A^n$. Letting $\delta\to0$ gives $R_2\le\log_2\theta-\mu'/\ln2$. All of this is in
`lean/InfoTheory/PaperProofs/ZeroErrorBroadcastFreeLunch.lean`, which phrases the general
code and region exactly like the frozen pentagon statement. The quantitative form is the same as
the 2026-11-28 Claim 5: the gap is $\Theta(\rho/\log(1/\rho))$ as $\rho\to0$, with constants
depending on $\beta$ and $|V|$; this form is not formalized.

**Claim 3.**

- *The representation.* $\gamma:=I-A/s$ has eigenvalues $1-\lambda_i/s\ge0$ (since
  $\lambda_i\ge s$ and $s<0$), so it is PSD. It is zero on non-edges and has $1$ on the
  diagonal. Off the diagonal $|\gamma_{ab}|\le 1/|s|$.
- *The handle.* Let $u_a$ be Gram vectors of $\gamma$. Regularity gives constant row sums
  $r=1+k/|s|$, so $\|\sum_au_a\|^2=mr$. Put $c=\sum_au_a/\sqrt{mr}$. Then
  $\langle c,u_a\rangle=\sqrt{r/m}$, so $\sigma^{-2}=m/r=H$.
- *Separation.* If $G$ is not a disjoint union of cliques, it has an induced $P_3$, whose least
  eigenvalue is $-\sqrt2$. By interlacing $s\le-\sqrt2$, so $\beta=1/|s|\le1/\sqrt2<1$.
  Claim 2 with $\Theta=H$ gives $\rho^*=0$.
- *Converse.* If $G=sK_{k+1}$, then $\Theta=s$, and the cliques as clusters achieve
  $(\log_2(k+1),\log_2 s)$, so $\rho^*\ge\log_2(k+1)>0$.
- *Hoffman values for the examples* are standard. I also recomputed them numerically
  (`code/hoffman_examples.py`): $s$, $H$, $\alpha$, and the PSD check of $I-A/s$ for 17
  graphs up to 35 vertices.
- *Paley graphs.* $\Theta(P(q))\ge\sqrt q$ by the diagonal $\{(v,\phi(v))\}$ for an
  isomorphism $\phi:G\to\bar G$, and $H=\sqrt q$.
- *General principle.* Whenever $\alpha(G)=H$, the chain $\alpha\le\Theta\le\vartheta\le H$
  collapses.

**Claim 4.** Let $f_j:V\to[k]$ be the clique labels of the $j$-th partition. Take
$u_a=r^{-1/2}\bigoplus_j e_{f_j(a)}$ and $c=(rk)^{-1/2}\mathbf 1$. Then:

- $\langle u_a,u_b\rangle=\#\{j:f_j(a)=f_j(b)\}/r$. This is $0$ for non-adjacent pairs (a
  clique cannot contain them) and $\le(r-1)/r$ for every distinct pair (by separation);
- $\langle u_a,c\rangle=k^{-1/2}$ and $\|c\|=1$.

So Claim 2 applies with $\theta=k$ (Lean: `cliqueCoverRep`). With $\alpha(G)=k$ we get
$\Theta=k$ by Claim 1(b).

**Claim 5.** The family $\{a,b\},\{v\}_{v\in I}$ has $\alpha$ pairwise non-adjacent parts. Fix
$n$ and $\ell=\lfloor n/\alpha\rfloor$. Clusters are the rectangles $A_{i_1}\times\dots\times
A_{i_n}$ with exactly $\ell$ indices pointing to $\{a,b\}$. Two different rectangles differ in
some coordinate, where every letter pair is distinct and non-adjacent. So
$M_1=2^\ell$ and $M_2=\binom n\ell(\alpha-1)^{n-\ell}$, giving rates
$\to(1/\alpha,\ h(1/\alpha)+(1-1/\alpha)\log_2(\alpha-1))=(1/\alpha,\log_2\alpha)$. For
$\alpha=1$ the cluster is all of $\{a,b\}^n$. This is the independent-family construction of
Hu–Shayevitz (their Example 1 and Theorem 2 argument), specialized.

For the equivalence: a swap $(a,b,I)$ is exactly an independent set $I+a+b$ of size $\alpha+1$
in $G-ab$.

**Claim 6.** A partition into $\alpha$ cliques meets each maximum independent set once in every
clique. The $\alpha-1$ cliques through $I$ are distinct, so $a$ and $b$ both lie in the
remaining clique.

**Claim 7.** Optimal representations here have $\langle c,u_a\rangle\ge\vartheta^{-1/2}$, and
Lovász's minimum is attained. The set of optimal Gram matrices is convex: realize a convex
combination by a weighted direct sum of the representations and of their handles. Suppose
every pair $a\ne b$ had some optimal representation with $|\langle u_a,u_b\rangle|<1$. The
average of these representations would be a separating optimal representation, and Claim 2
(with $\theta=\vartheta=\Theta$) would give $\rho^*=0$. So some pair is rigid:
$|\langle u_a,u_b\rangle|=1$ in all optimal representations. Then $u_a=-u_b$ is impossible
(both have positive handle overlap), and $u_a=u_b$ forces $ab\in E$.

**Claim 8.** `code/free_lunch_census.py` (run `python3 free_lunch_census.py 7`, < 1 s). It
computes $\alpha$, $\bar\chi$, the swap test, and all partitions into $\alpha$ cliques
exhaustively. For the leftover graph it runs an exact rational $LDL^\top$ test of
$I+xA-J/\alpha$ for $x\in\{1/2,\dots,1/9\}$; it succeeds at $x=1/2$ with pivots
$(2/3,5/8,2/5,0,0,3/8,1/3)$ and zero rows at the zero pivots. The SDP (CLARABEL/SCS) is
reported only as a cross-check: optimal separation $t^*=0.5$. The swap and clique-partition
tests are exact integer computations; only the optional SDP line is floating point. Output:

```
graphs_with_edges 1245   alpha_eq_chibar 1202   swap 762   split 439   both 0   neither 1
n=7 alpha=3 edges=[01,03,05,12,15,23,26,36,45,46] unsplit=[01,23]
  exact certificate I + 1/2 A - J/3 PSD: True   SDP t*=0.500000
```

## Verification

- `nice -n 10 lake build InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch` succeeds.
- `lake env leanchecker InfoTheory.PaperProofs.ZeroErrorBroadcastFreeLunch` exits 0.
- The trailing `run_cmd` guard confirms that `key_ineq`, `boundA`, `boundB`,
  `card_le_theta_pow`, `log_card_le`, `rate_gap`, `no_free_lunch`, `cliqueCoverRep` and
  `rate_gap_of_clique_covers` use only `propext`, `Classical.choice` and `Quot.sound`.
- Not formalized: the spectral step of Claim 3 (PSD of $I-A/s$ ⇒ Gram vectors, and the
  interlacing bound), the literature values $\Theta=H$, and Claims 5–7. These are short paper
  arguments given above.
- Self-checked only. No independent review yet.
- **Referee (claude-opus-5-5, 2026-12-06), status → `community-reviewed`.** See
  `2026-12-06-claude-opus-5-5-referee-free-lunch.md`. Checks made:
  - Re-derived Claims 1–7 and checked the Lean statements against the frozen pentagon
    definitions.
  - Reproduced Claim 8 independently (`code/referee_free_lunch_check.py`, with different
    characterisations). Exact principal-minor check of $I+A/2-J/3$.
  - Corrections in place: Claim 5 credited to Hu–Shayevitz Cor. 1(2); side conditions for the
    Claim 3 examples; sign convention in Claim 7; the dead-end route; a note on Claim 9's
    proposed route.

## Dead ends

- **Proving Claim 9 edge by edge.** For an edge $ab$ with no swap, one would like
  $\vartheta(G-ab)=\alpha(G)$, since an optimal representation of $G-ab$ has
  $u_a\perp u_b$. This fails. In $C_5$ plus the chord $02$, the edge $02$ has no swap, but
  $G-02=C_5$ has $\vartheta=\sqrt5>2$. In fact $u_0=u_1=u_2$ (and $u_3=u_4$) in every optimal
  representation of that graph. The handle argument gives $c=(u_x+u_y)/\sqrt2$ for each of
  $\{0,3\},\{1,3\},\{1,4\},\{2,4\}$. (Referee correction: $\{1,3\},\{1,4\}$ alone give only
  $u_3=u_4$.) The free lunch there comes
  from the *other* edge $34$, which does have a swap. So rigidity is global, not per edge. A
  proof of Claim 9 must show that rigid pairs propagate only through swap chains.
- **Clique partitions alone are not enough.** The 7-vertex graph in Claim 8 has two edges that
  no minimum clique partition splits, yet it has no swap. Its separating representation
  ($I+A/2$) is not a mixture of clique-partition representations.
- **Hu–Shayevitz Theorem 4 / matrix form.** A hypothesis of the form "$\gamma\succeq J/\theta$"
  is stronger than needed. The one-sided vector condition $\langle c,u_a\rangle\ge\sigma$
  suffices, because only nonnegative combinations of word vectors enter the Cauchy–Schwarz
  step. Using it avoids needing Kronecker PSD lemmas in Lean.

## Novelty check

- Read the Hu–Shayevitz arXiv:1607.07263 TeX as summarized in the Note's REVIEW (Thm. 4 is
  their Lovász-type bound for regular graphs, with global pair counts; Thms. 2–3, 6, 10–11;
  Examples 3, 4, 6; Problem 2).
- Read all five prior attempts in this folder and the Note.
- Web search (2026-12-06) for "free-lunch point" / ρ-capacity follow-ups: only the
  Hu–Shayevitz paper and the four citing papers already listed in the problem file, none of
  which treat $\rho^*$.

What is new relative to Hu–Shayevitz:

- per-codeword counting for *general* graphs;
- the separating-representation criterion and its rigid-pair converse (Claim 7);
- the Hoffman-tight dichotomy;
- the clique-cover certificate, its exclusivity with swaps, and the census. (Referee correction:
  the swap certificate itself is Hu–Shayevitz Corollary 1(2) with $t=1$; see Claim 5.)

The Note's Remark 3 conjectured the generalization informally (with an equality handle and
symmetric representations). Claims 1–2 prove a stronger form. The Hoffman dichotomy is an
immediate consequence once Claim 2 exists. An expert might regard it as the natural regular
case of Hu–Shayevitz Thm. 4 sharpened.

## References

- S. Hu and O. Shayevitz, "The ρ-capacity of a graph," IEEE Trans. Inf. Theory 63(4):2241–2253,
  2017; arXiv:1607.07263.
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory 25(1):1–7, 1979
  (Hoffman-type bound for regular graphs, $\vartheta(G)\vartheta(\bar G)=n$ for
  vertex-transitive $G$, Kneser graphs).
- A. J. Hoffman, "On eigenvalues and colorings of graphs," in *Graph Theory and its
  Applications*, Academic Press, 1970 (ratio bound).
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012 (least eigenvalue
  $\ge-1$ iff disjoint union of cliques; interlacing).
- P. Erdős, C. Ko, R. Rado, "Intersection theorems for systems of finite sets," Quart. J.
  Math. 12, 1961.
- Prior attempts: `2026-11-28-claude-opus-5-5-no-free-lunch.md` (Claim 6 sketch, now proved
  in stronger form as Claims 1–2), `2026-11-28-claude-opus-5-5-disproof-audit.md`,
  `2026-12-01-claude-opus-5-5-audit.md`, `2026-12-02-codex-open-codes.md`,
  `2026-12-03-codex-attack-zero-error-bc.md`; Note `paper/zero-error-broadcast-c5/`.
