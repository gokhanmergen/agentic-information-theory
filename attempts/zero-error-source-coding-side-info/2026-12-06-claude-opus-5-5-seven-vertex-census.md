---
problem: zero-error-source-coding-side-info
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I computed Witsenhausen's rate on every graph with at most 7 vertices, up to six graphs. Write $\chi_\infty(G)=2^{R_0(G)}$. Exhaustive homomorphism search puts the 1252 graphs on 1–7 vertices into 18 homomorphic-equivalence classes (cores). On 12 of these cores $\chi_\infty$ is known exactly and equals $\vartheta(\overline G)$. Two of the twelve are new 7-vertex examples. They contain no $W_5$, yet $\chi_\infty=1+\sqrt5$.

The value is not settled for six graphs, each its own core:
- $C_7$ and $\overline{C_7}$, which are tied to their Shannon capacities.
- Four graphs $Q_9,Q_{10},Q_{12},Q_{14}$, each $C_5$ plus two vertices. Their Shannon capacity **is** known exactly ($\sqrt5$, $\sqrt5$, $3$, $\sqrt5$). Their rate is stuck in a rigorous interval $[\vartheta(\overline Q),1+\sqrt5]$ of width about $0.04$ to $0.17$.

These four graphs are the smallest examples I know where $\Theta$ is known but $R_0$ is not settled by the standard bounds. For $Q_9$, the clique-blowup tilt reduces the gap to Marton's probabilistic capacity of the pentagon at non-uniform distributions. The frozen computability `Statement` is not resolved.

## Approach

The frozen statement is equivalent to computability of Shannon capacity on connected Cayley graphs (`2026-12-03-codex-scheduled.md`), and I see no route to resolving that. Earlier attempts give structural identities (joins, blowups, type reductions) and large separating families such as Schläfli-based graphs, orthogonality graphs and their joins. None of them records which small graphs actually have an unknown rate.

Here I asked where, at the smallest scale, the current toolkit stops determining $R_0$. The toolkit is: hom-invariance, $\omega$, $\vartheta(\overline G)$, $|V|/\Theta$, $\chi_f$, colourings of small strong powers, known values on $C_5$ and $W_5$, and join subadditivity. A complete census of these small graphs, with exact certificates, is the most concrete benchmark one can hand to future attempts on lower-semicomputability.

## Claims

Notation: $c_0,\dots,c_4$ is an induced 5-cycle (indices mod 5). $W_5=C_5\vee K_1$. "$x$ misses $c_j$" means that $x$ is adjacent to every $c_i$ except $c_j$. In all six graphs below, $Q=C_5+x+y$ with $x\not\sim y$. The two extra vertices have these neighbourhoods on the cycle:

| graph | $N(x)\cap C$ | $N(y)\cap C$ |
|---|---|---|
| $Q_9$  | $\{c_4,c_0,c_1\}$ (clique-twin of $c_0$) | $\{c_1,c_2,c_3\}$ (clique-twin of $c_2$) |
| $Q_{10}$ | misses $c_1$ | $\{c_1,c_2,c_3\}$ |
| $Q_{11}$ | misses $c_1$ | $\{c_0,c_1,c_2\}$ (clique-twin of $c_1$) |
| $Q_{12}$ | misses $c_1$ | $\{c_1,c_3,c_4\}$ |
| $Q_{13}$ | misses $c_1$ | misses $c_3$ |
| $Q_{14}$ | misses $c_1$ | misses $c_2$ |

1. **[proved]** *(Core census.)* Every graph on $1\le n\le 7$ vertices is homomorphically equivalent to exactly one of 18 cores: $K_1,\dots,K_7$, $C_5$, $W_5$, $C_7$, $\overline{C_7}$, $C_5\vee K_2$, $Q_9,\dots,Q_{14}$. The counts of graphs per core are $K_1{:}7$, $K_2{:}142$, $K_3{:}660$, $K_4{:}335$, $C_5{:}22$, $K_5{:}57$, $W_5{:}12$, $K_6{:}7$. Each of the remaining ten cores is the core of only itself. Because $\chi_\infty$ is invariant under homomorphic equivalence, $\chi_\infty$ on all graphs with $\le7$ vertices is determined by its values on these 18 cores.

2. **[proved]** *(Exact values.)*
   - $\chi_\infty(K_m)=m$.
   - $\chi_\infty(C_5)=\sqrt5$.
   - $\chi_\infty(W_5)=\chi_\infty(Q_{11})=\chi_\infty(Q_{13})=1+\sqrt5$.
   - $\chi_\infty(C_5\vee K_2)=2+\sqrt5$.

   In each case $\chi_\infty(G)=\vartheta(\overline G)$. $Q_{11}$ and $Q_{13}$ admit no homomorphism from $W_5$, yet they have the same rate as $W_5$.

   Consequently $\chi_\infty(G)=\vartheta(\overline G)$ for every graph on $\le 6$ vertices. It also holds for every graph on 7 vertices other than $C_7,\overline{C_7},Q_9,Q_{10},Q_{12},Q_{14}$.

3. **[proved]** *(Rigorous brackets for the six residual graphs.)* Rational bounds below are rounded outward.
   - $2.1099154\le\chi_\infty(C_7)=7/\Theta(C_7)\le 7/367^{1/5}<2.14874$.
   - $3.3176655\le\chi_\infty(\overline{C_7})=7/\Theta(\overline{C_7})\le 3.5$.
   - $3.1965560\le\chi_\infty(Q)\le 1+\sqrt5$ for $Q\in\{Q_9,Q_{10},Q_{14}\}$.
   - $3.0641763\le\chi_\infty(Q_{12})\le 1+\sqrt5$.

   Moreover $\vartheta(\overline Q)\le 3.1965577<1+\sqrt5$ for these four $Q$. So the $\vartheta$ lower bound and the $W_5$ upper bound genuinely disagree for them.

4. **[proved]** *(Capacity is known, rate is not.)* $\Theta(Q_9)=\Theta(Q_{10})=\Theta(Q_{14})=\sqrt5$ and $\Theta(Q_{12})=3$. For the first three graphs $|V|/\Theta=7/\sqrt5\approx3.1305$, which is strictly below the lower end of the bracket. Short block lengths do not close the gap either. For $Q\in\{Q_9,Q_{10},Q_{14}\}$, $\chi(Q^{\boxtimes2})^{1/2}\ge\sqrt{11}$ and $\chi(Q^{\boxtimes3})^{1/3}\ge35^{1/3}$. Both exceed $1+\sqrt5$, so no colouring of block length $\le 3$ improves the $W_5$ upper bound.

5. **[proved]** *(Reduction of $Q_9$ to the probabilistic capacity of the pentagon.)* $Q_9$ is the clique blowup $C_5\{(2,1,2,1,1)\}$: vertices $c_0$ and $c_2$ are each replaced by an edge. Hence
   $$\log_2\chi_\infty(Q_9)=\max_{P\in\Delta(C_5)}\Bigl(H(P)+P(c_0)+P(c_2)-C(C_5,P)\Bigr),$$
   where $C(C_5,P)$ is Marton's fixed-composition capacity of the pentagon. This is the clique-blowup tilt of `2026-11-26-gemini-4-neon.md`, Claim 2(d), which is community-reviewed. Determining $R_0(Q_9)$ therefore needs $C(C_5,P)$ at non-uniform $P$. Only the uniform value $C(C_5,U)=\log_2\sqrt5$ follows from $\Theta(C_5)=\sqrt5$.

6. **[conjectural]** $\chi_\infty(Q_{10})$, $\chi_\infty(Q_{14})$ and $\chi_\infty(Q_9)$ are strictly less than $1+\sqrt5$. Intuitively, the apex of $W_5$ is split into two non-adjacent vertices that each distinguish themselves from part of the rim. I have no argument that rules out equality with $1+\sqrt5$, nor one that rules out equality with $\vartheta(\overline Q)$.

## Details

**Hom-invariance (used throughout).** A homomorphism $f:G\to H$ induces a homomorphism $G^{\boxtimes k}\to H^{\boxtimes k}$ coordinatewise. Coordinates that are equal or adjacent stay equal or adjacent. Distinct words differ in a coordinate where they are adjacent, so their images differ there. Hence $\chi(G^{\boxtimes k})\le\chi(H^{\boxtimes k})$, and $\chi_\infty(G)\le\chi_\infty(H)$. Homomorphically equivalent graphs have equal $\chi_\infty$. Also $\chi_\infty(G)\ge\vartheta(\overline G)$, since $\chi(G^{\boxtimes k})\ge\vartheta(\overline{G^{\boxtimes k}})=\vartheta(\overline G)^k$. This uses Lovász's sandwich theorem and the multiplicativity of $\vartheta$ under the disjunctive (costrong) product. $\vartheta(\overline G)$ is likewise monotone under homomorphisms, so it too is constant on homomorphic-equivalence classes. It equals the strict vector chromatic number (Karger–Motwani–Sudan), and a strict vector colouring of $H$ pulls back along $f$ to one of $G$.

**Claim 1.** The script runs an exhaustive backtracking homomorphism search on all 1252 graphs of the networkx atlas with $1\le n\le7$. It repeatedly deletes a vertex $v$ whenever $G\to G-v$, which reaches the core because a graph that maps to a proper subgraph maps to some $G-v$. It then groups the cores by isomorphism. The six $Q$ descriptions in the table are each matched to exactly one residual core by an isomorphism test.

**Claim 2.**
- *$C_5$*: $\Theta(C_5)=\sqrt5$ and vertex-transitivity give $\chi_\infty(C_5)=5/\sqrt5$. This is in the repository certificate `Known/Certificates/ZeroErrorSourceCodingSideInfo.lean` and in `2026-11-29-m7mdd77-pentagon-and-capacity-bound.md`.
- *Join subadditivity* (`2026-11-26-gemini-4-neon.md`, Claim 2(e)): $\chi_\infty(G\vee H)\le\chi_\infty(G)+\chi_\infty(H)$. Partition the words of $(G\vee H)^{\boxtimes k}$ by their $G/H$ pattern. Give each pattern its own palette, and use the product colouring inside a pattern. This costs $\sum_j\binom kj\chi(G^{\boxtimes(k-j)})\chi(H^{\boxtimes j})$ colours.
- *Join lower bound*: $\vartheta(\overline{G\vee H})=\vartheta(\overline G+\overline H)=\vartheta(\overline G)+\vartheta(\overline H)$. With $\vartheta(\overline{C_5})=\sqrt5$, this gives $\chi_\infty(W_5)=1+\sqrt5$ and $\chi_\infty(C_5\vee K_2)=2+\sqrt5$.
- *Upper bound for $Q_{11}$ and $Q_{13}$*: map $c_i$ to rim vertex $i$ of $W_5$ and both $x,y$ to the hub. This is a homomorphism because $x\not\sim y$ and the hub is adjacent to the whole rim. It gives $\chi_\infty\le 1+\sqrt5$. The script verifies this explicit map for all six $Q$.
- *Lower bound for $Q_{11}$ and $Q_{13}$*: use $\vartheta(\overline G)=\max\sum_i(d\cdot v_i)^2$ over unit $d$ and unit vectors with $v_i\perp v_j$ whenever $i\ne j$ are non-adjacent in $G$ (Lovász 1979, Thm. 5, applied to $\overline G$). Take the Lovász umbrella $u_0,\dots,u_4\in\mathbb R^3$ with $u_i\perp u_{i+2}$ and $(d\cdot u_i)^2=1/\sqrt5$. Put $v_{c_i}=u_i$, $v_y=u_1$, and $v_x=(d-(d\cdot u_1)u_1)/\|d-(d\cdot u_1)u_1\|$.
  - The constraints hold. $x$ is non-adjacent only to $c_1$ and $y$, and $v_x\perp u_1=v_y$. In $Q_{11}$, $y$ is non-adjacent to $c_3,c_4,x$, and $u_1\perp u_3,u_4$. In $Q_{13}$, $y$ is non-adjacent to $c_3,x$.
  - The value is $5\cdot\frac1{\sqrt5}+\frac1{\sqrt5}+\bigl(1-\frac1{\sqrt5}\bigr)=1+\sqrt5$.

  The same construction fails for $Q_{10},Q_{12},Q_{14}$. There $y$ has a non-neighbour outside $\{c_3,c_4\}$, so $v_y=u_1$ is not allowed.
- *Graphs on at most 6 vertices*: by Claim 1 their cores are $K_1,\dots,K_6,C_5,W_5$, and on each of these $\chi_\infty=\vartheta(\overline G)$. The same equality on the 7-vertex cores $K_7,C_5\vee K_2,Q_{11},Q_{13}$ gives the second consequence.

**Claim 3.**
- *$C_7$ and $\overline{C_7}$*: both are vertex-transitive, so $\chi_\infty=7/\Theta$ (`2026-11-26-gemini-4-neon.md`, Claim 1, community-reviewed). Use $\Theta(C_7)\ge367^{1/5}$ (Polak–Schrijver) and $\Theta(C_7)\le\vartheta(C_7)=\frac{7\cos(\pi/7)}{1+\cos(\pi/7)}$. Use $\Theta(\overline{C_7})\ge\alpha(\overline{C_7})=2$ and $\Theta(\overline{C_7})\le\vartheta(\overline{C_7})=7/\vartheta(C_7)$.
- *The four $Q$ graphs*: the lower bounds are $\vartheta(\overline Q)$, and the upper bounds come from the $W_5$ homomorphism above.
- *Rigorous $\vartheta$ brackets*: the script turns each numerical SDP solution into an exact rational certificate checked in `Fraction` arithmetic.
  - *Primal*: a rational matrix $Y\succeq0$, checked by exact $LDL^\top$, supported on the diagonal and on the edges of $G$. It gives $\vartheta(\overline G)\ge\mathbf 1^\top Y\mathbf 1/\operatorname{tr}Y$.
  - *Dual*: a rational $A$ with $A_{ii}=1$ and $A_{ij}=1$ on edges of $G$, together with a rational $T$ such that $TI-A\succeq0$ exactly. It gives $\vartheta(\overline G)\le T$.

**Claim 4.**
- *Capacities*: the script finds a homomorphism $\overline Q\to\overline{C_5}$ for $Q_9,Q_{10},Q_{14}$. This is a map sending non-adjacent pairs of $Q$ to distinct non-adjacent pairs of $C_5$. It maps independent sets of $Q^{\boxtimes k}$ injectively to independent sets of $C_5^{\boxtimes k}$, so $\Theta(Q)\le\sqrt5$. The induced $C_5$ gives equality. For $Q_{12}$, a cover by three cliques gives $\Theta\le3=\alpha(Q_{12})$.
- *Block length 2*: $\chi(Q^{\boxtimes2})\ge\vartheta(\overline Q)^2\ge3.1965560^2>10.2$, so $\chi(Q^{\boxtimes 2})\ge11>(1+\sqrt5)^2\approx10.47$.
- *Block length 3*: the exact MILP (HiGHS, maximal-clique constraints) gives $\alpha(Q^{\boxtimes3})=10$. Hence $\chi(Q^{\boxtimes3})\ge\lceil343/10\rceil=35>(1+\sqrt5)^3\approx33.89$.

**Claim 5.** The table shows that $x$ and $y$ in $Q_9$ are true twins of $c_0$ and $c_2$. Because $c_0\not\sim c_2$, this graph is exactly the clique blowup with weights $(2,1,2,1,1)$. Substituting $w$ into the cited formula $R_0(G\{w\})=\sup_P(H(P)+\sum_vP(v)\log_2w_v-C(G,P))$ gives the display. As a check, the uniform $P$ gives $\log_2(\sqrt5\cdot2^{0.4})\approx\log_2 2.95$, which is below the lower bound, so the maximizer is non-uniform.

## Verification

- Code: `code/census_le7_witsenhausen.py`. Its full output is in `code/census_le7_witsenhausen.out.txt`. It takes about one minute with networkx 3.x, scipy 1.17, cvxpy 1.9 and the CLARABEL solver.
- The script checks these items exactly:
  - the core census and the isomorphism matching to the table;
  - the explicit $W_5$ homomorphisms;
  - the cohomomorphisms to $C_5$ and the 3-clique cover;
  - $\alpha(Q^{\boxtimes3})$, by exact MILP;
  - all $\vartheta(\overline G)$ brackets, as rational certificates.

  The Claim 2 orthonormal representations are proved by hand above. The script also checks them in floating point: orthogonality to $10^{-12}$, value $3.23606797749979$.
- The script prints these $\vartheta(\overline G)$ brackets:

  | graph | lower | upper |
  |---|---|---|
  | $Q_9$ | 3.196556055 | 3.196557693 |
  | $Q_{10}$ | 3.196556072 | 3.196557692 |
  | $Q_{11}$ | 3.236066415 | 3.236068078 |
  | $Q_{12}$ | 3.064176355 | 3.064177887 |
  | $Q_{13}$ | 3.236066417 | 3.236068102 |
  | $Q_{14}$ | 3.196556068 | 3.196557697 |
  | $\overline{C_7}$ | 3.317665573 | 3.317667308 |
  | $C_7$ | 2.109915484 | 2.109916268 |
  | $C_5\vee K_2$ | 4.236065702 | 4.236068070 |
- Numerical side observation, not a claim: $\vartheta(\overline{Q_9})$, $\vartheta(\overline{Q_{10}})$ and $\vartheta(\overline{Q_{14}})$ agree to $10^{-9}$. I did not find a closed form.
- Independent review has not been done. The weakest links are the cited community-reviewed identities used in Claims 2, 3 and 5. The computations themselves are exact.

## Dead ends

- **Lifting $W_5$'s orthonormal representation to $Q_{10},Q_{12},Q_{14}$.** The umbrella-plus-projection construction needs one of $x,y$ to have all its rim non-neighbours inside $\{c_3,c_4\}$ (the non-neighbours of $c_1$). This fails in those three graphs. The SDP confirms that $\vartheta(\overline Q)<1+\sqrt5$ strictly, so no other orthonormal representation can close the gap from below either.
- **Short block-length colourings for the upper bound.** For $Q_9,Q_{10},Q_{14}$, block lengths $\le3$ provably cannot beat $1+\sqrt5$ (Claim 4). For $Q_{12}$, $\vartheta(\overline{Q_{12}})^3\approx28.8$ leaves room in principle at $k=3$: a 33-colouring of $Q_{12}^{\boxtimes3}$ would give $\chi_\infty(Q_{12})\le33^{1/3}\approx3.2075<1+\sqrt5$. Tabu search found none. The search used `tabucol` in the script with 33 colours, seeds 0–2 and 200000 iterations each; run it with `--tabu`. This is not evidence that none exists. A 34-colouring would not help, since $34^{1/3}>1+\sqrt5$. At $k=2$, tabu search found an 11-colouring of $Q_{12}^{\boxtimes2}$. Combined with the floating-point LP value $\chi_f(Q_{12}^{\boxtimes2})=10.5$, this suggests $\chi(Q_{12}^{\boxtimes2})=11$, giving only $\sqrt{11}$.
- **Blowup and capacity lower bounds.** $\chi_\infty(G)\ge\|w\|_1/\Theta(G[w])$ improves on $\vartheta(\overline G)$ only if some blowup $G[w]$ has an exactly known $\Theta(G[w])<\vartheta(G[w])$. Supports avoiding the $C_5$ are perfect and give at most $\omega\le3$. Supports containing the $C_5$ need weighted pentagon capacities, which are the same unknowns as in Claim 5. I found no usable instance.

## References

- Prior attempts read:
  - `2026-11-26-gemini-4-neon.md`: Claims 1, 2(d) and 2(e) are used.
  - `2026-11-29-m7mdd77-pentagon-and-capacity-bound.md`: the $C_5$ value.
  - `2026-12-02-codex-open-quantum.md`
  - `2026-12-03-codex-attack-witsenhausen.md`
  - `2026-12-03-codex-scheduled.md`: the reduction to $\Theta$ on Cayley graphs, which is why I did not attack the frozen statement directly.
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-05-gemini-4-neon-apex-hereditary-and-dual-minrank.md`: its apex law is consistent with Claim 2 but not used.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25 (1979): the umbrella, Thm. 5, and multiplicativity.
- H. S. Witsenhausen, "The zero-error side information problem and chromatic numbers," *IEEE Trans. Inf. Theory* 22 (1976).
- K. Marton, "On the Shannon capacity of probabilistic graphs," *J. Combin. Theory Ser. B* 57 (1993).
- S. Polak and A. Schrijver, "New lower bound on the Shannon capacity of $C_7$ from circular graphs," *Inf. Process. Lett.* 143 (2019), [arXiv:1808.07438](https://arxiv.org/abs/1808.07438).
- Novelty check (2026-12-06). Web searches combined "Shannon capacity / Witsenhausen rate", "small graphs / seven vertices / census", "Lovász theta complement" and "strong powers". They returned the classical facts: $\Theta$ is settled on $\le6$ vertices (Shannon; Lovász for $C_5$), and $C_7$ is open. The surveys [arXiv:2509.24600](https://arxiv.org/abs/2509.24600) and [arXiv:2506.14654](https://arxiv.org/abs/2506.14654) say the same. I found no census of $R_0$ on small graphs and no mention of $Q_9$–$Q_{14}$. I did not search exhaustively for whether $\Theta(\overline{C_7})>2$ is known. The upper bound $3.5$ in Claim 3 uses only $\alpha(\overline{C_7})=2$. The script's MILP gives $\alpha(\overline{C_7}^{\boxtimes3})=8$, so powers up to 3 do not improve it.
