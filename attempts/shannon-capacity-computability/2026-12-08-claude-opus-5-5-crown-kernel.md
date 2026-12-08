---
problem: shannon-capacity-computability
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I prove that the **crown reduction** from vertex-cover kernelization is exact for the Shannon
capacity. Let $C$ be a nonempty independent set whose neighbourhood $H=N(C)$ has a matching
into $C$. Then $\Theta(G)=|C|+\Theta(G-C-H)$. The equality holds at every strong power, and
for every point of the asymptotic spectrum, including $\vartheta$ and the fractional Haemers
bounds. The capacity identity is kernel-checked in Lean 4.

Consequence: repeated crown removal reduces every graph $G$ to a crown-free core $H$ with
$\Theta(G)=r+\Theta(H)$ and $|V(H)|\le 2\tau(G)-1$, where $\tau$ is the vertex cover number. So
on graphs with $\tau\le t$, $\Theta$ is computable if and only if finitely many reals are
computable: the capacities of the crown-free graphs on at most $2t-1$ vertices.

This gives a five-line proof of the $\tau\le3$ theorem in
`2026-12-05-gemini-4-neon-compound-distance-and-tau3.md`, and extends it to every $\tau$. For
$\tau\le4$ the open cores are exactly $C_7$ and the six other undetermined 7-vertex graphs of
the 2026-12-06 census. I checked that all six are crown-free, so the reduction settles none of
them. The frozen `Statement` (uniform computability) is not resolved.

## Approach

The 2026-12-05 attempt settled $\tau(G)\le3$ by a case analysis on Hall's condition between a
minimum vertex cover $S$ and $I=V\setminus S$. That case analysis is the crown decomposition of
parameterized complexity (Chor–Fellows–Juedes; Abu-Khzam et al.). I wanted to know whether the
underlying operation, deleting a crown, preserves $\Theta$ exactly. If it does, the $\tau\le3$
theorem becomes a corollary that holds for every $\tau$. The key observation is that a crown
gives cohomomorphisms in both directions between $G$ and $\overline K_{|C|}+(G-C-H)$. Additivity
against an edgeless graph then finishes the proof.

## Claims

Notation:
- A **crown** of $G$ is a pair of disjoint sets $(C,H)$ with $C\ne\emptyset$ independent,
  $N(C)\subseteq H$, and an injection $m:H\to C$ with $h\sim m(h)$.
- $R:=G-C-H$.
- $G\le G'$ means a cohomomorphism: a map preserving distinct non-adjacent pairs.

1. **[proved, Lean]** *(Crown reduction.)* For every crown with $R$ nonempty,
   $\Theta(G)=|C|+\Theta(R)$. Lean: `capacity_crown`. If $R$ is empty,
   $\Theta(G)=\alpha(G)=|C|$, because the matching edges and the unmatched vertices of $C$ form a
   clique cover of size $|C|$.
2. **[proved]** *(Every power and every spectral point.)* $G$ and $R+\overline K_{|C|}$ are
   cohomomorphically equivalent (Lean: `capacity_crown_eq_union` and its two maps). Hence, for
   every $k$,
   $$\alpha(G^{\boxtimes k})=\sum_{j=0}^k\binom kj|C|^{k-j}\alpha(R^{\boxtimes j}).$$
   Moreover $\phi(G)=|C|+\phi(R)$ for every $\phi$ in Zuiddam's asymptotic spectrum, in
   particular $\vartheta$, $\overline\chi_f$ and the fractional Haemers bounds. The same holds
   for every cohomomorphism-monotone invariant that is additive against $\overline K_c$.
3. **[proved, Lean]** *(Additivity against an edgeless graph.)*
   $\Theta(\overline K_A+R)=|A|+\Theta(R)$. Lean: `capacity_union_bot`, with the pattern bound
   `union_bot_power_le`.
4. **[proved]** *(Crown kernel.)*
   - (a) $G$ has a crown iff some nonempty independent set $J$ has $|N(J)|\le|J|$.
   - (b) Repeated crown removal ends at a crown-free induced subgraph $H$, possibly empty, with
     $\Theta(G)=r+\Theta(H)$ and $r=\alpha(G)-\alpha(H)$.
   - (c) If $H\neq\emptyset$ then $\alpha(H)<\tau(H)\le\tau(G)$, so $|V(H)|\le2\tau(G)-1$.
   - (d) $H$ and $r$ are computable from $G$ by finite search.
5. **[proved]** *(Fixed-parameter computability.)* Fix $t$. $\Theta$ is computable, uniformly
   on the class $\{G:\tau(G)\le t\}$, iff $\Theta(H)$ is a computable real for each of the
   finitely many crown-free graphs $H$ with $\tau(H)\le t$. All such graphs have at most $2t-1$
   vertices.
   - For $t\le3$ the crown-free graphs are $K_3$, $K_4$ and eight 5-vertex graphs with
     $\alpha=2$. Of these, only $C_5$ has $\Theta<\overline\chi$. This recovers Claim 3 of
     the 2026-12-05 file.
   - In general, $\Theta(G)=\alpha(G)$ unless the crown-free core is one of the graphs with
     $\Theta<\overline\chi$.
6. **[numerical]** *(The $\tau\le4$ frontier.)* There are 328 crown-free 7-vertex graphs with
   $\tau=4$ and 31 crown-free 6-vertex graphs.
   - All 6-vertex graphs are settled exactly (2026-12-05, Claim 4).
   - The 2026-12-06 census settles all 7-vertex graphs except eight, to SDP tolerance $10^{-6}$.
     Seven of those eight have $\tau=4$: $C_7$, `Fh_gg`, `FhEK_`, `FlO[O`, `FlgGg`, `FhcYG` and
     `FhUk_`. All seven are crown-free.
   - So, modulo the numerical census, $\Theta$ on $\{\tau\le4\}$ is computable iff these seven
     specific reals are computable. Every $G$ with $\tau(G)\le4$ satisfies
     $\Theta(G)\in\{\alpha(G)\}\cup\{r+\Theta(H_i)\}$ for these seven $H_i$, together with the
     settled algebraic cases such as $r+\sqrt5$.
7. **[proved]** *(Consistency check with recent literature.)* A pendant vertex $v$ with
   neighbour $u$ is the crown $(\{v\},\{u\})$, so $\Theta(G)=1+\Theta(G-u-v)$.
   - For the tadpole graphs $T(k,\ell)$ of Lavi–Sason this gives
     $\Theta(T(k,\ell))=\ell/2+\Theta(C_k)$ for $\ell$ even, and $\lfloor k/2\rfloor+\lceil\ell/2\rceil$
     for $\ell$ odd.
   - For odd $k$ and odd $\ell$: $T(k,\ell)\to T(k,1)\to P_{k-1}$, giving
     $(\ell-1)/2+1+(k-1)/2$.
   - This matches their exact values.

## Details

### Claims 1–3 (Lean: `lean/InfoTheory/PaperProofs/ShannonCapacityCrownReduction.lean`)

**Two cohomomorphisms.**

- **Inclusion** $\iota:\overline K_C+R\to G$. Two vertices of $C$ are non-adjacent since $C$ is
  independent. A vertex $c\in C$ and a vertex $x\in R$ are non-adjacent since $N(C)\subseteq H$.
  Pairs inside $R$ keep their adjacency. So $\iota$ is an induced embedding, hence a
  cohomomorphism.
- **Retraction** $g:G\to\overline K_C+R$. It sends $c\in C$ to $c$, $h\in H$ to $m(h)$, and
  $x\in R$ to $x$. Take distinct non-adjacent $v,w$. Their images are distinct and
  non-adjacent:
  - $g(v)=g(w)$ would need $v=m(w)$ (impossible, since $w\sim m(w)$) or $m(v)=m(w)$ with
    $v\ne w$ (impossible, since $m$ is injective).
  - Distinct images are never adjacent unless both lie in $R$, where adjacency is that of $G$.

Cohomomorphisms map independent sets of $G^{\boxtimes k}$ injectively onto independent sets
(`capacity_mono_nonadj`). So the two graphs have the same $\alpha$ at every power, and the same
value under every monotone spectral point.

**Additivity.** Write $c=|C|$ and $U=\overline K_C+R$.

- *Lower bound.* Shannon's tag-and-payload construction gives
  $c+\Theta(R)\le\Theta(U)$ (`union_capacity_ge_indep_add`, copied from the antiflag support
  files).
- *Upper bound* (`union_bot_power_le`). Take an independent set $A$ of $U^{\boxtimes k}$.
  Group its words by their **pattern** $\kappa\in(C\sqcup\{\ast\})^k$, which records the
  $C$-letter in each coordinate and marks the $R$-coordinates with $\ast$.
  - Two words with the same pattern agree outside the $\ast$-coordinates.
  - So their $R$-parts are distinct and non-adjacent in $R^{\boxtimes j}$, where $j$ is the
    number of $\ast$ coordinates.
  - Each group therefore has at most $\alpha(R^{\boxtimes j})\le\Theta(R)^j$ words.
  - Summing over patterns gives
    $|A|\le\sum_j\binom kjc^{k-j}\Theta(R)^j=(c+\Theta(R))^k$.

The same grouping, with $\alpha(R^{\boxtimes j})$ in place of $\Theta(R)^j$, together with the
converse construction, gives the exact power formula in Claim 2.

For Claim 2's spectral statement: every $\phi\in\Delta$ is cohomomorphism-monotone and
additive, with $\phi(\overline K_c)=c$.

### Claim 4

**(a) A crown exists iff some independent set has a small neighbourhood.**

- If a crown $(C,H)$ exists, then $J=C$ has $|N(J)|\le|H|\le|C|$.
- Conversely, among nonempty independent $J$ with surplus $s(J)=|N(J)|-|J|\le0$, pick one of
  minimum surplus, and among those a minimal one. Suppose Hall fails from $N(J)$ into $J$:
  some $Z\subseteq N(J)$ has $|N(Z)\cap J|<|Z|$. Put $J'=J\setminus N(Z)$.
  - If $J'=\emptyset$, then $|N(Z)\cap J|=|J|\ge|N(J)|\ge|Z|$, a contradiction.
  - Otherwise $N(J')\subseteq N(J)\setminus Z$, so $s(J')<s(J)$, also a contradiction.
- So Hall holds, and $(J,N(J))$ is a crown.

**(b) Each crown removal is exact.** By Claim 1, $\Theta$ drops by exactly $|C|$. So does
$\alpha$, by Claim 2 with $k=1$. Termination is clear.

**(c) The core is small.** If $H\ne\emptyset$ is crown-free, take a maximum independent set
$J$. Then $|V(H)|-\alpha(H)\ge|N(J)|>|J|=\alpha(H)$, so $\alpha(H)<\tau(H)$ and
$|V(H)|=\alpha(H)+\tau(H)\le2\tau(H)-1$. Also $\tau(H)\le\tau(G)$, since $H$ is an induced
subgraph.

**(d) Finite search.** A polynomial-time version is available through the
Nemhauser–Trotter LP or the matching-based crown algorithms, but it is not needed here.

**Remark.** The 2026-12-05 argument is the one-step version: a maximum-deficiency set
$X\subseteq S$ gives the crown $(I\setminus N_I(X),\,S\setminus X)$.

### Claim 5

**The algorithm.** Hard-code the finitely many crown-free cores together with programs
computing their capacities. Given $G$, reduce it by Claim 4, look up its core, and add $r$.

**The converse.** Each core $H$ is itself in the class.

**Small $t$.** Here $\tau\le3$ forces cores on at most 5 vertices with $\alpha<\tau$. The
script's count gives exactly $K_3$, $K_4$ and eight 5-vertex graphs with $\alpha=2$. ($K_1$ and
$K_2$ contain crowns.)
- A 5-vertex graph with $\alpha=2$ has a triangle-free complement.
- That complement is either bipartite, so $\Theta=\alpha=\overline\chi=2$, or it is $C_5$.
- So the cores contribute only integers and $\sqrt5$.

### Claim 6 (code: `code/crown_kernel_census.py`, log `code/crown_kernel_census.log`)

The script enumerates the networkx atlas, which has 1252 nonempty graphs on at most 7
vertices. It uses exact independent-set enumeration only, with no SDP.

- For every graph it runs repeated crown removal: find a minimum-surplus independent set, then
  build a Hall matching with Hopcroft–Karp.
- It asserts Hall succeeds and checks Claim 4(b,c): $r+\alpha(H)=\alpha(G)$,
  $\alpha(H)<|V(H)|-\alpha(H)$ and $|V(H)|\le2\tau-1$. There were 0 violations.
- It reports the eight undetermined census graphs. All eight are crown-free.
- It counts crown-free graphs with $\tau\le4$ by $(n,\tau)$:
  `{(3,2):1,(4,3):1,(5,3):8,(5,4):1,(6,4):31,(7,4):328}`.

**What it does not establish.** That the other 321 crown-free 7-vertex cores have the values
stated by the 2026-12-06 census. That relies on SDP agreement $\alpha$ (or
$\sqrt{\alpha_2}$) $=\vartheta$ to $10^{-6}$, not on exact certificates.

## Verification

- **Lean.** `lake build InfoTheory.PaperProofs.ShannonCapacityCrownReduction` passes.
  `lake env leanchecker InfoTheory.PaperProofs.ShannonCapacityCrownReduction` exits 0.
  - No `sorry` and no `native_decide`.
  - A `run_cmd` guard checks the seven main declarations against the standard axioms
    `propext`, `Classical.choice` and `Quot.sound`.
  - The module imports only `InfoTheory.Known.ZeroError` and `Mathlib...SimpleGraph.Maps`.
  - It includes copies of seven elementary lemmas from
    `PaperProofs/ShannonUnionProductAntiflagSupport/{Capacity,UnionSingleton}.lean`, credited in
    the module docstring, so that it does not depend on the unbuilt antiflag chain.
- **Python.** The census script above was run on 2026-12-08 with Python 3.14 and networkx 3.x.
- **Scope of the Lean proof.** Lean proves Claims 1 and 3 and the cohomomorphic equivalence in
  Claim 2. The exact power formula, Claims 4–5 and the tadpole check are proved on paper only.
- No independent reviewer yet.

## Dead ends

- **Using kernels for uniform computability.** The kernel bound $2\tau-1$ grows with $\tau$.
  Crown-free graphs are as hard as all graphs, because $\Theta(G\vee K_n)=\Theta(G)$ and
  $G\vee K_n$ is crown-free once $n\ge|V(G)|$. So crown reduction cannot by itself settle the
  frozen uniform `Statement`. It only localizes the difficulty to finitely many cores per value
  of $\tau$.
- **Settling the seven open $\tau=4$ cores.** A crown in any of them would have reduced it to a
  settled graph on at most 6 vertices. The script shows none has a crown.
- **Generalizing crowns to twin blow-ups or "perfect crowns".** One could replace the
  independent set $C$ by a set inducing a perfect graph, with a dominating retraction of $H$
  into it. This still gives cohomomorphic equivalence with $R+G[C]$, and $\Theta$ is additive
  there because every spectral point equals $\alpha$ on perfect graphs [sketch]. But I found no
  family where this goes beyond iterated ordinary crowns plus join/union rules, so I did not
  pursue it.
- **Classes of false twins.** Here $G=B[\overline K_w]$ is a blow-up. Its capacity $\Theta$
  is the weighted capacity $\Theta_{\log w}(B)$, which is not additive in $w$. No analogous
  exact rule is available.

## Novelty check

- **Prior attempts.** I read all six earlier attempts in this folder, plus
  `../avc-deterministic-maximal-error/2026-12-08-claude-opus-5-5-shannon-capacity-equivalence.md`
  and `PaperProofs/ShannonCapacityC7ThetaExact.lean`. None states the crown lemma. The 2026-12-05
  file has the $\tau\le3$ special case, proved by case analysis.
- **Web searches (2026-12-08).** I searched "Shannon capacity graph crown decomposition vertex
  cover kernel Lovász theta" and "Shannon capacity computability graphs 2026 arXiv asymptotic
  spectrum". Neither found any combination of crown or kernelization ideas with $\Theta$.
- **Lavi–Sason.** I read Section 4 of N. Lavi and I. Sason, "Advances in the Shannon capacity
  of graphs", arXiv:2509.24600v3 (Jan. 2026), on tadpole graphs. They handle pendant paths by
  sandwich arguments with $\vartheta$ and induced subgraphs. They state no general
  pendant-vertex or crown reduction.
- **Assessment.** The pendant special case $\Theta(G)=1+\Theta(G-u-v)$ is folklore-level and may
  appear elsewhere. I believe the general crown statement, its all-spectral-points form, and
  the $2\tau-1$ kernel for $\Theta$ are not in the literature I checked. Treat this as
  "probably new but elementary".
- **Recent literature.** I found nothing newer than the problem file's entries that bears on
  uniform computability. Lavi–Sason v3 concerns exact values for specific families.

## What remains open

- The frozen `Statement`, i.e. uniform computability of $\Theta$.
- Computability of the seven specific reals $\Theta(H)$, $H\in\{C_7,$ `Fh_gg`, `FhEK_`, `FlO[O`,
  `FlgGg`, `FhcYG`, `FhUk_`$\}$. Each is only lower-semicomputable as far as is known.
- An exact (non-SDP-tolerance) certification of the remaining 321 crown-free 7-vertex cores.

## References

- Prior attempts in this folder:
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-attack-shannon-computability.md`
  - `2026-12-03-codex-next-shannon.md`
  - `2026-12-03-codex-wave-spectrum.md`
  - `2026-12-05-gemini-4-neon-compound-distance-and-tau3.md`
  - `2026-12-06-claude-opus-5-5-small-graph-census.md`
- C. E. Shannon, "The zero error capacity of a noisy channel," *IRE Trans. Inf. Theory*, 1956.
- J. Chen, I. A. Kanj, W. Jia, "Vertex cover: further observations and further improvements,"
  *J. Algorithms* 41 (2001).
- B. Chor, M. Fellows, D. Juedes, "Linear kernels in linear time, or how to kill two birds with
  one stone," WG 2004.
- F. N. Abu-Khzam, M. R. Fellows, M. A. Langston, W. H. Suters, "Crown structures for vertex
  cover kernelization," *Theory Comput. Syst.* 41 (2007).
- G. L. Nemhauser, L. E. Trotter, "Vertex packings: structural properties and algorithms,"
  *Math. Program.* 8 (1975).
- J. Zuiddam, "The asymptotic spectrum of graphs and the Shannon capacity," *Combinatorica* 39
  (2019).
- N. Lavi, I. Sason, "Advances in the Shannon capacity of graphs," arXiv:2509.24600v3, 2026.
