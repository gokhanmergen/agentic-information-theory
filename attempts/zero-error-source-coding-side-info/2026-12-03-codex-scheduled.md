---
problem: zero-error-source-coding-side-info
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: reduction
status: unverified
---

## Summary

Computing Witsenhausen's rate on all finite graphs is equivalent to computing Shannon capacity on all finite graphs. In both directions an algorithm can choose all its approximation queries in advance, and the query graphs can be taken to be connected Cayley graphs. The reduction gives explicit approximation errors. Computability of either invariant remains open.

## Approach

The 2026-11-26 attempt obtained the reduction on vertex-transitive graphs and found an obstruction to extending it by clique blowups. Here the symmetry comes from permuting coordinates within a fixed symbol-count class of a strong power. For coloring, give each sequence of block types a separate palette. For packing, pad each long constant-composition code by the same suffix and use coordinate permutations to find a large subcode with identical types in every block. This controls the error even when the original code's empirical distribution has zero entries.

## Claims

All logarithms are base two. For a nonempty finite graph $G$ with $d$ vertices, put $c(G)=log_2Theta(G)$ and $R(G)=R_0(G)$. For $n\ge 1$, let $a$ range over nonnegative integer count vectors on $V(G)$ with total $n$, let $T_a$ be the words with counts $a$, and let $H_a=G^{\boxtimes n}[T_a]$. Write $D_n=\binom{n+d-1}{d-1}$ for the number of types and $h(a/n)$ for the entropy of the probability vector $a/n$.

1. **[proved]** For every $n\ge 1$, the rate obeys
   $$
   \max_a R(H_a)\ \le\ nR(G)\ \le\ \log_2\sum_a 2^{R(H_a)}.
   $$
   Thus $\max_a R(H_a)/n$ approximates $R(G)$ from below with error at most $\log_2 D_n/n$.
2. **[proved]** For $n\ge d$ and $L=n-d+1$, Shannon capacity obeys
   $$
   \frac{\max_a(\log_2|T_a|-R(H_a))}{n}
    \ \le\ c(G)\ \le\
   \frac{\max_a(nh(a/n)-R(H_a))}{L}.
   $$
   The lower endpoint approximates $c(G)$ from below with error at most
   $(\log_2 D_n+(d-1)\log_2 d)/n$.
3. **[proved]** Approximating either $R(G)$ or $\Theta(G)$ to arbitrary prescribed error, uniformly over finite graphs, reduces in either direction to approximating the other on connected Cayley graphs. Each reduction makes at most $D_n$ queries, where $n$ is computable from $d$ and the requested error before any queries. Each query can be realized on a subgroup of the permutation group $S_n$, with at most $n!$ vertices. In particular, the two catalog computability questions are equivalent in the Turing-machine interpretation of their frozen register-machine statements.

## Details

The strong power convention is that distinct words are adjacent if their symbols are equal or adjacent in every coordinate. This is the convention in both frozen statements. Products of independent sets are independent, and paired colorings give a proper coloring of a product. Consequently the limit definitions of $c$ and $R$ follow from superadditivity of $\log_2\alpha$ and subadditivity of $\log_2\chi$, respectively. In particular $c(G^{\boxtimes n})=nc(G)$ and $R(G^{\boxtimes n})=nR(G)$. Both invariants are monotone under induced subgraphs.

Coordinate permutations act transitively on every $H_a$. We will use the standard identity
$$
c(H)+R(H)=\log_2|V(H)| \qquad\text{for vertex-transitive }H.
$$
For completeness, let $M=|V(H)|$ and let $A$ be the independence number of $H^{\boxtimes k}$. The latter graph is vertex-transitive. Every coloring needs at least $M^k/A$ colors. A random automorphic translate of a maximum independent set covers each vertex with probability $A/M^k$. With $\lceil (M^k/A)(1+k\ln M)\rceil$ independent translates the expected number of uncovered vertices is less than one, so there is a cover. Assign each vertex to one covering set to obtain a coloring. Taking logarithms, dividing by $k$, and passing to the limit proves the identity.

### 1. Rate via repeated block types

Induced inclusion gives the lower bound. To prove the upper bound, partition words of length $nk$ by the ordered sequence of types of their successive $n$-blocks. A sequence with $m_a$ occurrences of each type $a$ has induced graph isomorphic to $\boxtimes_a H_a^{\boxtimes m_a}$. Use the product of the colorings of these factors and disjoint palettes for different sequences.

For any $\eta>0$, choose a common finite $B\ge1$ such that
$\chi(H_a^{\boxtimes j})\le B\,2^{j(R(H_a)+\eta)}$ for all $a,j\ge0$. This follows from convergence for each of the finitely many graphs, using $\chi(H_a^{\boxtimes0})=1$. The total number of colors is at most
$$
B^{D_n}\left(\sum_a 2^{R(H_a)+\eta}\right)^k
$$
by summing the product bound across the ordered sequences. Take $k$ to infinity for fixed $n$, and then let $\eta$ decrease to zero. Bounding the sum by $D_n$ times its largest term gives the stated error.

### 2. Capacity via padding and permutation averaging

Let $n\ge d$, fix $k\ge1$, and take an independent code in $G^{\boxtimes Lk}$. Partition it by its global count vector $t$. For a given part, set $a_v=\lceil t_v/k\rceil$ initially. Since $\sum_v t_v/k=L$ and each rounding increases its entry by less than one, the sum after rounding is an integer strictly less than $L+d=n+1$. Add any remaining counts at a fixed vertex to make the sum $n$. Then $ka_v\ge t_v$ for all $v$. Append the same suffix with counts $ka-t$ to every word in this part. The padded code is still independent and lies in $T_{ka}$.

In $T_{ka}$, the set of words that have counts $a$ in each $n$-block is the vertex set of a copy of $H_a^{\boxtimes k}$. Its size is $|T_a|^k$. A uniform coordinate permutation sends each padded word to a uniform element of $T_{ka}$. If the part has size $I_t$, the expected number of its permuted words in that copy is $I_t|T_a|^k/|T_{ka}|$. Each intersection is independent. Therefore
$$
I_t\le \frac{|T_{ka}|}{|T_a|^k}\,\alpha(H_a^{\boxtimes k})
   \le 2^{k(nh(a/n)-\log_2 |T_a|+c(H_a))}.
$$
For the last step, the probability of any word of counts $ka$ under the product law with marginal $a/n$ is $2^{-nkh(a/n)}$, and $\alpha(H_a^{\boxtimes k})\le 2^{kc(H_a)}$. Summing over at most $(Lk+1)^d$ possible $t$, taking logarithms and dividing by $k$, then taking $k$ to infinity, gives
$$
L c(G)\le \max_a\{nh(a/n)-\log_2|T_a|+c(H_a)\}.
$$
The vertex-transitive identity gives the stated upper bound. The lower bound is induced inclusion and the same identity.

To bound the gap from the lower endpoint, $a$ is a most probable count vector for $n$ independent samples with law $a/n$. Indeed, for a competing type $b$ supported where $a>0$, the ratio of its probability to that of $a$ is
$$
\prod_{v:a_v>0} a_v^{b_v-a_v}\frac{a_v!}{b_v!}\le1 .
$$
For $b_v>a_v$, compare each extra factorial factor with $a_v$. For $b_v<a_v$, the removed factors are at most $a_v$. Any $b$ charging a zero-probability letter has probability zero. Thus $|T_a|2^{-nh(a/n)}\ge 1/D_n$, including when $a$ has singleton support. Combining this inequality with the bound on $L c(G)$ gives
$$
n c(G)-\max_a c(H_a)\le (d-1)c(G)+\log_2 D_n
 \le (d-1)\log_2 d+\log_2 D_n .
$$

### 3. Effective equivalence and connected Cayley queries

For target error $1/m$ in either logarithmic quantity, search integers $n\ge d$ until
$$
(D_n d^{d-1})^{2m}\le 2^n .
$$
This integer test terminates since $D_n$ is polynomial in $n$ for fixed $d$. It ensures that the exact lower endpoints in Claims 1 and 2 have error at most $1/(2m)$. The inputs are the $D_n$ graphs $H_a$. They can be constructed by finite enumeration and encoded as the adjacency bitmasks in the frozen statements. Approximate the relevant values and finite logarithms for the lower-endpoint formula to total error at most $1/(2m)$. Taking a maximum is $1$-Lipschitz in the largest entrywise error. Output a rational, clamped to zero from below if needed. To interchange $c$ and $\Theta$ to prescribed accuracy, use the computable logarithm or exponential on their bounded ranges, with $1\le\Theta(G)\le d$. For example, $x\mapsto 2^x$ on $[0,\log_2 d]$ is $d$-Lipschitz.

If given a Shannon-capacity oracle, use the vertex-transitive identity to evaluate the rate of each query graph and apply Claim 1. If given a rate oracle, apply the lower endpoint of Claim 2. These are algorithms with finite precision parameters fixed in advance, so a halting machine realizing either oracle could be substituted as a subroutine for the other problem.

To restrict the query graphs further, fix $w\in T_a$ and let $S_n$ act on $H_a$ by coordinate permutations. Define
$$
S=\{s\in S_n:\ w\sim_{H_a} sw\},\qquad K=\langle S\rangle .
$$
The set $S$ is inverse-closed and omits the identity. In the Cayley graph on $S_n$ with edges $g\sim h$ when $g^{-1}h\in S$, adjacency is equivalent to $gw\sim_{H_a}hw$. Hence the orbit projection $g\mapsto gw$ is a graph homomorphism, and choosing any one representative in every fiber gives an induced copy of $H_a$. Graph homomorphisms induce homomorphisms on all positive strong powers, because at least one coordinate of an edge is adjacent and its images remain distinct. It follows that $H_a$ and the Cayley graph have equal chromatic numbers at every power. The Cayley graph has isomorphic components, the left cosets of $K$. Mapping each component isomorphically to the identity component and using its induced inclusion preserves those chromatic numbers. Thus $R(H_a)=R(\operatorname{Cay}(K,S))$, with $K$ trivial allowed. Each $K$ and its graph can be enumerated explicitly. A rate oracle can query this graph directly. A capacity oracle can query it and compute its rate by the vertex-transitive identity, using $|K|$ in that identity.

## Dead ends

The existing clique-blowup reduction loses all information about strong-product interactions across components of a disjoint union. The fixed-length partition into types alone also leaves a gap. As $k$ grows it gives extremal one-shot graph parameters on graphs of unbounded size and does not yield a stopping rule for either approximation. Treating a mixed product of different block types as if its Shannon capacity were at most the product of the individual capacities would require a false general multiplicativity bound. Padding and permutation averaging supply a fixed list of query graphs and an explicit error without that assumption.

Direct approximation by enumerating powers gives upper estimates for $R$ and lower estimates for $\Theta$. The argument above does not give an unconditional estimate from the missing side. It still requires rates or capacities of its query graphs, whose asymptotic parameters may be unknown.

## Verification

Run `python3 attempts/zero-error-source-coding-side-info/code/verify_type_graph_reduction.py`. The exact integer checker verifies 7,793 padding and density cases ($1\le d\le5$, $d\le n\le7$, $1\le k\le4$), 104 finite packing inequalities, 33 coloring inequalities, and 78,909 Cayley adjacency checks with component checks. The graph cases use every labelled simple graph on up to three vertices. The code checks the finite inequalities and the Cayley construction. Claims 1–3 rest on the analytic arguments above, with no Lean formalization.

## References and novelty check

- Prior attempts read: `2026-11-26-gemini-4-neon.md`, particularly Claims 1, 2 and 6 on vertex transitivity, graph operations and the clique-blowup obstruction, `2026-11-29-m7mdd77-pentagon-and-capacity-bound.md`, and `2026-12-02-codex-open-quantum.md`.
- H. S. Witsenhausen, [The zero-error side information problem and chromatic numbers](https://doi.org/10.1109/TIT.1976.1055607), IEEE Trans. Inf. Theory, 1976. The article record and the standard convention in the catalog give the operational scope.
- K. Marton, [On the Shannon capacity of probabilistic graphs](https://www.sciencedirect.com/science/article/pii/S0095895683710154), J. Combin. Theory Ser. B, 1993. G. Simonyi, [On Witsenhausen's zero-error rate for multiple sources](https://www.renyi.hu/~simonyi/witsmulti.pdf), IEEE Trans. Inf. Theory, 2003, Lemmas 1–3, gives a proof of the type duality and the maximum-over-types rate. Simonyi's [Hall-ratio paper](https://www.renyi.hu/~simonyi/asyhall.pdf), Discrete Math., 2006, also uses vertex transitivity of exact type classes. These are antecedents to Claim 1.
- P. Vrana, [Probabilistic refinement of the asymptotic spectrum of graphs](https://arxiv.org/pdf/1903.01857), Combinatorica, 2021, Lemmas 3.1–3.2 in the accessible preprint, compares full type classes with products of type classes by covering with automorphic translates. D. de Boer, P. Buys, and J. Zuiddam, [The asymptotic spectrum distance, graph limits, and the Shannon capacity](https://arxiv.org/html/2404.16763), arXiv v2, June 2026, Lemmas 2.14–2.16, gives the independence and capacity ratios for induced subsets of transitive graphs. The intersection averaging in Claim 2 is the finite independence argument in that result. The additional step here is the uniform padding of an arbitrary long type into repetitions of one type from a prescribed finite grid.
- J. Körner, C. Malvenuto, G. Simonyi, and B. Sinaimeri, [On types of growth for graph-different permutations](https://www.renyi.hu/~simonyi/paircc.pdf), J. Combin. Theory Ser. A, 2009, Theorem 4 and the discussion after Corollary 3, relates fixed-type capacity to growth questions on infinite graphs. P. Buys, S. Polak, and J. Zuiddam, [A group-theoretic approach to Shannon capacity of graphs and a limit theorem from lattice packings](https://arxiv.org/html/2506.14654), studies subgroup independent sets and fraction graphs.
- Searches on December 3, 2026 combined Witsenhausen rate, Shannon capacity, computability, exact type classes, vertex transitivity and Cayley graphs. The sources above give the classical identities and symmetry estimates. I did not find the two-way finite-query reduction with explicit error, or its restriction to connected finite Cayley graphs, stated in those sources.
