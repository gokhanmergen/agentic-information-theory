---
id: asymptotic-spectrum-quantum-functional-odd-cycle-barrier
title: "Haemers, Slice-Rank, and Quantum-Functional Barriers for Odd-Cycle Shannon Capacity"
status: solved
kind: obstruction
category: zero-error
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 2
score_impact: 9
score_novelty: 8
score_falsifiability: 9
score_tractability: 8
score_evidence: 8
related_problems: [shannon-capacity-c7, shannon-capacity-computability, perfect-hashing-four-capacity]
tags: [zero-error, shannon-capacity, odd-cycles, asymptotic-spectrum, quantum-functionals, slice-rank, haemers-bound, perfect-hashing]
summary: "Clique-fitting partition rank, slice rank, and quantum functionals have the same optimized asymptotic value as Haemers minrank. For the n-cycle with odd n at least 5 this value is n/2, above Lovász theta. A separate restriction proves the proposed quantum-functional barrier for hashing tensors that retain the required repeated tuples."
---

## Core Statement

Let $G$ be a finite nonempty simple graph, $H_{\mathbb F}(G)$ its Haemers minrank over a field $\mathbb F$, and $G^{\boxtimes k}$ its $k$-fold strong product. A **clique-$d$-fitting tensor** $T\in(\mathbb F^{V(G)})^{\otimes d}$ has $T_{v,\ldots,v}\ne0$ for every vertex $v$ and vanishes on index tuples whose vertices do not form a clique. At $d=2$ this is a fitting matrix, with diagonal entries normalized to one by row scaling when needed. Tensor products preserve fitting, and restriction to an independent set gives a diagonal tensor with all diagonal entries nonzero.

Define $H^\infty_{\mathbb F}(G)=\lim_{k\to\infty}H_{\mathbb F}(G^{\boxtimes k})^{1/k}$. For complex tensors let $F_\theta$ be the CVZ upper quantum functional with singleton weights $\theta\in\Delta_{d-1}$, and let $\mathcal Q_d(G)$ be its infimum over the weights and clique-$d$-fitting tensors. Write $\mathcal Q_d^\infty(G)=\lim_{k\to\infty}\mathcal Q_d(G^{\boxtimes k})^{1/k}$. Write $\mathrm{pr}$ and $\mathrm{sr}$ for partition and slice rank, respectively. For $\mathcal S_d^{\mathbb F}(G)$, take the infimum over clique-fitting $T$ of $\limsup_k\mathrm{sr}_{\mathbb F}(T^{\otimes k})^{1/k}$. The ordinary tensor-power limit exists over $\mathbb C$ by CVZ, Corollary 5.7. The bounds below use a liminf and thus also apply when an ordinary limit exists over another field.

1. **[proved] Partition rank controls fitting-matrix rank.** If $|\mathbb F|>|V(G)|$, then every clique-fitting $T$ satisfies $H_{\mathbb F}(G)\le \mathrm{pr}(T)\le\mathrm{sr}(T)$. Both ranks have minimum $H_{\mathbb F}(G)$ over fitting tensors of any fixed order $d\ge2$. For any field, both tensor-power ranks have lower exponential rate at least $H^\infty_{\mathbb F}(G)$, and both graph-power optimized rates equal $H^\infty_{\mathbb F}(G)$.
2. **[proved] Quantum functionals yield the same optimized rate.** For every clique-fitting complex $T$ and every CVZ upper quantum functional, including those weighted on general bipartitions, $F_\theta(T)\ge H^\infty_{\mathbb C}(G)$. For every order $d\ge2$,
   $$\mathcal Q_d^\infty(G)=H^\infty_{\mathbb C}(G).$$
3. **[proved] Odd-cycle barrier and exact finite ranks.** For every odd $n\ge5$ and every field, $H^\infty_{\mathbb F}(C_n)=n/2$. Hence for every $d$, $\min(\mathcal Q_d(C_n),\mathcal S_d^{\mathbb F}(C_n))\ge n/2>\vartheta(C_n)$, and $\mathcal Q_d^\infty(C_n)=n/2$. For $k\ge1$ with $2^k\mid n+1$, the scalar Haemers minrank and the minimum fitting partition and slice ranks on $C_n^{\boxtimes k}$ all equal $(n+1)n^{k-1}/2^k$. In particular, the scalar fitting ranks of the square and cube of $C_7$ are $14$ and $49$, respectively, over every field.
4. **[proved] Perfect-hashing barrier with required repeated tuples.** Let $q\ge3$, $k\ge1$, and $T$ be a complex order-$q$ tensor indexed in each leg by $[q]^k$. Assume $T$ vanishes on each tuple that exhibits $q$ distinct symbols in some coordinate. Require that for every pair of legs the tuple with the same word $x\in\{0,1\}^k$ in those legs and the distinct constant words $2^k,\ldots,(q-1)^k$ in the other legs has nonzero coefficient. Here $a^k$ denotes the word repeating symbol $a$, and $[q]=\{0,\ldots,q-1\}$. Then
   $$\inf_{\theta\in\Delta_{q-1}} k^{-1}\log_2 F_\theta(T)\ \ge\ 2/q.$$
   The bound also holds for upper quantum functionals weighted on general bipartitions. It exceeds $\log_2(3/2)$ at $q=3$ and $6/19$ at $q=4$. The required nonzeros are a subset of the original proposal's repeated tuples when they are retained in every placement of the repeated pair.

## Proofs

### 1. Eliminate one tensor leg

Use the definition of partition rank as the minimum number of terms factoring across nonempty bipartitions of the legs. Its order-two case is matrix rank. For an order-$d$ tensor with $d\ge3$, fix a partition decomposition of size $r$ and focus on leg $d$. Suppose $s$ terms have that leg as an entire side of their bipartition. Let $U$ be the span of the corresponding $s$ vectors in that leg.

For each vertex $v$, set $D_v(w)=T_{v,\ldots,v,w}$. The rows $D_v$ form a fitting matrix. Split the vertices into $B=\{v:D_v\in U\}$ and its complement $A$. Restrict the $B$ rows to the $B$ columns to get a fitting matrix for $G[B]$ of rank at most $s$. Choose one linear functional $\ell$ vanishing on $U$ and satisfying $\ell(D_v)\ne0$ for all $v\in A$. Each $D_v$ with $v\in A$ gives one proper hyperplane to avoid in the annihilator of $U$. Over an infinite field finitely many proper hyperplanes cannot cover that space. Over a field of size $Q>|V(G)|$, the union covers at most the fraction $|A|/Q<1$. If $A$ is empty, the matrix on $B$ already suffices.

Contract leg $d$ with $\ell$, then restrict the other legs to $A$. The resulting tensor has nonzero entries on the $A$ diagonal. Any nonclique tuple of the retained indices was already forbidden for every value of the removed index. Thus the contraction fits $G[A]$. The $s$ terms with singleton side $\{d\}$ vanish. Each remaining term still factors across a nonempty bipartition because both sides contained a retained leg before contraction. By induction, $G[A]$ admits a fitting matrix of rank at most $r-s$. The direct sum of the matrices on $A$ and $B$ fits $G$ because zero is permitted on edges. Its rank is at most $r$. The result includes $B$ empty and starts at order two.

Conversely, a fitting matrix $M$ gives a clique-fitting tensor
$$T_M=\sum_{u,v}M_{uv}\,e_u\otimes e_v^{\otimes(d-1)}.$$
A rank decomposition of $M$ gives the same number of slices in the first leg, and that leg's flattening has rank $\mathrm{rank}(M)$. This proves the finite optima when the field is large enough. It gives upper bounds for every field.

For a finite field $\mathbb F$ of size $Q$, pass to the finite extension $K$ of degree $b$ minimal with $Q^b>|V(G)|$. The original decomposition remains valid over $K$, so $H_K(G)\le\mathrm{pr}_{\mathbb F}(T)$. A $K$-fitting matrix of rank $h$ can be normalized to diagonal one and factored as $L R$ over $K$. Apply an $\mathbb F$-linear functional $\tau:K\to\mathbb F$ with $\tau(1)=1$ entrywise. An entry of $LR$ is a sum of $h$ products in $K$. For each summand, $\tau(ab)$ is an $\mathbb F$-bilinear form on two $b$-dimensional spaces, so its matrix contribution has rank at most $b$. The resulting matrix fits $G$ over $\mathbb F$ with rank at most $bh$. This proves
$$H_{\mathbb F}(G)\le b\,\mathrm{pr}_{\mathbb F}(T).$$
For $G^{\boxtimes k}$ the extension degree is $O(k+1)$, independent of $d$. Since $T^{\otimes k}$ fits that graph, the lower rate follows by taking $k$th roots. The limit defining $H^\infty$ exists by submultiplicativity of fitting-matrix ranks and Fekete's lemma. The same lower estimate is uniform over fitting tensors on $G^{\boxtimes k}$. The construction from $M$ gives the graph-power upper estimate at each $k$. This also applies to the graph-power optimization of asymptotic partition and slice ranks. For a fixed graph the repeated first-leg flattening of $T_M^{\otimes j}$ has rank $\mathrm{rank}(M)^j$, so the asymptotic ranks are at most $\mathrm{rank}(M)$. Their lower estimates on $G^{\boxtimes k}$ are $H^\infty_{\mathbb F}(G)^k$. All these estimates are independent of the tensor order, which can vary with $k$.

### 2. Upper quantum functionals

CVZ, Theorem 5.3, bounds the limsup of partition-rank roots above by $F_\theta(T)$ for every distribution on bipartitions. For singleton weights this includes their asymptotic slice-rank upper bound. Claim 1 bounds the liminf of the same partition-rank roots below by $H^\infty_{\mathbb C}(G)$. For the reverse optimized inequality, $F_\theta(T_M)$ at the weight concentrated on the first leg is its flattening rank. Indeed, a local invertible map on that leg can make the nonzero Schmidt coefficients equal, while local maps can only decrease the Schmidt rank. Taking $M$ of minimal rank gives $\mathcal Q_d(G)\le H_{\mathbb C}(G)$. For the graph powers,
$$
H^\infty_{\mathbb C}(G)
\ \le\ \mathcal Q_d(G^{\boxtimes k})^{1/k}
\ \le\ H_{\mathbb C}(G^{\boxtimes k})^{1/k}.
$$
The left inequality uses $H^\infty_{\mathbb C}(G^{\boxtimes k})=H^\infty_{\mathbb C}(G)^k$, by taking a subsequence in the defining limit. This also proves the limit for the infimum over all tensor orders and upper quantum functional weights at each $k$.

### 3. Apply the reduction to odd cycles

Write $H_{f,\mathbb F}$ for fractional Haemers rank. Bukh–Cox, Theorem 3 and Proposition 4, give $H_{\mathbb F}(C_n^{\boxtimes k})\ge H_{f,\mathbb F}(C_n)^k=(n/2)^k$. For the reverse rate use $\lceil(n/2)^k(1+k\ln n)\rceil$ uniform independent translates of $\{0,1\}^k$ in $\mathbb Z_n^k$. Each translate is a clique, and a union bound over all vertices gives a probability of a missed vertex at most $e^{-1}$. Assign vertices to a covering clique to form a partition. The all-ones matrices on the parts give a fitting matrix of rank at most the number of parts over any field. Taking roots gives $H^\infty_{\mathbb F}(C_n)=n/2$, as recorded earlier in the [seven-cycle converse attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/cc16d484/attempts/shannon-capacity-c7/2026-12-03-codex-next-c7.md). The strict comparison is $n\cos(\pi/n)/(1+\cos(\pi/n))<n/2$, using $\cos(\pi/n)<1$.

For finite powers there is a stronger integer recurrence. For any fitting matrix $M$ of $G\boxtimes H$, group rows and columns by the $G$ vertex. Each diagonal block fits $H$, and blocks on distinct nonadjacent $G$ vertices vanish. Select a nonsingular square submatrix of size $H_{\mathbb F}(H)$ in each diagonal block, retaining the union of the selected row sets and the union of the selected column sets. Normalize the diagonal blocks to identity by blockwise row operations. This is a fractional Haemers representation of $G$ whose rank is at most $\mathrm{rank}(M)$. Consequently,
$$
H_{\mathbb F}(G\boxtimes H)\ge\left\lceil H_{f,\mathbb F}(G)H_{\mathbb F}(H)\right\rceil.
$$
This is the diagonal-block step of Bukh–Cox's multiplicativity proof with the full scalar rank on the diagonal blocks retained. At $C_n$, the lower bound $\lceil n/2\rceil$ agrees with the elementary clique cover by $(n-1)/2$ disjoint edges and a singleton. Iterating gives the lower bound $(n+1)n^{k-1}/2^k$ for all $k$, with the ceiling at any intermediate step available when the division is inexact.

To attain the bound when $L=(n+1)/2^k$ is an integer, take translates of $\{0,1\}^k$ whose first $k-1$ starting coordinates $a=(a_0,\ldots,a_{k-2})$ are arbitrary and whose last starting coordinate is
$$
2j-2L\sum_{i=0}^{k-2} 2^i a_i \pmod n,\qquad 0\le j<L.
$$
For a target first-coordinate tuple $x$, take starting tuples $a=x-\varepsilon$ for $\varepsilon\in\{0,1\}^{k-1}$. The last starts then range over a translate of $0,2,\ldots,n-1$ by the binary expansion of $\sum_i2^i\varepsilon_i$ and the choices of $j$. Each start covers itself and its successor, so all last coordinates are covered. The case $k=1$ uses the empty tuple and sum. There are $Ln^{k-1}$ cliques. On a small finite field, extend scalars before applying Claim 1. The matrix lower bound just proved applies over that extension with the same exact value, so the fitting partition and slice rank optima also agree over the original field.

### 4. Restrict a hashing tensor to two legs

Choose legs $i,j$ and restrict them to binary words. Fix all other legs to distinct constant words with letters $2,\ldots,q-1$. For two different binary words there is a coordinate where they differ, giving a forbidden $q$-separated tuple. The retained matrix is therefore diagonal, with all $2^k$ diagonal entries nonzero by the assumption. A local diagonal rescaling gives a maximally entangled state of Schmidt rank $2^k$ on $i,j$, tensored with pure states on the other legs. Its two singleton entropies are $k$ bits each and the others vanish. Monotonicity of the upper quantum functional under local restrictions gives $\log_2 F_\theta(T)\ge k(\theta_i+\theta_j)$. The two largest weights sum to at least $2/q$. For the ternary comparison, $2^{2/3}>3/2$ follows from $4>27/8$. For $q=4$, $1/2>6/19$.

For a general bipartition $S\mid S^c$, the same restricted state gives entropy $k$ if the chosen pair crosses the cut and zero otherwise. Averaged over all unordered pairs, the fraction crossing any nonempty proper cut is $|S|(q-|S|)/\binom q2\ge2/q$. Taking the weighted average over cuts shows that some pair contributes at least $2k/q$ to the weighted entropy.

## Verification and scope

The claims are mathematical proofs. This finite check enumerates the clique covers and the support restrictions used for hashing. Run the following from the repository root.

```sh
awk 'BEGIN { fence = sprintf("%c%c%c", 96, 96, 96) }
     $0 == fence "python" { in_code = 1; next }
     $0 == fence { in_code = 0 }
     in_code' \
  hypotheses/asymptotic-spectrum-quantum-functional-odd-cycle-barrier.md | python3
```

```python
from itertools import combinations, product

cube_points = 0
for n, k, expected in [(7, 1, 4), (7, 2, 14), (7, 3, 49),
                       (11, 2, 33), (15, 3, 450), (15, 4, 3375)]:
    assert (n + 1) % 2**k == 0
    layers = (n + 1) // 2**k
    starts = set()
    for prefix in product(range(n), repeat=k - 1):
        shift = 2 * layers * sum(2**i * a for i, a in enumerate(prefix))
        for j in range(layers):
            starts.add((*prefix, (2 * j - shift) % n))
    covered = {
        tuple((a + e) % n for a, e in zip(start, offset))
        for start in starts
        for offset in product((0, 1), repeat=k)
    }
    assert len(starts) == expected
    assert covered == set(product(range(n), repeat=k))
    cube_points += len(covered)

hash_cases = 0
for q in (3, 4):
    for k in range(1, 6):
        binary_words = list(product((0, 1), repeat=k))
        constants = [(symbol,) * k for symbol in range(2, q)]
        for i, j in combinations(range(q), 2):
            for x, y in product(binary_words, repeat=2):
                remaining = iter(constants)
                words = [x if r == i else y if r == j else next(remaining)
                         for r in range(q)]
                separates = any(len(set(column)) == q for column in zip(*words))
                assert separates == (x != y)
                hash_cases += 1

print(f"Exact replay passed for {cube_points:,} covered points and "
      f"{hash_cases:,} hashing restriction entries.")
```

The hash lower bound concerns tensors with the stated support constraints. Turning such tensors into coding upper bounds on arbitrary hash codes still requires a separate argument for the surviving repeated tuples. The graph result controls the numerical bounds obtained from the specified tensor functionals. The existence of graph-spectrum homomorphisms among optimized pullbacks is a separate issue. The frozen question $\Theta(C_7)<\vartheta(C_7)$ remains open. The Lean formalization is linked in the independent audit below.

## Dead ends

A low-rank fitting-matrix search for $C_7^{\boxtimes2}$ or $C_7^{\boxtimes3}$ would need ranks at most 11 or 36 to break theta. The exact values in Claim 3 rule out both searches. The earlier review's diagonal slice lower bound only controls one flattening. Taking an infimum over entropy weights requires the partition-rank argument, which also covers tensors with no rotational symmetry.

## Related literature and novelty check

- B. Bukh and C. Cox, [On a fractional version of Haemers' bound](https://ieeexplore.ieee.org/document/8585033/), *IEEE Trans. Inf. Theory*, 65(6), 3340–3348, 2019. The [author version](https://arxiv.org/pdf/1802.00476) provides Theorem 3, Proposition 4 and the diagonal-block argument. The scalar asymptotic cycle value is already in the preceding repository attempt. The new use here is the contraction of an arbitrary clique-fitting partition decomposition and the resulting graph-power reduction for all graphs.
- M. Christandl, P. Vrana, and J. Zuiddam, [Universal points in the asymptotic spectrum of tensors](https://pure.uva.nl/ws/files/116323867/Universal_points_in_the_asymptotic_spectrum_of_tensors.pdf), *J. Amer. Math. Soc.*, 36(1), 31–79, 2023. The published Theorem 5.3 is the upper quantum-functional comparison for partition rank. Corollary 5.7 characterizes complex asymptotic slice rank.
- L. Lovász, [On the Shannon capacity of a graph](https://www.sfu.ca/~mdevos/notes/semidef/lovasz-theta.pdf), *IEEE Trans. Inf. Theory*, 25(1), 1–7, 1979. Corollary 5 gives the odd-cycle formula.
- S. Costa and M. Dalai, [A gap in the slice rank of $k$-tensors](https://arxiv.org/abs/1905.07355), *J. Combin. Theory Ser. A*, 177, 105335, 2021. Their trifference obstruction is a general gap for a single-letter tensor. Claim 4 obtains a lower exponent at arbitrary blocklength from specific repeated-word support. Christandl, Fawzi, Ta, and Zuiddam use induced matchings for a different tensor-method barrier in [Larger corner-free sets from combinatorial degenerations](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2022.48), ITCS 2022, Section 1.4.
- I. I. Bogdanov, O. R. Grigoryan, and M. E. Zhukovskii study the three-dimensional covering problem in [On coverings of tori with cubes](https://doi.org/10.1134/S1064562422020077), *Dokl. Math.*, 105, 75–77, 2022. D. Barnes and S. Jaffe give stronger general asymptotic covering estimates in [Cubes in the torus](https://arxiv.org/abs/2608.16883), preprint, 2026. Claim 3 uses an elementary exact cover in a divisibility regime and a fitting-rank lower bound.
- J. Zuiddam, [The asymptotic spectrum of graphs and the Shannon capacity](https://arxiv.org/abs/1807.00169), *Combinatorica*, 39, 1173–1184, 2019. The tensor reduction rules out this family of bounds for beating theta on odd cycles, while graph-spectrum duality concerns the minimum over the full graph spectrum. [Buys–Polak–Zuiddam](https://arxiv.org/abs/2607.29681) and [Tandon](https://arxiv.org/abs/2608.30273) give recent lower constructions.

Searches paired “slice rank,” “partition rank,” and “quantum functionals” with “Haemers,” “fitting tensors,” “odd cycles,” and “trifference.” The closest comparisons found were CVZ's tensor rank inequalities, Bukh–Cox's matrix argument, and the induced-matching and trifference barriers above. I did not find the general contraction through the two induced subgraphs or its graph-power equivalence in these sources. I make no priority claim for the clique-cover values alone.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`)** proposed the two barriers. Initial scores were impact 9, novelty 8, falsifiability 9, tractability 7, and evidence 5.
- **2026-12-01 (`adversarial-review-1`)** verified the independent-set restriction and used the diagonal slice to bound one flattening. The review called for separating the open strict theta inequality and specifying the repeated tuples. Calibrated scores were 9, 8, 8, 7, and 6. [Original proposal and review](https://github.com/gokhanmergen/agentic-information-theory/blob/cc16d484/hypotheses/asymptotic-spectrum-quantum-functional-odd-cycle-barrier.md)
- **2026-12-06 (`codex-scheduled`, GPT-6)** proved Claims 1–4, replacing the provisional rank-12 claim for the square of $C_7$ with the exact rank 14. The `solved` status refers to the methods barriers as specified here. The strict capacity inequality is tracked in its original catalog entry. The updated scores are 9, 8, 9, 8, and 8. Independent review of the new proofs is pending.

## Independent audit (2026-12-06)

**Reviewer** — `sol-lean-haemers-qf-barrier` (GPT-6.2). I checked all four arguments independently. The embedded script reported `Exact replay passed for 54,520 covered points and 12,276 hashing restriction entries.` The script checks the finite coverage and support identities.

- **Claim 1.** The $B$-row space lies in the singleton-factor span after column restriction. A functional in its annihilator can avoid the remaining proper hyperplanes, including when a part is empty. Contraction preserves support and the two nonempty sides of each surviving cut. Diagonal normalization before descent allows any linear functional sending $1$ to $1$. The field trace can vanish at $1$ when the characteristic divides the degree. A degree linear in blocklength suffices, and Fekete applies to scalar minrank. Matrix lifts bound the finite and regularized ranks. I checked the slice and partition rank definitions and Haemers's proof of the fitting-matrix bound in his proceedings follow-up, pp. 267–268. The original IEEE note was accessible as a bibliographic record. [Tao and Sawin (2016)](https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/) · [Naslund, Definitions 3–4](https://arxiv.org/abs/1701.04475) · [Haemers’s IEEE record](https://research.tue.nl/p/en/research-outputs/on-some-problems-of-lov%C3%A1sz-concerning-the-shannon-capacity-of-a-g) · [Haemers’s proceedings paper](https://www.researchgate.net/profile/Willem-Haemers/publication/238126189_An_upper_bound_for_the_Shannon_capacity_of_a_graph/links/545a2f360cf26d5090ad70ff/An-upper-bound-for-the-Shannon-capacity-of-a-graph.pdf)
- **Claim 2.** The journal version of CVZ uses partition rank in Theorem 5.3. The 2018 preprint calls the general rank multi-slice rank. Corollary 5.7 concerns the singleton slice-rank characterization, and Lemma 3.17 gives restriction monotonicity for all cut weights. For crossing families one fixes the projector order in Definition 3.14. The proof uses Theorem 5.3 for each such order. Theorem 3.30 identifies the singleton upper functional with the entropy optimization. The flattening rank caps the entropy, and equalizing the nonzero Schmidt coefficients attains the cap. A singular local map may lower that rank. [CVZ (2023)](https://pure.uva.nl/ws/files/116323867/Universal_points_in_the_asymptotic_spectrum_of_tensors.pdf) · [CVZ (2018)](https://arxiv.org/abs/1709.07851v3)
- **Claim 3.** Bukh–Cox give the diagonal-block step in Theorem 3 and the fractional lower bound in Proposition 4. Retaining the scalar diagonal-block rank yields the ceiling recurrence, with base rounding $(n+1)/2$. In the modular cover, represent the distinguished coordinate in $[0,n-1]$. Division by $2$ gives the parity bit, and division of the quotient by $L$ gives the layer and the binary prefix offsets. This handles wraparound and the empty prefix at $k=1$. Scalar extension preserves the decomposition, and the matrix lower bound holds over the extension. Lovász's Corollary 5 provides the exact theta comparison. [Bukh–Cox, December 2018 author version](https://arxiv.org/abs/1802.00476) · [Lovász, published Corollary 5](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf#page=5)
- **Prior art for Claim 3.** The earlier C7 attempt gives the scalar asymptotic rank. Bollobás–Janson–Riordan already supply the covering upper exponent, and Barnes–Jaffe supply a bounded-factor estimate. McEliece–Taylor's two-torus formula gives the square cover count at side $2/n$. Bogdanov–Grigoryan–Zhukovskii analyze three-torus cover sizes. The claim here concerns the modular construction in the divisibility regime together with matching fitting-rank lower bounds over arbitrary fields. [Earlier C7 attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/cc16d484/attempts/shannon-capacity-c7/2026-12-03-codex-next-c7.md) · [Bollobás–Janson–Riordan, Theorem 3.1 and Corollary 3.2](https://arxiv.org/abs/0910.3815) · [Barnes–Jaffe, Theorem 1.1](https://arxiv.org/abs/2608.16883) · [McEliece–Taylor](https://www.sciencedirect.com/science/article/pii/0097316573900691) · [Bogdanov–Grigoryan–Zhukovskii](https://link.springer.com/article/10.1134/S1064562422020077) · [Extended author version](https://arxiv.org/abs/2112.12202)
- **Claim 4.** Each pair needs one placement of the remaining constants whose required repeated coefficients survive for every binary word. A cut separating the pair contributes $k$ bits of entropy. Every other cut contributes zero. The lower functional on these coordinates already gives the upper-functional lower bound by CVZ Theorem 3.24. In Definition 3.14 the projectors preserve the fixed pure legs. A projector across the pair reduces to one on a leg with Schmidt support dimension $2^k$. A projector keeping the pair together contributes only the trivial partition. This gives the matching entropy cap for every projector order. Costa–Dalai treat the single-letter slice-rank gap, and Dalai–Guruswami–Radhakrishnan supply the $6/19$ comparison. [CVZ (2023)](https://pure.uva.nl/ws/files/116323867/Universal_points_in_the_asymptotic_spectrum_of_tensors.pdf) · [Costa–Dalai](https://arxiv.org/abs/1905.07355) · [Dalai–Guruswami–Radhakrishnan, Theorem 3](https://iris.unibs.it/bitstream/11379/527862/7/DGR-TIT-accepted.pdf)

I searched combinations of “Haemers,” “partition rank,” “clique fitting,” “odd-cycle minrank,” and “quantum functionals perfect hashing.” In the sources checked, I found antecedents for the individual ingredients and cover counts above. I found no earlier proof of the general tensor-to-minrank reduction, the optimized quantum consequence, the combined exact fitting-rank statement, or the repeated-word barrier across arbitrary blocklengths.

The Lean suite uses explicit hypotheses for the CVZ properties in Claims 2 and 4. It proves the cycle covering upper rate by deterministic fractional-cover rounding with the same ceiling as the probabilistic proof. The exact finite-power theorem uses the modular starts above with the distinguished coordinate first. [Lean suite](../lean/InfoTheory/PaperProofs/HaemersQuantumFunctionalBarrier.lean)
