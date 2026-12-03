---
problem: graph-entropy-subadditivity
date: 2026-12-03
attempter: codex-attack-graph-entropy
model: gpt-6.2-sol
type: reduction
status: unverified
---

## Summary

Körner's edge-union question is equivalent to bounding the complementary entropy of an OR product under any coupling by that of the strong product under the independent coupling. In particular, a positive answer would force equality of the Shannon capacities of the OR and strong products of every vertex-transitive pair, even when the strong product is strictly supermultiplicative. Any strict violation can be converted to a uniform violation with isomorphic, edge-disjoint factors and amplified linearly by lexicographic powers.

## Approach

The coordinatewise product of strong-power colorings fails on mixed edges. Earlier work identified the exact forest constraint for a large family of such colorings and singled out the pentagon OR cube as a test case. I instead used balanced disjoint unions to retain any savings from coding two graphs jointly under their strong product. This suggests comparing OR and strong products directly, including at pairs such as a vertex-transitive graph and its complement, where the strong capacity is already known. I tested the approach against the Schläfli pair and the two-weight binary Gilbert graph.

## Claims

Write \(B(G,P)=\bar H(G,P)\) for the quantity in the frozen statement. Write \(A\vee D\) for the OR product and \(F\cup G\) for ordinary edge union on a common vertex set.

1. **[proved]** The following two assertions are each equivalent to the frozen universal edge-union inequality:
   \[
   B(F\cup G,P)\le B(F\boxtimes G,P^{\otimes 2})
   \quad\text{for every }F,G,P\text{ on a common vertex set},
   \tag{1}
   \]
   \[
   B(A\vee D,Q)\le B(A\boxtimes D,Q_A\otimes Q_D)
   \quad\text{for every joint law }Q\text{ on }V(A)\times V(D).
   \tag{2}
   \]
   At a product law (2) must hold with equality. It follows that the frozen statement implies \(R_0(A\vee D)=R_0(A\boxtimes D)\) for arbitrary graphs and \(\Theta(A\vee D)=\Theta(A\boxtimes D)\) for vertex-transitive graphs. With a vertex-transitive graph \(A\) and its complement, the resulting necessary identity is \(\Theta(A\vee\overline A)=|V(A)|\).

2. **[proved]** If the frozen inequality fails, it fails for some uniform law and isomorphic, edge-disjoint factors. For such a witness \(F,G\) on \(n\) vertices with gap \(\gamma>0\) bits, every integer \(k\ge1\) gives a uniform witness on \(n^k\) vertices with isomorphic, edge-disjoint factors and gap \(k\gamma\).

3. **[proved]** Let \(H=F\cup G\) and let \(\vartheta(H,P)\) and \(\Theta(H,P)\) be the probabilistic refinements in the confusability convention. Unconditionally,
   \[
   B(H,P)-B(F\boxtimes G,P^{\otimes 2})
      \le \log_2\vartheta(H,P)-\log_2\Theta(H,P).
   \tag{3}
   \]
   In particular (1) holds whenever capacity meets the Lovász bound for the union at the specified law.

4. **[proved]** For the Schläfli graph \(S\), no scalar fitting matrix for \(S\vee\overline S\) that depends only on the two separate coordinate relations (equal, adjacent in \(S\), or distinct and nonadjacent in \(S\)) has rank below \(27\) over a prime field or a field of characteristic zero. The prime characteristics two and three use finite exhaustive certificates below.

## Details

### 1. Swapping the components

The balanced disjoint-union identity of Charpenay, Le Treust and Roumy (Corollary III.3 in their 2023 ISIT preprint) is
\[
 B(A\sqcup D,\tfrac12P_A\oplus\tfrac12P_D)
 =\tfrac12 B(A\boxtimes D,P_A\otimes P_D).
 \tag{4}
\]
It holds for the same complementary graph entropy by their operational characterization in Eq. (2). In particular two copies of the same probabilistic graph have the original entropy, using \(B(H^{\boxtimes2},P^{\otimes2})=2B(H,P)\). This last identity follows by regrouping the iid lengths into consecutive blocks of size two. Lengths of either parity give the same per-letter limsup since one extra coordinate fully colored costs at most \(\log_2|V(H)|\) bits and preserves the probability of the selected set exactly.

On two copies of \(V\), place \(F\) then \(G\) to form \(F'\) and \(G\) then \(F\) to form \(G'\). All cross-copy pairs are nonedges in both. Give the graph the law \(P'=\tfrac12P\oplus\tfrac12P\). Then \(F'\cup G'=(F\cup G)\sqcup(F\cup G)\). Equation (4) gives
\[
 B(F'\cup G',P')-B(F',P')-B(G',P')
 = B(F\cup G,P)-B(F\boxtimes G,P^{\otimes 2}).
 \tag{5}
\]
Applying the frozen inequality to the left proves (1). Conversely,
\(B(F\boxtimes G,P^{\otimes2})\le B(F,P)+B(G,P)\)
by separately coloring the two columns on intersected high-probability sets. The same calculation works for any two marginal laws.

An independent-set blowup over a graph preserves \(B\) with the pushforward law. To see this directly, let \(\pi:\widetilde V\to V\) be the projection, and make distinct points adjacent precisely if their projections are adjacent. An admissible colored set on the base pulls back under \(\pi^t\), with the same mass and a proper coloring. In the other direction, take the image of a colored set on the blowup. It has at least the same mass under the pushforward law. Choose one representative from the colored set for each word in the image and give the word that representative's color. Adjacent distinct base words have adjacent representatives independently of the choices. This verifies both block inequalities. Empty fibers or zero-mass vertices can be deleted, because intersecting a colored set with the support changes no probability and cannot spoil properness.

For (2), put graphs \(F,G\) on \(V(A)\times V(D)\) whose edges are the lifts of \(A,D\) along the first and second projections. Their union is \(A\vee D\). The strong product \(F\boxtimes G\) is an independent-set blowup of \(A\boxtimes D\) up to the following harmless distinction. A copied coordinate's two vertices may differ within a fiber, in which case they are nonadjacent rather than equal. This can only remove edges relative to the independent-set blowup of \(A\boxtimes D\). More precisely, the projection on the two active coordinates maps every edge of \(F\boxtimes G\) to an edge of \(A\boxtimes D\). A typical-set coloring of the latter under \(Q_A\otimes Q_D\) therefore pulls back to \(F\boxtimes G\) under \(Q^{\otimes2}\). It follows that (1) implies (2). In the converse direction take \(A=F,D=G\) and put \(Q\) on the diagonal, with marginal \(P\). Restricting the OR product to the support is exactly \(F\cup G\) on the support of \(P\). This proves (1).

For a product law, \(A\boxtimes D\subseteq A\vee D\) ensures the reverse comparison by monotonicity. For general laws, maximizing \(B(A\vee D,Q)\) over \(Q\) in (2) bounds \(R_0(A\vee D)\) by \(R_0(A\boxtimes D)\), using the identity \(R_0(K)=\max_Q B(K,Q)\) (Charpenay–Le Treust–Roumy, 2025 revision, Lemma 1). Monotonicity gives the other direction. If \(A,D\) are vertex-transitive, both products are vertex-transitive, and \(\bar H(K,U)=R_0(K)=\log_2(|V(K)|/\Theta(K))\) for a vertex-transitive \(K\). This is also shown directly in Claim 2 of the 2026-12-01 pentagon attempt. Thus the two graph rates must be equal precisely when the corresponding two capacities are equal. For \(D=\overline A\), the strong product contains the independent diagonal and its Lovász bound is \(\vartheta(A)\vartheta(\overline A)=|V(A)|\), proving the last assertion.

In particular, a strict separation for either of Sason's ordered lexicographic products of a vertex-transitive pair from its strong product would already refute the frozen inequality, since \(A\boxtimes D\subseteq A\circ D\subseteq A\vee D\). For the Schläfli pair, the threshold is exactly \(27\). In contrast, comparison with \(\Theta(S)\Theta(\overline S)\) would use a threshold at most \(21\).

### 2. Reductions on the witnesses and amplification

A strict violation persists on approximating \(P\) by a rational law, by continuity of \(B(G,\cdot)=H(\cdot)-\log_2\Theta(G,\cdot)\) for each finite \(G\) (Vrana, Proposition 3.3 and Eq. (59), or the explicit modulus in the later Witsenhausen attempt). Keep the same support. If \(P(v)=m_v/m\), replace each vertex \(v\) by \(m_v\) independent copies in *all three* graphs and use the uniform law. The edge union of the blowups is the blowup of the edge union. The block argument above shows that the three entropies are unchanged. Remove the overlapping edges from one factor. This preserves the edge union and cannot increase a factor entropy. Apply (5) to the resulting disjoint-edge pair, using the strong-product subadditivity to see that its new gap is at least the original. The new factors are isomorphic by swapping the copies and have no edge in common. Their law is still uniform.

Let \(G^{\circ k}\) denote the lexicographic \(k\)th power, where the first differing coordinate determines adjacency. In fact
\[
 B(G^{\circ k},P^{\otimes k})=k B(G,P). \tag{6}
\]
For the lower bound, \(G^{\boxtimes k}\subseteq G^{\circ k}\), and the coentropy of the strong \(k\)th power at the product law is \(k B(G,P)\) by regrouping. To justify the limsup in the frozen definition, any length \(t=km+j\), \(0\le j<k\), can be colored using an \(km\)-block high-probability set and \(j\) singleton labels, while preserving the mass. This makes the full limsup equal to the normalized limsup through lengths divisible by \(k\).

For the upper bound, at blocklength \(t\) write a word over \(V^k\) as \(k\) columns of length \(t\). Use a typical-set coloring for \(G^{\boxtimes t}\) on each column and record the tuple of colors. Choose each column set with probability \(>1-\varepsilon/k\) so the combined set has probability \(>1-\varepsilon\). If two distinct arrays have identical color tuples, consider the first column in which the words differ. Properness of the coloring of that column ensures a row in which the symbols are distinct and nonadjacent in \(G\). The previous columns agree in every row, so at that row the \(k\)-tuples are nonadjacent and different in the lexicographic graph. This is a proper coloring of the strong power of \(G^{\circ k}\), proves the block bound and yields (6) on taking limits.

For any two distinct tuples, the first differing coordinate is the same regardless of the graph. Hence
\[
 (F\cup G)^{\circ k}=F^{\circ k}\cup G^{\circ k}.
\]
Isomorphism and edge-disjointness of \(F,G\) carry over. Equation (6) multiplies the gap by \(k\), proving the claim.

### 3. The Lovász barrier

Write \(\mu(G,P)=\log_2\vartheta(\overline G,P)\). Marton's probabilistic theta identities give
\(\mu(G,P)=H(P)-\log_2\vartheta(G,P)\le B(G,P)\)
and \(\mu(F\cup G,P)\le\mu(F,P)+\mu(G,P)\).
The probabilistic theta refinement is additive in logarithms on strong products under independent laws (Vrana, Theorem 1.1, property P2), so
\[
 \mu(F,P)+\mu(G,P)\le B(F\boxtimes G,P^{\otimes2}).
\]
Subtract this bound at \(H=F\cup G\) and use \(B(H,P)=H(P)-\log_2\Theta(H,P)\) to obtain (3). In particular the classical perfect-union result is consistent with the stronger product comparison.

### 4. Schläfli invariant matrix test

Use the \(27\)-vertex Schläfli graph \(S\) and its complement, the strongly regular graph with parameters \((27,10,1,5)\). The relation matrices \(I,A,J-I-A\), with \(A\) the adjacency matrix of the latter, span the usual three-dimensional matrix algebra. Every separately relation-invariant matrix is a linear combination of the nine tensor products of those matrices. Fitting forces its four relation values on \(\{0,\text{nonedge}\}^2\) to equal one at \((0,0)\), zero at the other three. The diagonal can be made one by dividing the whole matrix by its common diagonal.

In characteristic zero or prime characteristic other than two and three, split the base space into the all-ones subspace and its sum-zero complement. On the latter \(A\) has the two distinct eigenvalues \(1,-5\) of multiplicities \(20,6\). This follows from the strongly regular relation \(A^2=-4A+5I+5J\), with multiplicities computed over the rationals from the trace, then transported by the characteristic polynomial on the sum-zero space in the integral basis \(e_i-e_{27}\). Their residues remain distinct in these characteristics. On a tensor of the two sum-zero eigenspaces in the separate coordinates, the fitting matrix acts by a scalar. A nonzero scalar on any such subspace contributes rank at least \(6^2=36\). Thus a putative rank \(<27\) matrix vanishes on the entire tensor of the sum-zero spaces. It has the form \(J\otimes U+W\otimes J\), for matrices \(U,W\) in the same three-dimensional algebra, using \(J/27\) as the projection onto the all-ones subspace. Its relation values are additive in the two coordinates. The four required relation entries then violate the additive rectangle identity \(1+0=0+0\).

For \(\mathbb F_2,\mathbb F_3\) the eigenspace argument does not apply. The following exact elimination checks all five free relation values in both fields and exits elimination on a candidate once it reaches rank \(27\). It uses the existing explicit cubic-surface line model in the companion complement-product attempt.

```python
from itertools import product
from pathlib import Path
import sys

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path("attempts/shannon-capacity-complement-product/code")))
from cplib import schlafli_intersection

adjacency, _ = schlafli_intersection()
n = len(adjacency)
assert n == 27
assert np.all(np.sum(adjacency, axis=1) == 10)
assert np.array_equal(
    adjacency @ adjacency,
    -4 * adjacency + 5 * np.eye(n, dtype=int) + 5 * np.ones_like(adjacency),
)
relation = 2 * np.ones_like(adjacency) - adjacency - 2 * np.eye(n, dtype=int)
relation_pair = (3 * relation[:, None, :, None] + relation[None, :, None, :]).reshape(
    n * n, n * n
)

# Take the first factor with edges in relation 1, the second in relation 2.
# Swapping the factors gives the displayed Schläfli pair.
for field in (2, 3):
    tested = 0
    for coefficients in product(range(field), repeat=5):
        values = np.zeros(9, dtype=int)
        values[0] = 1
        values[[2, 3, 4, 5, 8]] = coefficients
        matrix = values[relation_pair]
        rank = 0
        for column in range(n * n):
            pivot_rows = rank + np.flatnonzero(matrix[rank:, column])
            if not len(pivot_rows):
                continue
            pivot = pivot_rows[0]
            matrix[[rank, pivot]] = matrix[[pivot, rank]]
            inverse = pow(int(matrix[rank, column]), -1, field)
            matrix[rank, column:] = matrix[rank, column:] * inverse % field
            active = rank + 1 + np.flatnonzero(matrix[rank + 1 :, column])
            matrix[active, column:] = (
                matrix[active, column:]
                - matrix[active, column, None] * matrix[rank, column:]
            ) % field
            rank += 1
            if rank == 27:
                break
        assert rank == 27, (field, coefficients, rank)
        tested += 1
    print(f"F_{field}: {tested} candidates have rank at least 27")
```

## Dead ends

The Schläfli graph supplies the lower bound \(27\) on the strong capacity but the scalar relation-algebra test supplies no upper bound below \(27\) for its OR product. This leaves general fitting matrices, extension fields of characteristic two or three, fractional Haemers bounds, and arbitrary strong powers outside the finite certificate.

Schrijver's theta number is multiplicative for OR products (Cubitt et al., Theorem 26), so its strict gap below the Lovász number on the vertex-transitive binary Gilbert graph initially looked promising for the same comparison. A one-block Schrijver bound only upper-bounds the independence number. Sason's published example is precisely a graph whose Shannon capacity strictly exceeds its Schrijver number. The multiplicativity of the Schrijver number under OR products therefore supplies no separation of the two capacities here.

## Verification and novelty

The Schläfli check is exact arithmetic over the indicated prime fields. The reductions use the published operational characterization of complementary entropy, and the blowup and lexicographic arguments hold directly for the high-probability chromatic definition in the frozen statement. There is no new Lean proof or disproof. The generalized inequality (2), strong-product comparison (1), and amplification are partial results about the open question.

I searched for “complementary graph entropy subadditivity graph union”, “Witsenhausen rate disjunctive strong product”, “Shannon capacity OR versus strong product”, and “complementary graph entropy lexicographic power”. I checked the older graph-entropy attempts, the primary balanced disjoint-union formula, the recent hard instances for strong-product additivity, the lexicographic/strong comparison, and the Schrijver-number counterexample. The balanced disjoint-union formula is known. I found no source using the swapped pair to derive the strong-product comparison for the edge-union question. The 2026-11-27 forest attempt and the 2026-12-01 pentagon audit give the lower threshold \(\Theta(A)\Theta(D)\) for vertex-transitive OR products. The present threshold is the full capacity of the strong product, which can be strictly larger. Sason asks explicitly about a separation involving the two ordered lexicographic products. The Schläfli test restricts its certificate to a specified matrix family and gives no resolution of that separation.

## References

- G. Simonyi, [Perfect graphs and graph entropy. An updated survey](https://www.renyi.hu/~simonyi/perfhgp.pdf), §7.4, the original edge-union question and Marton's results.
- M. Charpenay, M. Le Treust, and A. Roumy, [Complementary graph entropy, AND product, and disjoint union of graphs](https://arxiv.org/html/2305.01459), 2023, Eq. (2), Theorem III.2 and Corollary III.3.
- M. Charpenay, M. Le Treust, and A. Roumy, [On the additivity of optimal rates for independent zero-error source and channel problems](https://arxiv.org/html/2407.02281v3), 2025 revision, Lemma 1 and §IV-C.
- P. Vrana, [Probabilistic refinement of the asymptotic spectrum of graphs](https://arxiv.org/html/1903.01857), Proposition 3.3, Theorem 1.1 and §§4.1–4.2.
- K. Marton, [On the Shannon capacity of probabilistic graphs](https://doi.org/10.1006/jctb.1993.1015), J. Combin. Theory Ser. B 57, 183–195, 1993. Its relevant duality and theta inequality also appear in the references above.
- I. Sason, [Shannon capacity and related graph invariants for lexicographic products](https://www.mdpi.com/1099-4300/28/9/994), 2026, §6 and Eq. (155).
- I. Sason, [An example showing that Schrijver's theta-function need not upper bound the Shannon capacity of a graph](https://doi.org/10.3934/math.2025685), 2025, §3.
- T. Cubitt, L. Mančinska, D. Roberson, S. Severini, D. Stahlke, and A. Winter, [Bounds on entanglement-assisted source-channel coding via the Lovász theta number and its variants](https://arxiv.org/abs/1310.7120), Theorem 26.
- Previous attempts in this directory, including [the forest and one-sided bounds](2026-11-27-gemini-4-neon.md), [the pentagon OR-cube test](2026-12-01-claude-opus-5-5-c5-or-power.md), and the December 2 modular circulant and affine-code investigations. See also [the fixed-composition continuity result](../zero-error-source-coding-side-info/2026-12-03-codex-attack-witsenhausen.md).
