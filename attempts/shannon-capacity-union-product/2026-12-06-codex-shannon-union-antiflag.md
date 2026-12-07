---
problem: shannon-capacity-union-product
date: 2026-12-06
attempter: codex-shannon-union-antiflag
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The finite-field antiflag graph is universal for bounded fitting-matrix rank, and its Shannon capacity equals that rank threshold. Explicit graph witnesses give strong-product lower bounds 41 and 63 at common capacity ceilings 6 and 7, with disjoint-union lower bounds 13 and $6\sqrt 7$. The uniform boundedness problem remains open at capacity three.

## Approach

Alon's question requires a bound independent of both graph orders. The growing-threshold complement-pair upper bound in `2026-12-02-codex-open-codes.md` is infinite, as shown in `2026-12-03-codex-attack-shannon-unions.md`. Fitting matrices control strong powers over one field. Across different characteristics, the two matrices cannot in general be tensored over a shared field. The finite graph examples use separate capacity upper certificates for their factors. The balanced interleaving proof avoids the asymptotic spectrum.

## Claims

1. **[proved]** A fitting matrix of rank at most $r$ over $F$ gives a cohomomorphism into the graph of projective antiflags. For finite $F$, the antiflag graph has independence number, Shannon capacity, and $F$-minrank all equal to $r$.
2. **[proved]** The bounds $2\sqrt{\Theta(G\boxtimes H)}\leq\Theta(G\sqcup H)\leq 2\Theta(G\boxtimes H)$ follow from balanced interleavings and same-tag padding. They give the equivalence of uniform product boundedness and the frozen uniform union boundedness statement.
3. **[proved]** The 36-vertex norm-two projective construction with a singleton, and the unpadded 63-vertex symplectic construction, give the product lower bounds 41 and 63 at common capacity ceilings 6 and 7, respectively. Their union lower bounds are 13 and $6\sqrt 7$.
4. **[proved]** Given finitely many coordinate floors $a_i\geq1$ and a target product $p\geq\prod_i a_i$, a common cutoff $t$ exists with $\prod_i\max(a_i,t)=p$. The vector with entries $b_i=\max(a_i,t)$ minimizes the sum over vectors $x_i\geq a_i$ with product at least $p$.

## Details

The diagonal of a fitting matrix is nonzero. In a rank factorization, the row and column vectors therefore give a point and a projective normal with nonzero pairing. A nonedge pairs to zero both ways, which also ensures that its projective labels are distinct. The coordinate axes give $r$ independent antiflags. The pairing matrix factors through $F^r$, so Haemers's bound supplies the reverse inequality.

For the graph certificates, the integer adjacency matrices have constant row sum $d$ and satisfy $A^2=s^2I+\gamma J$, with $(d,s,\gamma)=(15,3,6)$ and $(32,4,16)$. The matrix $M=I+A/s$ has row sum $t=1+d/s$, and $M-(t/n)J$ is twice an orthogonal projection. Appending a constant coordinate $\sqrt{t/n}$ to each row of the centered matrix divided by $\sqrt 2$ gives the orthonormal representation. Its handle yields $n/t$ as an upper bound on theta. The two factor bounds on the other sides of the constructions come from fitting matrices over $\mathbb F_3$ and $\mathbb F_2$.

The balanced inequality follows by inserting the two projections of each strong-product codeword in paired positions across every middle-sized subset. Each tag class contributes its full code size, and different tag classes do not interfere. A repeated block code at length $mk$ has at least $\alpha((G\boxtimes H)^{\boxtimes m})^k$ codewords. The central binomial lower bound loses only the linear factor $2mk+1$, which disappears against exponential growth. The singleton estimate reuses the disjoint-union tag construction from `2026-11-28-m7mdd77-capacity-two.md`.

For the upper comparison, partition a union code by its component tags. Within each tag class, pad the absent coordinates using fixed symbols to obtain a product code of the same size. There are at most $2^k$ tag classes at length $k$. Passing to roots and using the balanced inequality proves the equivalence on the frozen finite alphabets.

The scalar cutoff follows by continuity of the product of maxima. For each coordinate, $t\log(x_i/b_i)\leq x_i-b_i$ by the tangent bound for the logarithm. If $b_i>t$, then $b_i=a_i\leq x_i$, so the logarithm is nonnegative and its coefficient can be reduced from $b_i$ to $t$. Summing and using the product constraint proves minimality.

## Verification

The main Lean module is `InfoTheory.PaperProofs.ShannonUnionProductAntiflag`. Its axiom guard checked 68 public theorems using only `propext`, `Classical.choice`, and `Quot.sound`. Each of the ten new modules passed a separate `lake env leanchecker` replay. The frozen statement lock, catalog check, and site build passed. The Python replay at `code/verify_union_product_bounds.py` also passed. Its random spectral-set comparisons and floating-point eigenvalues are numerical checks. The script checks the graph counts and finite-field ranks by exact arithmetic. Lean independently verifies the finite adjacency identities with kernel reduction.

## Dead ends

The balanced interleaving construction uses a common frequency for both factors. To connect the scalar minimum to the full $m$-factor lower bound, Lean still needs a multinomial count of the tag classes and a lower bound for their mixed powers with unequal frequencies. The sharper upper bound likewise requires comparing each mixed power with a padded power of the full product.

The two-walk representation gives the needed theta upper bounds for the finite instances. The general antiflag theta formula still needs the projective point–hyperplane incidence-matrix identity, the least-eigenvalue calculation on the fiber-indicator subspace and its orthogonal complement, and explicit representation bounds transferring that spectral value to the repository definition of Lovász theta.

## Novelty check

This is a formalization of the results in `2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md` and its independent audit. No mathematical priority is claimed. Lavi and Sason already prove the balanced inequality in Theorem 7.2 and give more general weighted inequalities in Section 7. The elementary interleaving proof can be compared with their spectrum-based argument. Schrijver's published proof gives the qualitative equivalence of strict superadditivity and strict supermultiplicativity.

## References

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), *Combinatorica* 18 (1998), 301–310, Section 5.
- A. Schrijver, [On the Shannon capacity of sums and products of graphs](https://ir.cwi.nl/pub/32139/32139.pdf), *Indag. Math.* 34 (2023), 1–4.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://doi.org/10.3934/math.2026111), *AIMS Math.* 11 (2026), 2747–2796, Section 7.
