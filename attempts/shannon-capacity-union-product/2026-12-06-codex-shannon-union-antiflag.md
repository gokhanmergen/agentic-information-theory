---
problem: shannon-capacity-union-product
date: 2026-12-06
attempter: codex-shannon-union-antiflag
model: gpt-6
type: partial-result
status: unverified
---

## Summary

This attempt makes two Lean reductions for the explicit threshold constructions in the December 6 antiflag and water-filling analysis. The uniform boundedness problem remains open at capacity three.

## Approach

Alon's question requires a bound independent of both graph orders. The growing-threshold complement-pair upper bound in `2026-12-02-codex-open-codes.md` is infinite, as shown in `2026-12-03-codex-attack-shannon-unions.md`. Fitting matrices control strong powers over one field. Across different characteristics, the two matrices cannot in general be tensored over a shared field. The explicit finite examples therefore require separate capacity upper certificates for their two factors.

## Claims

1. **[proved]** A map preserving distinct nonadjacent pairs is monotone for Shannon capacity. Over any field, a fitting matrix of rank at most $r$ implies Shannon capacity at most $r$.
2. **[proved]** Let a graph on $n$ vertices have an adjacency matrix $A$ with row sum $d$ and $A^2=s^2I+(d^2-s^2)J/n$ for $s>0$. Then its Lovász theta is at most $n/(1+d/s)$. The proof gives an explicit orthonormal representation.

## Details

For the fitting-matrix bound, restrict a fitting matrix to an independent set. The resulting diagonal matrix is nonsingular, so independence number is at most minrank. Tensoring fitting matrices bounds the minrank of every strong power, and taking roots gives the capacity inequality.

In Claim 2 let $M=I+A/s$ and $t=1+d/s$. The given identity and row sums show that $M-(t/n)J$ is twice an orthogonal projection. Append the constant coordinate $\sqrt{t/n}$ to each row of the centered matrix divided by $\sqrt 2$. The vectors have Gram matrix $M$. This gives unit vectors orthogonal at distinct nonadjacent pairs. The constant-coordinate handle gives the claimed value.

## Verification

Lake built `InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.Capacity` and `InfoTheory.PaperProofs.ShannonUnionProductAntiflagSupport.RegularGram`. Individual `lake env leanchecker` replays exited zero for both. The frozen statement lock, catalog, site build, and prior Python replay at `code/verify_union_product_bounds.py` passed. The Python script also checks the separate explicit graph data. These data checks alone do not certify the full capacity conclusions in Lean.

## Dead ends

The two-walk representation is suited to the two concrete graphs in the blueprint. For general projective antiflags the smallest-eigenvalue argument requires both the point–hyperplane incidence subspace and the norm on its orthogonal complement. A single constant common-neighbor count does not capture that decomposition.

## Novelty check

The results support formalization of `2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md` and its independent audit. The fitting-matrix inequality is Haemers's bound. The Gram argument supplies a direct certificate for the textbook spectral theta bound in this special case. Lavi and Sason's Section 7 already proves weighted union/product lower bounds, including the balanced two-factor comparison in Theorem 7.2. Schrijver's published proof gives the qualitative equivalence of strict superadditivity and strict supermultiplicativity.

## References

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), *Combinatorica* 18 (1998), 301–310, Section 5.
- A. Schrijver, [On the Shannon capacity of sums and products of graphs](https://ir.cwi.nl/pub/32139/32139.pdf), *Indag. Math.* 34 (2023), 1–4.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://doi.org/10.3934/math.2026111), *AIMS Math.* 11 (2026), 2747–2796, Section 7.
