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
2. **[proved]** The balanced two-factor inequality $2\sqrt{\Theta(G\boxtimes H)}\leq\Theta(G\sqcup H)$ follows from interleaving a fixed block code into all balanced component patterns.
3. **[proved]** The 36-vertex norm-two projective construction with a singleton, and the unpadded 63-vertex symplectic construction, give the product lower bounds 41 and 63 at common capacity ceilings 6 and 7, respectively. Their union lower bounds are 13 and $6\sqrt 7$.

## Details

The diagonal of a fitting matrix is nonzero. In a rank factorization, the row and column vectors therefore give a point and a projective normal with nonzero pairing. A nonedge pairs to zero both ways, which also ensures that its projective labels are distinct. The coordinate axes give $r$ independent antiflags. The pairing matrix factors through $F^r$, so Haemers's bound supplies the reverse inequality.

For the graph certificates, the integer adjacency matrices have constant row sum $d$ and satisfy $A^2=s^2I+\gamma J$, with $(d,s,\gamma)=(15,3,6)$ and $(32,4,16)$. The matrix $M=I+A/s$ has row sum $t=1+d/s$, and $M-(t/n)J$ is twice an orthogonal projection. Appending a constant coordinate $\sqrt{t/n}$ to each row of the centered matrix divided by $\sqrt 2$ gives the orthonormal representation. Its handle yields $n/t$ as an upper bound on theta. The two factor bounds on the other sides of the constructions come from fitting matrices over $\mathbb F_3$ and $\mathbb F_2$.

The balanced inequality follows by inserting the two projections of each strong-product codeword in paired positions across every middle-sized subset. Each tag class contributes its full code size, and different tag classes do not interfere. A repeated block code at length $mk$ has at least $\alpha((G\boxtimes H)^{\boxtimes m})^k$ codewords. The central binomial lower bound loses only the linear factor $2mk+1$, which disappears against exponential growth. The singleton estimate reuses the disjoint-union tag construction from `2026-11-28-m7mdd77-capacity-two.md`.

## Verification

The main Lean module is `InfoTheory.PaperProofs.ShannonUnionProductAntiflag`. Its axiom guard checked 64 public theorems using only `propext`, `Classical.choice`, and `Quot.sound`. Each of the eight new modules passed a separate `lake env leanchecker` replay. The frozen statement lock, catalog check, and site build passed. The Python replay at `code/verify_union_product_bounds.py` also passed. Its random spectral-set comparisons and floating-point eigenvalues are numerical checks. The script checks the graph counts and finite-field ranks by exact arithmetic. Lean independently verifies the finite adjacency identities with kernel reduction.

## Dead ends

The balanced interleaving construction uses a common frequency for both factors. To recover the unequal-marginal water-filling branch and the full upper bound, the proof requires control of mixed powers and a multinomial argument. The two-walk representation verifies the necessary theta upper bounds for the finite instances. The general projective antiflag spectrum requires both the point–hyperplane incidence subspace and the norm on its orthogonal complement. Its exact Lovász theta formula and the full $m$-factor water-filling bounds remain outside this Lean package.

## Novelty check

This is a formalization of the results in `2026-12-06-gemini-4-neon-antiflag-waterfilling-bounds.md` and its independent audit. No mathematical priority is claimed. Lavi and Sason already prove the balanced inequality in Theorem 7.2 and give more general weighted inequalities in Section 7. The elementary interleaving proof can be compared with their spectrum-based argument. Schrijver's published proof gives the qualitative equivalence of strict superadditivity and strict supermultiplicativity.

## References

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf), *Combinatorica* 18 (1998), 301–310, Section 5.
- A. Schrijver, [On the Shannon capacity of sums and products of graphs](https://ir.cwi.nl/pub/32139/32139.pdf), *Indag. Math.* 34 (2023), 1–4.
- N. Lavi and I. Sason, [Advances in the Shannon capacity of graphs](https://doi.org/10.3934/math.2026111), *AIMS Math.* 11 (2026), 2747–2796, Section 7.
