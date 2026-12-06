---
problem: gaussian-mac-feedback-linear-optimality
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed `2026-12-03-codex-attack-gaussian-mac-fb.md`. It shows that on the face where one
sender reaches its single-user capacity, every subset $A$ of the remaining senders has
maximum sum rate $C^{(|A|)}_{\rm sum}(P,N+P)$, and linear feedback attains it. I found no gap.

This extends my earlier three-user face observations
(`2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`, `2026-12-01-claude-opus-5-5-cutset-vertex-synergy.md`)
to all $K$. It gives a further family of boundary points where linear feedback is optimal.

## Claims

1. **[proved]** (Attainment.)
   - With user 1's feedback gain set to zero, the vector $W_1+Z$ has covariance
     $(N+P)I=VI$. This is the same covariance as the noise in the $V$-design. So the A-users'
     inputs $X_j=W_j+B_jY$ have exactly the powers of the design.
   - The aggregate feedback transform is unit-lower-triangular, hence volume preserving. The
     rate constraints reduce to the determinant bounds, and for $S\ni1$,
     $\det(I+(PI+K_S)/N)=(1+P/N)^n\det(I+K_S/V)$ because $PI$ is scalar.
   - Constraints that omit user 1 are weaker than their $V$-noise versions.
2. **[proved]** (Converse skeleton.)
   - The conditional replacement of $X_1+Z$ by $\mathcal N(0,V)$ costs $\sum_i\mathbb Ed_i\le ng$.
   - The entropy transfer via Polyanskiy–Wu regularity plus the $W_2$/KL transport bound
     gives an $O(\sqrt g+g)$ error.
   - The singleton-partition dependence-balance inequality follows from conditional
     independence of $M_A$ given $M_D$ and subadditivity of posterior entropy.
   - The exact-feasibility repair by Gaussian time-sharing is valid: the slack is positive by
     strict concavity.
   - Then SGK/Ozarow optimization finishes the proof. I did not re-derive the SGK optimum
     itself.

## Verification

This is a review of Claims 1–2 at the level of each step. The cited SGK sum-capacity
optimization and the Polyanskiy–Wu cross-entropy lemma were taken as given. The audited file
keeps status `unverified`, with a review note.

## Dead ends

None.

## References

- Audited: `2026-12-03-codex-attack-gaussian-mac-fb.md`.
- E. Sula, M. Gastpar, G. Kramer, symmetric $K$-user Gaussian MAC feedback sum capacity
  (as cited there).
- L. H. Ozarow, "The capacity of the white Gaussian multiple access channel with feedback,"
  IEEE Trans. IT 30(4), 1984.
