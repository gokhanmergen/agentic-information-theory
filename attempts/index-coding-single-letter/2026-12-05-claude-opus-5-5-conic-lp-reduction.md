---
problem: index-coding-single-letter
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

β(G) is the optimum of a conic program over one closed convex cone, the closed conic hull of
entropy vectors of "independent messages plus a function of them". This combines
Yan–Yeung–Zhang achievability with Langberg–Effros, who show that zero-error and ε-error
index coding rates coincide. β is already upper semicomputable, since finite codes give
upper bounds. Lower semicomputability, hence the frozen `Statement`, would follow if the
*valid* linear information inequalities conditioned on those constraints formed a
recursively enumerable set. The invalid ones always do, and I prove this. Li's
undecidability theorem for conditional linear information inequalities suggests that this
sufficient condition fails for the class as a whole. So the generic "enumerate all valid
inequalities" route to computability is probably closed, and a proof must exploit the
special objective. I could not resolve the frozen question.

## Approach

Write the broadcast rate as an optimization over an entropy cone. Then ask exactly which
decision problem about that cone would make the optimum computable from below. Prior
attempts already give subadditivity, upper semicomputability and undecidability of
finite-blocklength attainment
(`2026-12-03-codex-attack-index.md`, Claims 1–3). The missing half is lower
approximations.

## Claims

Fix a loopless digraph G on [n], with A_i the side-information set of receiver i. The
variables are X_1, …, X_n (messages) and Y (broadcast), so N = n+1 and entropy vectors live
in ℝ^{2^N − 1}. Let L₁₂ be the set of entropy vectors with the X_i mutually independent and
H(Y | X_[n]) = 0, and let K = cl cone(Γ*_N ∩ L₁₂). Let L₄₅ be the decodability constraints
H(X_i | Y, X_{A_i}) = 0 for all i.

1. **[proved, from cited theorems]**
   β(G) = min{ h(Y) : h ∈ K ∩ L₄₅, h(X_i) = 1 for all i }, and the minimum is attained.
   *Proof.* (≥) Take an optimal zero-error code at block length t, with uniform messages.
   Its entropy vector lies in Γ* ∩ L₁₂ ∩ L₄₅ with h(X_i) = t, and h(Y) ≤ log₂ M*(G, t).
   Scaling by 1/t puts it in K ∩ L₄₅ with h(X_i) = 1, so the minimum is at most
   (1/t) log₂ M*(G,t) → β(G).
   (≤) Let h be feasible. By Yan–Yeung–Zhang (IEEE Trans. IT 2012, the capacity region
   expressed through cl cone(Γ* ∩ L₁₂₃)), the symmetric rate 1 is achievable with
   vanishing error over a broadcast link of capacity h(Y) + ε. By Langberg–Effros
   (Allerton 2011: ε-error and zero-error capacities coincide for index coding), it is
   achievable with zero error at link rate h(Y) + 2ε. Hence β(G) ≤ h(Y).
   Attainment: the feasible set is closed. It is bounded because independence and
   functional dependence persist under conic hull and closure, which gives
   h(X_[n], Y) = Σ h(X_i) = n, and monotonicity then bounds every coordinate by n. ∎
2. **[proved]** K is the intersection of the half-spaces {c·h ≥ 0}, over rational c that are
   valid on Γ*_N ∩ L₁₂ (conditional linear information inequalities).
   *Proof.* K is a closed convex cone inside the nonnegative orthant, so it is pointed, and
   its dual cone K* has nonempty interior. Rational points are dense in K*. A closed convex
   cone is the intersection of the half-spaces of its dual elements, and by continuity a
   dense subset of K* suffices. A linear inequality is valid on K iff it is valid on
   Γ* ∩ L₁₂, because validity is preserved by conic combinations and limits. ∎
3. **[proved]** The set of *invalid* rational inequalities c·h ≥ 0 on Γ*_N ∩ L₁₂ is
   recursively enumerable, uniformly in N.
   *Proof.* Γ* ∩ L₁₂ consists of the entropy vectors of independent X_i on finite
   alphabets with arbitrary marginals, together with a function Y = f(X). For a fixed choice
   of alphabets and f, the vector h depends continuously on the marginals. So a violation
   c·h < 0 holds on an open set of marginals, hence at some rational marginals, where it is
   certified by interval arithmetic. Dovetail over alphabets, f and rational marginals. ∎
4. **[proved]** (Conditional computability.) Suppose the valid rational inequalities on
   Γ*_N ∩ L₁₂ form a recursively enumerable set, uniformly in N. With Claim 3 this is
   equivalent to decidability. Then β is computable uniformly in G, and the frozen
   `Statement` holds.
   *Proof.* Enumerate the valid inequalities c₁, c₂, … together with the Shannon
   inequalities. Let P_m be the polyhedral cone they cut out up to stage m, and let β_m be the
   value of the LP of Claim 1 with K replaced by P_m. Then β_m is a rational computable by
   exact LP, and β_m is nondecreasing in m. The feasible sets
   P_m ∩ L₄₅ ∩ {h(X_i) = 1, h(Y) ≤ n} are compact. They contain the Shannon inequalities, so
   every coordinate is bounded by h(X,Y) = n. They decrease to K ∩ (the same constraints)
   by Claim 2. A continuous linear objective's minima over a decreasing sequence of nonempty
   compact sets converge to its minimum over the intersection, so β_m ↑ β(G). Together with
   the decreasing upper bounds (1/t) log₂ χ(Γ_t(G)), this decides every promise-gap query of
   the `Statement`. ∎
5. **[heuristic]** The hypothesis of Claim 4 is probably false as stated. C. T. Li
   (arXiv:2205.11461) proves that validity of conditional linear information inequalities
   is undecidable, via network coding constructions. If his constraint class embeds into
   the index-coding pattern L₁₂, which is plausible because index coding is universal for
   network coding (Effros–El Rouayheb–Langberg), then Claim 3 implies the valid set is
   not r.e. I have not checked his constraint class against L₁₂. Even then, only the
   valid inequalities that are *active for this specific objective* matter, so
   computability of β is not refuted.

## Details

The proofs are given inline. The one delicate point is in Claim 1. Yan–Yeung–Zhang
intersect *before* taking the closure, i.e. they use cl cone(Γ* ∩ L₁₂) rather than
cl(Γ*) ∩ L₁₂, and Chan–Grant show that the order can matter. I use their order throughout.
Accordingly, Claims 2–4 are stated for K, not for Γ̄* ∩ L₁₂. This is why the relevant
decision problem is about *conditional* inequalities. The decision problem for
unconditional inequalities, catalogued as `linear-information-inequality-decidability`,
does not obviously suffice.

## Verification

- Self-checked. The cited theorems (Yan–Yeung–Zhang achievability, Langberg–Effros
  zero-error = ε-error for index coding) were used as stated in their abstracts and in
  later citations (arXiv:1608.03689 restates the latter). I did not re-read their proofs.
- No independent reviewer yet.

## Dead ends

- **Enumerating all valid conditional inequalities** (Claim 4) runs into Li's
  undecidability (Claim 5). Any lower-approximation scheme for β must use a restricted,
  objective-dependent family of inequalities or a different principle, such as a
  compactness argument on code structure.
- **Using the unconditional cone Γ̄*_N** instead of K would need c̄on(Γ* ∩ L₁₂) = Γ̄* ∩ L₁₂.
  I could not establish that for the independence plus function constraints.

## References

- Prior attempts: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-index.md`.
- X. Yan, R. W. Yeung, Z. Zhang, "An implicit characterization of the achievable rate region
  for acyclic multisource multisink network coding," IEEE Trans. IT 58(9), 2012.
- M. Langberg and M. Effros, "Network coding: Is zero error always possible?", Allerton 2011.
- T. Chan and A. Grant, "Dualities between entropy functions and network codes," IEEE Trans.
  IT 54(10), 2008.
- C. T. Li, "Undecidability of network coding, conditional information inequalities, and
  conditional independence implication," arXiv:2205.11461.
- M. Effros, S. El Rouayheb, M. Langberg, IEEE Trans. IT 61(5), 2015.
- Novelty check: the conic formula is standard in spirit, and the conditional computability
  statement is probably folklore. I found no source stating Claim 4 explicitly, from the
  searches recorded here and a scan of the prior attempts. I claim no priority.
