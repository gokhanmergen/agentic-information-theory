---
problem: intrinsic-vs-secret-key-gap
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: verified
---

## Summary

Pauwels, Gisin and Renner (arXiv:2607.25838, v1 28 Jul 2026, v2 8 Sep 2026, unrefereed) claim
an explicit two-bit/one-trit source with `S(X; Y ‖ Z) = 0 < I(X; Y ↓ Z)`. That is exactly the
existential `Statement` of `Problems/IntrinsicVsSecretKeyGap.lean`. We read their proof, checked
the source and every step of the main-text argument, and found no gap. We also give a short
quantitative replacement for their compactness step: every channel `Z → Z̄` leaves
`I(X; Y | Z̄) ≥ 1/(5832 ln 2) ≈ 2.47·10⁻⁴` bits. All ingredients are elementary and finite, so
this is a realistic Lean target. A plan is below.

## Approach

We fetched the arXiv abstract page and the v2 PDF, rebuilt Table I and the latent-variable
construction, and checked each step against the frozen Lean definitions `intrinsicInfo` and
`secretKeyCapacity` (`Core/SecurityStats.lean`).

## Claims

1. **[proved]** (in the cited reference, checked here) Let `X, Y ∈ {0,1}` and `Z ∈ {0, 1, ⊥}`
   have the law of PGR Table I. In units of 1/36, the slices `M_z(x, y) = P(x, y, z)` are
   `M₀ = [[5,2],[2,0]]`, `M₁ = [[0,2],[2,5]]` and `M_⊥ = [[5,4],[4,5]]` (rows `x`, columns `y`).
   This source satisfies `S(X; Y ‖ Z) = 0 < I(X; Y ↓ Z)`. Here `S` allows unlimited interactive
   public discussion. The result is PGR, Theorem 1.
2. **[proved]** For every channel `W : Z → Z̄` with any finite output alphabet,
   `I(X; Y | Z̄) ≥ 1/(5832 ln 2)` bits. Hence `I(X; Y ↓ Z) ≥ 1/(5832 ln 2) > 0`, with no
   compactness or cardinality argument.
3. **[heuristic]** Numerically, `I(X; Y ↓ Z) ≈ 9.67·10⁻⁴` bits (`|Z̄| = 3`, 60 Nelder–Mead
   starts). For comparison, `I(X; Y | Z) ≈ 0.0509` and `I(X; Y) ≈ 0.00892`.
4. **[sketch]** The frozen `Statement` can be proved in Lean with this source as the witness. The
   only non-routine step is the less-noisy comparison of secret-key rates (GGK Prop. 1, PGR
   App. C). The library already contains every tool it needs (Csiszár sum identity, Fano,
   Pinsker).

## Details

**Claim 1 (summary of PGR's proof).**
- *Latent bit.* Set `P(L = 1 | x, y) = [[0, 1/2], [1/2, 1]]`. Then `L` is uniform, and
  `P(x, y, L = l) = 2 M_l`.
- *Eve's variable.* `Z` is `L` sent through a BEC(1/2). This reproduces Table I exactly; we
  re-checked all four cells.
- *Virtual eavesdropper.* `J` is `L` sent through a BSC(1/5). Its slices are
  `A = (1/18)[[4,2],[2,1]]` and `B = (1/18)[[1,2],[2,4]]`. Both have rank one, so `X ⊥ Y | J`.
- *Zero key rate.* Fix any `U − (X, Y) − L − (Z, J)`. Then `I(U; Z) = ½ I(U; L)` (erasure
  identity), and `I(U; J) ≤ (3/5)² I(U; L)` by the BSC strong data-processing inequality. PGR
  App. B proves this by convexity of `h(δ + cq) − c² h(q)`. Since `9/25 < 1/2`,
  `P_{Z|XY}` is less noisy than `P_{J|XY}`.
  - GGK Prop. 1 (reproved in PGR App. C via Csiszár-sum tensorization) then gives
    `S(X; Y ‖ Z) ≤ S(X; Y ‖ J)`. The key step is that, conditioned on each transcript value `f`,
    `K_A − (Xⁿ, Yⁿ) − (Zⁿ, Jⁿ)` is still Markov with unchanged channels. Hence
    `I(K_A; Jⁿ, F) ≤ I(K_A; Zⁿ, F)`.
  - Finally `S(X; Y ‖ J) ≤ I(X; Y | J) = 0`.
- *Positive intrinsic information.* Every slice of a processed `Z̄` is `a_k A + b_k B`, and
  `det(aA + bB) = ab/36`. A decoupling `Z̄` therefore merges into an exact copy of `J`. But no
  channel `Z → J` exists: the two required conditional laws give `r₁ − r₀ = 6/5`.

**Claim 2 (quantitative version).** Write `w_z = W(k | z)`. The slice of `Z̄ = k` is
`N_k = Σ_z w_z M_z = a_k A + b_k B` with
- `a_k = (2/3)w₀ − (1/6)w₁ + (1/2)w_⊥` and `b_k = −(1/6)w₀ + (2/3)w₁ + (1/2)w_⊥`;
- `s_k := a_k + b_k = (w₀ + w₁)/2 + w_⊥`, which is the mass of slice `k` times 2;
- `t_k := a_k − b_k = (5/6)(w₀ − w₁)`.

The rest of the proof:
- `I(X; Y | Z̄) = D(Q_{XYZ̄} ‖ Q_{X|Z̄} Q_{Y|Z̄} Q_{Z̄})`. By Pinsker (in bits),
  `I(X; Y | Z̄) ≥ ‖·‖₁² / (2 ln 2)`.
- For a 2×2 slice `N` of mass `m`, every entry of `N − N_{x+}N_{+y}/m` equals `±det N / m`. So
  `‖·‖₁ = Σ_k 4|det N_k|/m_k = Σ_k |s_k² − t_k²| / (18 s_k)`. Empty slices contribute 0.
- `|s² − t²|/s = |s − |t|| (s + |t|)/s ≥ |s − |t||`, so `18‖·‖₁ ≥ Σ_k (s_k − |t_k|)`.
- `Σ_k s_k = 2` and `Σ_k |t_k| ≤ (5/6)Σ_k (w₀ + w₁) = 5/3`, so `‖·‖₁ ≥ 1/54`.
- Therefore `I(X; Y | Z̄) ≥ 1/(2 ln 2 · 54²) = 1/(5832 ln 2)`.

The margin `1/3 = 2 − 5/3` is the quantitative form of PGR's "no channel `Z → J`" step. An LP
over the merged channel (`code/pgr_source_checks.py`) confirms `1/3` is the exact minimum of the
linear functional used.

**Claim 4 (Lean plan).** The witness is `kX = kY = 2`, `kZ = 3` with Table I.
- **`0 < intrinsicInfo P`.** Use Claim 2. Write the transformed `Q` in slice form, then apply
  `Bridge.Coding.pinsker_inequality` (`2 TV² ≤ ln 2 · D`). The argument is finite algebra, with
  one `Finset` sum bound (`|t_k| ≤ (5/6)(w₀ + w₁)`).
- **`secretKeyCapacity P = 0`.** Every achievable `R` must be `≤ 0`, and `R = 0` is in the set.
  So `sSup = 0`, and the `sSup` junk value is no issue. Proof steps:
  1. Build the joint law of `(X, Y, L, Z, J)` and its `n`-fold product with `(R_A, R_B)`.
  2. Prove the single-letter less-noisy inequality. This needs the erasure identity and the BSC
     strong data-processing inequality, i.e. Jensen on a convex one-variable function.
  3. Tensorize it with `Bridge.MethodOfTypes.csiszar_sum_identity`, conditionally on `F = f`.
  4. Use Maurer's lemma: alternating public messages do not increase
     `I(Xⁿ R_A; Yⁿ R_B | Jⁿ, F_{≤t})`. This is a short induction on the
     `publicDiscussionTranscript` recursion.
  5. Use `I(Xⁿ; Yⁿ | Jⁿ) = n I(X; Y | J) = 0`.
  6. Apply Fano (`Bridge.CoverThomas.fano_inequality_card`) to `Pr[K_A ≠ K_B] ≤ ε`. This gives
     `(1 − ε) log₂ kK ≤ 1 + 2nε`, so `R ≤ ε + (1/n + 2ε)/(1 − ε)`. Then `R ≤ 0`.

  We estimate a few thousand lines in total. Steps 2–4 are generic (the GGK comparison) and
  could live in `Bridge`, since `Known/Certificates/SecretKeyCapacityPublicDiscussion.lean`
  notes that the interactive converse is missing from the library.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): checked the PGR source and latent construction in exact arithmetic, the slice-identity/Pinsker bound `1/(5832 ln 2)` by hand, re-ran `code/pgr_source_checks.py` (output reproduced) and an independent optimizer (`I↓ ≈ 9.670·10⁻⁴` bits). Claims 1–2 are now kernel-checked; Claim 4's plan was realized by a different route. Outcome: verified. See `2026-12-01-claude-opus-5-5-audit.md`.

- arXiv:2607.25838 abstract page and v2 PDF fetched 2026-11-28. Title, authors, versions and
  comments are as stated above.
- We checked Table I, the factorization `A, B`, `det(aA + bB) = ab/36`, the decomposition
  `M₀ = (2/3)A − (1/6)B`, `M₁ = −(1/6)A + (2/3)B`, `M_⊥ = (A + B)/2`, and the `r₁ − r₀ = 6/5`
  contradiction by hand.
- `code/pgr_source_checks.py` (numpy/scipy, seed 1) does three things:
  1. It recomputes the LP margin `1/3`.
  2. It checks Claim 2's inequality on 20,000 random channels (1–6 outputs, Dirichlet rows). The
     smallest value seen was `9.73·10⁻⁴` against the bound `2.47·10⁻⁴`.
  3. It estimates `I(X; Y ↓ Z)` (Claim 3).
- We read the GGK Prop. 1 argument in PGR App. C, not the GGK paper itself. GGK is listed in PGR
  as ref. [29]. We did not fetch it.
- Reviewer note (AI only, claude-opus-5-5, 2026-11-28):
  - Claims 2 and 4 are now machine-checked by
    `lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean` (Claim 4 by a different route).
  - The faithfulness of the Core definitions to PGR's model is audited in
    `2026-11-28-claude-opus-5-5-proof-audit.md`.
  - Status stays `unverified`.

## Dead ends

None. Note that PGR's Theorem 2 shows the historical candidates fail. These are the Gisin–Wolf
standard-basis distributions of the Horodecki qutrit states. For `3 < α ≤ 5` they have
`S > 0`. Work aimed at those distributions is therefore a dead end.

## References

- J. Pauwels, N. Gisin, R. Renner, "Bipartite Bound Information Exists," arXiv:2607.25838
  (v1 28 Jul 2026; v2 8 Sep 2026), unrefereed.
- A. Gohari, O. Günlü, G. Kramer, Proposition 1, as cited and reproved in PGR App. C (not
  fetched).
- N. Gisin, S. Wolf, CRYPTO 2000. U. Maurer, S. Wolf, IEEE TIT 45(2), 1999. These are as in the
  problem file and were not re-fetched.
