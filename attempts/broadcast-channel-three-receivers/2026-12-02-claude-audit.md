---
problem: broadcast-channel-three-receivers
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

# Adversarial audit of `2026-12-01-gemini-4-neon-cost-free-coset-disproof.md`

## Verdict

**SURVIVES WITH (MINOR, NON-MATHEMATICAL) CORRECTIONS.** The audited file claims
`¬ Statement` (where `Statement` is `umRegion W = bc3CapacityRegion W` for every finite
3-DMBC). It uses the cost-free channel `X = (X2, X3) ∈ {0,1}²`, `Y1 = X2⊕X3⊕N1`,
`Y2 = X2⊕N2`, `Y3 = X3⊕N3`, with `δ1 = 3/100` and `δ2 = δ3 = 13/100`.

I re-derived every step by hand. I audited the interval code line by line and re-ran it. I
also tried to break the result with an independent LP and optimizer search written from
scratch. I found no mathematical error. The certified objective gap is
`J* − sup_UM J ≥ 11.0403433 − 11.028 = 0.0123433`, where `J = R1/C1 + 10·R2/C2 + R3/C2`.

The corrections are all editorial and were made in place in the audited file:
- a reproducibility misstatement about which Python environment runs the second script;
- one heuristic statement in "Dead ends" written in the voice of a proof, now relabeled;
- a misleading attribution: Bound 1 is called "Barron–Chen–Wornell", but no BCW result is used.

## Statement match

1. **[proved]** *(Repaired statement, not the old one.)* The disproof targets the statement
   repaired in commit `49c683f` (2026-11-27), which replaced `marton3InnerBound` by the
   Padakandla–Pradhan (PP) UM region `umRegion`. `git log` shows no later change to
   `lean/InfoTheory/Problems/BroadcastChannelThreeReceivers.lean`. Nothing in
   `Known/Certificates/BroadcastChannelThreeReceivers.lean` is named `statement_false` or
   `statement_true`, and `Solutions/` has no `BroadcastChannelThreeReceivers.lean`.
   The catalog error of `2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md` was
   fixed by that commit. The new disproof is independent of it: every two-receiver marginal
   of the new channel is a pair of parallel BSCs, so Marton's region is optimal on each pair.
2. **[proved]** *(Variable map.)* `umRegion` has 18 rate variables: `K, Ks, L, S, T, Sv`, each
   indexed by `Fin 3`. Message rates are `R_i = T_i + Ks_i + L_{i+2} + K_i`.
   - Covering constraints (1)–(6) of PP: 3+3+3 cyclic constraints for (2), (4), (5), plus
     (3) and (6).
   - Packing constraints (7)–(11) for each receiver. Receiver `i` decodes `(W, U_i, U_{i+2}, V_i)`.
   - One common auxiliary alphabet `Fin k` with `k` arbitrary.
   - Time sharing `Q` as an explicit component.
   - The region is the closure of the convex hull.

   I checked (7), (8), (10), (2) and (4) against the verbatim text of PP (arXiv:1207.3146v6,
   ar5iv). PP state explicitly that each private codebook `V_i` is superposed on the pair
   `(U_ij, U_ki)`. That is why the packing right-hand sides carry `+ I(U_ij; U_ki | Q W)` and
   not a three-way multi-information. A direct joint-typicality computation reproduces (8).
3. **[proved]** *(It is the literature region, not a restricted one.)* Lean differs from PP in
   only two ways:
   - Non-strict inequalities, and `S_i ≥ 0` instead of `S_i > 0`. This only enlarges the region.
   - One common alphabet size `k`. This loses nothing.

   So an outer bound on the Lean `umRegion` is also an outer bound on PP's UM region `α_U`.
   **The disproof is therefore a genuine statement about the literature UM region, not a
   modeling artifact.**

   Caveat: "UM region ≠ capacity" does not mean "all unstructured codes are suboptimal". The
   UM region is PP's *specific* superposition-plus-binning scheme. PP call it "the currently
   known largest" unstructured region, not a proven envelope.

## Re-derivation

4. **[proved]** *(Claim 2: achievability, checked against `IsBC3Achievable`.)* The scheme is
   `X2 = m2 G2`, `X3 = m3 G3 ⊕ e(m1)`, where `G3` is the first `k3` rows of a uniform `G2` and
   `e(m1)` is i.i.d. `Bern(τ)`.
   - **Rank-deficient `G2`.** This does not matter. `m2 G2 ⊕ m3 G3 = (m2 ⊕ (m3, 0)) G2 ∈ C2`
     deterministically. Every collision bound uses only "`uG2` is uniform for `u ≠ 0`".
   - **Message sets.** `Fin M_j` embeds into `F_2^{k_j}` because
     `M_j = max(1, ⌊2^{nR_j}⌋) ≤ 2^{⌈nR_j⌉}`, as the Lean definition requires.
   - **Receiver 1, step 1.** This needs `R2 + h(τ⋆δ1) < 1`. It holds because
     `τ⋆δ1 = 0.124 < δ2 = 0.13`.
   - **Receiver 3.** It sees i.i.d. `Bern(τ⋆δ2)` noise. Averaging over the ensemble, this noise
     is independent of `(G3, M3)`.
   - **Cost and inputs.** No cost or non-uniform input is hidden anywhere; the channel has no
     cost.
   - **Error criterion.** The ensemble-average error tends to 0 for every large `n`, so for
     each such `n` some code exists. This matches `∀ n ≥ N` with average error. The point
     itself lies in the closure via `R2 ↑ C2`.

   The final step cites Shannon's random-coding theorem for the `e`-codebook over `BSC(δ1)`.
   That is standard and acceptable.
5. **[proved]** *(Claim 3: the dual reduction.)* I recomputed all 18 coefficients by hand.
   - The coefficients of `S0, S1, S2, Sv0, Sv2` are exactly 0, since each equals `2α − w2 = 0`
     or `β + α − w1 = 0`.
   - The slack on `Sv1` is `(M−1)w2`. The slacks on `K0` and `Ks0` are `Mw2 − w1`. The slack
     on `L2` is `w2 − w1 > 0`. The slacks on `K2` and `L1` are `(M−1)w2`.

   For the right-hand side I checked each step:
   - **Han step:** `Σ pairwise − 2Γ = 2H(ABC) − H(AB) − H(BC) − H(CA) ≤ 0`.
   - **`J_i` step:** `I(V;Y|·) − I(V;U_jk|·) = I(V;Y|·,U_jk) − I(V;U_jk|·,Y)`.
   - **Symmetry:** `TCV = I(V2;V3|·) + I(V1;V2V3|·)`.
   - **Cloud absorption:** `I(WU;Y_j|Q) = I(X;Y_j|Q) − I(X;Y_j|QWU) ≤ C_j − I(X;Y_j|QWU)`.
   - **Constant:** `α(C1 + 2C2) = 1 + C1/(2C2)`.
   - **Algebra:** the rewrite of `Φ_M` used in Claim 4 is algebraically identical to the
     definition in Claim 3.
6. **[proved]** *(Claim 4: the three single-letter bounds.)*
   - **Common Y2 bound.** It uses the chord of the concave function `r ↦ h(r⋆δ2)` and the
     tangent at 0, with slope `L2`.
   - **Bound 1, step 1.** Data processing gives `−I(V1;V2V3) ≤ −I(V1;T3,B)`. Then
     `H(B|T3) ≥ H(A|T3,C) ≥ h(a) − I(V2;V3)`.
   - **Bound 1, step 2.** A 1-Lipschitz argument on the minimum letter probability gives
     `H(B|v1,t3) ≤ h(min(½, p+q̃))`. The `ψ̂` hypothesis is applied with
     `(p, q̃) ∈ [0,½]²`. Jensen's inequality uses concavity of `ψ̂` on `[0, ∞)`.
     `P(X3 ≠ C | T3 = t3) = t3` holds by the tower property. Concave increments are bounded by
     `ψ̂'(0+)·r2`.
   - **Bound 1, signs.** The coefficient of `H(Y1)` is `1/C1 − 1/(2C2) > 0`. The coefficient of
     `I(V2;V3)` is `1/C1 − 1/C2 ≤ 0`.
   - **Bounds 2A and 2B.**
     - The Lipschitz constant of `p ↦ h(p⋆δ1)` on `[0,1]` is `L1''`; it is applied conditionally
       on `(v2, v3)`.
     - The 2A identity was re-derived term by term.
     - For 2B, the minimum letter probability of `A⊕X3` is at least `|a − x3|`, since
       `1 − a − x3 − |a − x3| = 1 − 2max ≥ 0`.
     - The `E_T3`-terms combine exactly into `f(T3)`. `E[h(T3)] = H(X3|V3) ≤ h(x3)` and
       `β_j ≥ 0` give `F_env`.

   No cardinality bound is needed anywhere: Claims 3 and 4 hold for every finite alphabet.
7. **[proved]** *(Claim 1: useless-receiver reduction.)* Receiver 3's constraint (11), minus
   covering constraint (2) for `(U23, U31)`, forces the listed variables to 0. Both sum-rate
   telescoping identities check out: `Γ_U − I12,31 − I12,23 = I(U23;U31|U12)`, followed by
   two chain rules. The four inequalities obtained are exactly Marton's region with the
   common auxiliary `W̄ = (Q, W, U12)`. This settles the "not certified" converse item in the
   certificate docstring, on paper only (it is not formalized).
8. **[heuristic]** *(Claim 6: sup over the UM region of J = 11.)* This is consistent with my
   search (Part B below: the best value found is exactly 11.000), but it is not proved.

## Numerical re-check

The interval code is `code/wave2-nit/certify_um_disproof.py`; I read every helper.
- **`iv_h2`.** The lower bound is the minimum over the endpoints, which is valid by
  concavity. The upper bound is 1 if the interval straddles ½, and otherwise the maximum over
  the endpoints. It clips to `[0,1]` and handles 0 and 1 exactly.
- **`iv_star`.** Its monotone branch is guarded by `⊂ [0,½]`.
- **`iv_psi_hat`.** It uses monotonicity. The branch where `t0` is a non-dyadic interval is
  handled soundly.
- **Bisection loops.** Every one starts from the full domain and terminates by assertion
  failure rather than silently.
- **`F_env`.** It is bounded above by the minimum over the per-line interval upper bounds.

No `float()` narrowing enters any comparison: the floats are used only for printing and for
choosing the rational line intercepts, which are then re-certified. Re-run with
`.venv/bin/python` (mpmath 1.4.1): PASS in 3.9 s. Results: 4162 boxes for step 3a, 251
intervals for step 3b, 5 lines, 186 boxes for step 6 (78 by B1, 100 by B2A, 8 by B2B), with
maximum 2.0278642548 < 2.028.

The second script, `verify_proof_steps_randomly.py`, needs `scipy`, which is not in `.venv`.
It passes under system `python3` (scipy 1.17.1).

My independent script is `code/audit-2026-12-02/audit_um_outer_bound.py`. It is written from
the Lean text and shares no code with `wave2-nit/`. Run it with `python3`, seed 20261202,
about 45 s. Floats only.
- **Part A.** On 199 LP-feasible full UM laws (binary `W`, `U`, `V`; `X` 4-ary), I solved the
  Lean 18-variable LP. In every case `LP_opt ≤ 9 + E_{QWU}[Φ_M]`, with maximum slack
  −1.06e-3. This checks Claim 3 empirically.
- **Part B.** Hill-climbing directly on the UM LP value. Starts: the two corners, the
  "Marton / dirty-paper" scheme of Dead end 1 for `τ ∈ {.05,.1,.15,.2}`, a cloud variant, and
  random laws. **Best J found = 11.000000.** That is the time-sharing value; I found no UM
  point between 11 and 11.028, let alone above 11.040.
- **Part C.** L-BFGS maximization of `Φ_M` over `P(V1,V2,V3,X)` with alphabets up to 4×3×4.
  Starts were structured and random. The supremum found is 2.000000, for both M = 10 and
  M = 1, attained at the corners. For comparison, the Dead-end-1 Marton scheme gives `Φ`
  between 1.903 and 1.988 for `τ ∈ [0.05, 0.2]`.
- **Part D.** On a float grid, the `ψ̂` hypothesis has margin exactly `ε0`. The `η1` function
  peaks at 0.00133 (cap 0.002). The line slacks are ≥ 1.6e-3. The supremum of
  `min(B1, B2A, B2B)` is 2.02207 at `(a, x3) ≈ (0.394, 0.49)`. This is consistent with the
  certified 2.02786, which is larger because interval arithmetic overestimates.

What this does not establish: the floats are not a proof. The proof is the hand derivation
(items 4–7) plus the interval certificate.

## Literature check

- **PP's examples.** PP (IEEE Trans. Inf. Theory 64(4):2267–2297, Apr. 2018,
  doi:10.1109/TIT.2018.2798669; arXiv:1207.3146v6) uses a Hamming cost on `X1` in Example 1,
  which is the channel above with an extra input bit `X1` in `Y1`. Theorem 3 there excludes the
  coset triple when `h(δ2) + h(δ3) < 1 + h(δ1⋆τ)`. Example 2 (non-additive) uses per-user
  costs. The text explains that the cost is what stops `X1` from cancelling the interference.
  I found no remark there on a cost-free variant.
- **Other Padakandla papers.** arXiv:1502.04367 (Padakandla–Pradhan, non-additive channels)
  has an abstract that does not mention costs; I did not read its full text. The
  classical-quantum example in arXiv:2203.00110 (Padakandla et al.) is also costed: I grepped
  its text, which reads "`κ(x) = x1`". arXiv:2503.08755 turned up in searches but I did not
  read it.
- **Searches.** Queries for "cost-free" / "without cost" 3-user UM suboptimality found
  nothing.
- **Conclusion.** No prior cost-free example was found. The idea is natural, however: fold
  `X1` into `X3`, so receiver 3's rate requirement supplies the cost. A referee may view it as
  a modest corollary-level extension of PP. The novel and nontrivial part is the outer bound
  (Claims 3–5). PP's own converse for Theorem 3 works with the cost structure and a
  state-dependent point-to-point reduction.
- **Huang–Liu–Liu (arXiv:2608.19869).** It exists on arXiv. I did not verify it, and it is not
  needed here.

## Go / No-Go

- **(a) Lean `Solutions/BroadcastChannelThreeReceivers.lean`: GO, but it is a large
  project.** The mathematics is sound.
  - Suggested order: Claims 3–4 first. These are Shannon-inequality algebra on `UMAux` laws
    plus a binary-entropy finite certificate, which needs verified interval bounds on `log`
    in Lean.
  - Achievability needs a random *linear* code lemma (BSC-capacity achievability by random
    linear codes, plus syndrome decoding). Check `Known/` and `Bridge/` before writing one;
    the existing Bridge random-coding results are for i.i.d. codebooks.
  - Do not touch the frozen statement.
- **(b) IEEE Trans. IT manuscript: CONDITIONAL GO, as a short correspondence or technical
  note, not a full paper.** It needs:
  - a careful comparison with PP Thm. 3 and its proof, to show the cost-free outer bound is not
    a routine adaptation;
  - an analytic (rather than M = 10, interval-certified) characterization, if possible;
  - the usual fresh-context referee pass.

## Files

- Edited in place: `2026-12-01-gemini-4-neon-cost-free-coset-disproof.md`. Changes: status
  set to `community-reviewed`, a Verification section appended, and 3 corrections, each listed
  there.
- New: `code/audit-2026-12-02/audit_um_outer_bound.py`.
