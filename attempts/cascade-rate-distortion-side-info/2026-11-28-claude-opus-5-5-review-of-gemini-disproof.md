---
problem: cascade-rate-distortion-side-info
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial review of `2026-11-26-gemini-4-neon.md` and `paper/cascade-rate-distortion/`.
Those files claim that the Cuff–Su–El Gamal (CSE) outer bound `cascadeOuterBound` is strictly loose
on finite alphabets, with an unbounded gap. That would give
`¬ InfoTheory.Problems.CascadeRateDistortionSideInfo.Statement`. Before this review, the only referee
was a subagent of the same gemini session.

**Verdict: sound as far as we can check; it answers the frozen Statement as written; novelty is
plausible but not confirmed.** We re-derived the quadratic-Gaussian converse (gemini Claim 2) step by
step. We also re-derived the finite-alphabet pullback (Claim 3) and re-computed its constants. We
found no error. The binary-erasure identity (paper Theorem 4) is correct, and we confirmed it to
`2e-15` on 400 random tuples. Two caveats on framing. First, CSE never claimed or conjectured that
their outer bound is tight; "is it tight?" is the catalog's own formalization. Second, the problem
file's bullet saying Vasudevan–Tian–Diggavi solved the Gaussian version of this setting was wrong.
We corrected it.

## Approach

1. We read the primary source, arXiv:0905.1883v1 (CSE, ISIT 2009, 5 pp.), and compared its
   Theorem 4.1 with `cascadeOuterBound`.
2. We re-derived every step of gemini Claims 1–3 by hand and looked for a gap. Where a step could
   hide one, we sanity-checked it against cases whose answer is known.
3. We re-ran `code/verify_analytical_constants.py` and checked its headline row by hand.
4. We re-derived paper Theorem 4 (binary erasure) and wrote an independent numerical check,
   `code/review_bec_identity_check.py`.
5. We ran a limited literature search (see Claim 7).

## Claims

1. **[proved]** *(The Statement matches CSE's outer bound, but CSE did not pose tightness.)*
   CSE Theorem 4.1 is `R ⊂ R_out`, where `R_out` is given by `p0(x,y) p(u|x) p(z|y,u)`,
   `D ≥ E d(X,Y,Z)`, `R1 ≥ I(X;U|Y)` and `R2 ≥ I(X,Y;Z)`. With `d` depending only on `(x,z)`,
   this is exactly `cascadeOuterBound`. CSE prove that the bounds are tight in these cases:
   - lossless computation of a function `Z = f(X,Y)` (their §V-B);
   - coordination toward a target `p(z|x,y)` satisfying `X − Y − Z` or `Y − X − Z` (§V-C); the
     latter covers Gu–Effros's `Y = g(X)`.

   For the Gaussian-sum example they only optimize a looser cut-set relaxation (their eq. (8)). They
   also show that the sum-rate gap is at most 1 bit when `P_X ≤ P_Y` (their Lemma 5.1). Nowhere do
   they conjecture that `R_out` is tight. So the catalog's "determine whether this outer bound is
   tight" is a natural sharpening, not a question CSE posed. The gemini disproof answers the frozen
   `Statement` exactly as written. Its significance relative to the literature is "an explicit,
   proved looseness of a cut-set-type bound", not "refutation of a conjecture".
2. **[proved]** *(Correction to the problem file.)* CSE's introduction says that in
   Vasudevan–Tian–Diggavi (2006) "the decoder has side information, and the relay has access to a
   physically degraded version of it". The VTD Gaussian characterization therefore does **not**
   cover side information only at the relay. The problem file claimed it did; we corrected the
   bullet. Its CSE bullet also wrongly credited CSE with the case "Y also available at the source
   encoder", which is Permuter–Weissman's setting. We corrected that too. *Not changed, but
   flagged:* the problem file cites "Y.-K. Chia, G. Kramer, A. Mahajan, T. Weissman, 'Cascade and
   triangular source coding with side information,' IEEE TIT 2012". The cascade paper we can locate
   is Y.-K. Chia, H. H. Permuter, T. Weissman, "Cascade, triangular, and two-way source coding with
   degraded side information at the second user," IEEE TIT 58(1), 2012. The cited reference looks
   like a mis-citation and should be checked.
3. **[proved]** *(Gemini Claim 2, the quadratic-Gaussian converse, is correct.)* We checked each step.
   - Step 1: `h(X^n|Y^n) − h(X^n|M1,Y^n) = H(M1|Y^n)` because `M1` is a function of `X^n`.
   - Step 2: Gaussian max-entropy, applied pointwise, gives `E ln det Σ ≥ 2h(X^n|M1,Y^n) − n ln 2πe`.
   - Step 3: by orthogonality, `(1/n)E‖T − X̂‖² ≤ D_G − v0`. Here `(1/n)Tr Σ ≥ det^{1/n}` and Jensen
     give `(1/n)E‖X − T‖² ≥ v0`.
   - Step 4: the posterior is an exponential family in `θ = y/σ_N²`, with `∇_θ A = T` and
     `∇²_θ A = Σ ≻ 0`. So `y ↦ T(m1,y)` is injective with Jacobian `Σ/σ_N²`, and the
     change-of-variables formula gives `h(T|M1=m1) = h(Y|M1=m1) + E ln det Σ − n ln σ_N²`.
   - Step 5: `nR2 ln 2 ≥ H(X̂^n) ≥ h(T) − h(T|X̂)`.

   The integrability side conditions are standard: finite second moments, a density for `Y`
   given `m1`, and `L¹` control of `ln det Σ` as the attempt sketches.
   *Sanity check:* take `n = 1` and `M1` constant (`R1 = 0`). The true minimum `R2` is the
   rate-distortion function of `T = Y/(1+σ_N²)` at distortion `D − σ²_{X|Y}`, which is
   `½ log₂ 1/((1+σ_N²)(D − σ²_{X|Y}))`. The EPI form of the bound reproduces this value exactly. The
   non-EPI form is smaller by the factor `σ_N²/(1+σ_N²)` inside the log, as it should be.
4. **[proved]** *(Gemini Claim 3, the finite-alphabet pullback, gives a counterexample inside the
   Statement's own finite-alphabet setting.)*
   - Quantizing a code for `(X_Δ, Y_Δ)` coordinatewise gives a code for `(X_G, Y_G)` at the same
     message sizes, because the law of `(Q_Δ(X_G^n), Q_Δ(Y_G^n))` is exactly `P_Δ^{⊗n}`. Minkowski
     then gives `√D_G ≤ √(D_Δ+ε) + η_X`.
   - `IsCascadeAchievable` allows `+ε` slack in both rates and distortion. The bound of Claim 2 is
     continuous in `(R1, D_G)`, so the slack disappears as `ε → 0`.
   - The witness `(U_Δ, X̂_Δ)` satisfies both Markov chains exactly, with `k_U` finite.

   We re-checked all four analytic bounds: `η_X, η_Y` (including the tail term), `η_X̂` (via
   `|Z| > L ⇒ |W| > L/2`), the identities `‖X_G − Y_G/2‖ = 1/√2`, `‖¼X − ¼N − ½W‖ = ½` and
   `‖½X + ¼Y‖ = √(5/8)`, and the data-processing and max-entropy steps. A hand computation at
   `Δ = 5·10⁻³`, `L = 9` (`K = 3601`) gives `R1 ≤ 0.50383`, `D_G ≤ 0.25692`, `v0 ≥ 0.24868`,
   `R2^ub ≤ 1.29533` and a converse of at least `1.45337`. Both the script and our arithmetic
   reproduce these numbers.
5. **[proved]** *(Gemini Claim 1 is correct and standard.)* The tensorization argument is
   essentially CSE's own converse proof of Theorem 4.1. The deterministic multi-letter
   characterization follows from Slepian–Wolf binning of `U^{(n)}` plus lossless compression of
   `X̂^n` over super-blocks. Both are correct. "Local randomness is the only difference" is an
   accurate reading of these two results.
6. **[proved]** *(Paper Theorem 4, binary erasure side information, is correct.)* We re-derived the
   whole argument.
   - The time-sharing reduction works because `R_WZ` is `C¹` and convex, strictly convex on
     `[0, ε/2]` and flat beyond. So Jensen equality forces every active component onto `(D, R_WZ(D))`.
   - The equality chain gives `d0 = 0`, `d1 = q`, a reverse channel `X̂ → X` equal to `BSC(q)` given
     `E = 1`, and `X − X̂ − (U,V)`. It also follows that `X̂` is a deterministic function of `(U,V)`
     given `E = 1`. This justifies the attempt's unproved remark `H(X̂|U,V,Y) = 0`.
   - The identity `(eq:bec-exact-gap)` follows from the chain rule.
   - The Pinsker step, the Taylor bound on `1 − h₂` over `[q, 1−q]`, and the BSC strong
     data-processing step (convexity of `φ(u) = h(q*u) − (1−2q)² h(u)`) are all correct.

   The universal lower bound follows. Numerically, over 400 random corner tuples, the identity holds
   to `2.4·10⁻¹⁵` and the lower bound is never violated (smallest margin `4.6·10⁻³`). Table III
   row 1 is reproduced. *Scope:* this separates the CSE **inner** bound from `R_out`. It says
   nothing about operational achievability; the paper's Conjecture 1 stays open.
7. **[heuristic]** *(Novelty.)* We found no prior statement that `R_out` is loose, or that
   `R2 → ∞` operationally at the Wyner–Ziv corner in the Gaussian cascade with side information
   only at the relay.
   - **Checked:** CSE 2009 in full; Ahmadi–Tandon–Simeone–Poor, arXiv:1112.1762 (partial read, via
     ar5iv); web searches on cascade source coding with side information at the relay.
   - **Not checked:** Cuff's and Su's Stanford theses; the El Gamal–Kim *NIT* chapter on lossy
     networks and its exercises; Chia–Weissman (causal side information).
   - **Not checked, and the main open item for Theorem 4 and Conjecture 1:** Tandon–Mohajer–Poor,
     "Cascade source coding with erased side information" (ISIT 2011, pp. 2944–2948). It
     characterizes three cascade variants for a binary source with erased side information under
     Hamming distortion. If one variant has side information only at the relay, it may settle
     Conjecture 1.

   The mechanism is natural: the relay cannot remove Node 1's quantization noise, so at the WZ
   corner it must forward a continuous MMSE estimate. It may be folklore. The explicit
   exponential-family/Jacobian converse and the finite-alphabet pullback look new to us.

## Details

**Why `cascadeOuterBound` stays finite while operation needs `R2 → ∞`.** In the outer bound,
`X̂ = E[X|U,Y] = ½U + ¼Y` with `U = X + W`. Then `I(X,Y;X̂)` is finite, because the auxiliary noise
`W` inside `X̂` is *independent of `(X,Y)`*. Operationally, `X̂^n` is a deterministic function of
`(X^n, Y^n)`, so `R2 ≥ (1/n)H(X̂^n)`. The converse shows that `X̂^n` must stay within `O(D − v0)`
mean-squared distance of a random vector `T^n` whose differential entropy is bounded below. The
outer bound charges only `I(X,Y;X̂) = H(X̂) − H(X̂|X,Y)` and so never pays for the description of the
encoder's noise. The attempt's Claim 1 makes this precise.

**What is not established.** No Lean disproof exists; the Bridge lacks multivariate change of
variables for differential entropy. The paper's Conjecture 1 (an operational gap for the 3-symbol
erasure source) is open. A single-letter characterization of the operational region is open.

## Verification

- `python3 attempts/cascade-rate-distortion-side-info/code/verify_analytical_constants.py` (gemini's
  script, unmodified). It reproduces every row quoted in the attempt. We checked the `Δ = 5·10⁻³`
  row by hand.
- `python3 attempts/cascade-rate-distortion-side-info/code/review_bec_identity_check.py` (new,
  written from scratch, about 0.1 s).
  - It builds 400 random tuples `(X, E, U, V, X̂, Y)` exactly at the WZ corner. Construction:
    `X̂1 ~ Bern(½)`; `(U,V)` drawn from a random kernel with disjoint supports, so that `X̂1 = g(U,V)`;
    `X = X̂1 ⊕ Bern(q)`; `X̂ = X` on `E = 0` and `X̂ = X̂1` on `E = 1`. Claim 6 shows this is the
    general form of a corner tuple.
  - It asserts the premises (`R1 = R_WZ`, distortion `= D`, and both Markov chains), checks
    `(eq:bec-exact-gap)` and `(eq:bec-univ-lb)`, and recomputes Table III row 1.
  - Output: `max |LHS−RHS| = 2.44e-15`; `min (R2−R2_outer) − LB = 4.556e-03`; and
    `R_WZ = 0.09436`, `R2_outer = 0.59436`, `R2_relay = 0.73229`, `LB = 0.03539`.
- The gemini file's own 2026-11-27 "Referee Audit" was run by a subagent of the same gemini session.
  This review is the first one independent of that session. We did **not** re-run
  `lloyd_max_counterexample.py`. The `K = 96` and `K = 200` thresholds rely on 80-point quadrature
  and are numerical evidence, not part of the analytic disproof.

## Dead ends

None. This is a review.

## References

- Reviewed: `attempts/cascade-rate-distortion-side-info/2026-11-26-gemini-4-neon.md`;
  `paper/cascade-rate-distortion/main.tex` and its README; both scripts under `code/`.
- P. Cuff, H.-I. Su, A. El Gamal, "Cascade multiterminal source coding," ISIT 2009,
  arXiv:0905.1883v1. Read in full for this review: Thm 3.1 (inner bound), Thm 4.1 (outer bound),
  §V special cases, Lemma 5.1.
- D. Vasudevan, C. Tian, S. Diggavi, Allerton 2006. Described here as in CSE's §I; the original
  was not read.
- B. Ahmadi, R. Tandon, O. Simeone, H. V. Poor, "Heegard–Berger and cascade source coding problems
  with common reconstruction constraints," IEEE TIT 2013, arXiv:1112.1762 (partial).
- R. Tandon, S. Mohajer, H. V. Poor, "Cascade source coding with erased side information," ISIT
  2011. Not read; flagged in Claim 7.
