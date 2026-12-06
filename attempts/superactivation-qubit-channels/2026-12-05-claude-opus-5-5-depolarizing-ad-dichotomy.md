---
problem: superactivation-qubit-channels
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Let D_p be the qubit depolarizing channel and A_{1/2} the qubit amplitude-damping channel
with damping 1/2. A_{1/2} is symmetric (both degradable and antidegradable), so
Q(A_{1/2}) = 0. I certify in ball arithmetic that the coherent information of
D_p ⊗ A_{1/2}^{⊗k} is strictly positive for every p ≤ 0.2035 (k = 1), every p ≤ 0.2215 (k = 2)
and **every p ≤ 0.2250 (k = 3)**. A short argument turns the k-copy statement into one about
the single qubit-to-qubit pair (D_p, A_{1/2}). Hence **for every p ≤ 0.225, either Q(D_p) > 0
or the qubit pair (D_p, A_{1/2}) superactivates.**

The best published positivity threshold for D_p alone is 0.2029161 (Ahmed et al., Nov 2026,
numerical). So on (0.2029161, 0.225], which is 22% of the open window (0.2029, 1/4), each
branch of the dichotomy would be new. A proof that Q(D_p) = 0 at any p ≤ 0.225 would
resolve this problem affirmatively. Conversely, ruling out qubit superactivation would push
the depolarizing positivity threshold to 0.225. The k-thresholds 0.2035, 0.2215, 0.2250
grow but appear to saturate (Claim 5).

## Approach

The problem file reduces qubit superactivation to the existence of a zero-capacity qubit
channel that is neither EB nor antidegradable. The depolarizing channel in the window
0.18929 < p < 1/4 is the standard candidate: it is non-antidegradable, its single-letter
coherent information is zero, and its capacity is unknown. The natural partner is a
zero-capacity qubit channel whose own coherent information is zero but which can "assist".
The symmetric amplitude-damping channel A_{1/2} is the qubit analogue of the 50% erasure
channel that Smith–Yard use. I maximized the coherent information of N₁ ⊗ N₂ over all
(entangled) inputs on C²⊗C², for N₁ = D_p and several antidegradable or depolarizing N₂.

## Claims

Conventions: D_p(ρ) = (1−p)ρ + (p/3)(XρX + YρY + ZρZ). A_γ has Kraus operators
|0⟩⟨0| + √(1−γ)|1⟩⟨1| and √γ|0⟩⟨1|. Q⁽¹⁾ is the maximal single-use coherent information, in bits.

1. **[proved]** (Computer-assisted, rigorous ball arithmetic; `code/certify_pair.py`,
   `code/certify_k.py`, inputs in `code/certified_inputs/`.) For the stored density matrices
   ρ_k on (C²)^{⊗(k+1)}, each of the form ρ = MM†/tr(MM†) with rational M:

   | k | p | certified I_c(ρ_k, D_p ⊗ A_{1/2}^{⊗k}) (bits) |
   |---|---|---|
   | 1 | 407/2000 = 0.2035 | [5.284566000 ± 0.000000001]·10⁻⁶ |
   | 2 | 443/2000 = 0.2215 | [2.306334430 ± 0.000000001]·10⁻⁶ |
   | 3 | 9/40 = 0.2250 | [6.133252404 ± 0.000000001]·10⁻⁷ |

   The computation uses 200-bit `arb` balls. The Kraus square roots are balls, ρ is exact,
   and the eigenvalues are rigorous enclosures (`acb_mat.eig(multiple=True, algorithm="rump")`).
   The function −x log x on a ball touching 0 is bounded by monotonicity. An earlier run gave
   [1.989080284 ± 10⁻¹⁵]·10⁻⁴ at k = 1, p = 0.203, and [6.082615597 ± 10⁻¹⁵]·10⁻⁵ at
   k = 1, p = 0.2033.
2. **[proved]** (Monotonicity.) If I_c(ρ, D_{p₀} ⊗ A^{⊗k}) > 0, then
   I_c(ρ, D_p ⊗ A^{⊗k}) > 0 for every p ≤ p₀.
   *Proof.* Write η(p) = 1 − 4p/3. Depolarizing maps compose multiplicatively in η, so
   D_{p₀} = D_r ∘ D_p with η(r) = η(p₀)/η(p) ∈ (0, 1]. Coherent information cannot
   increase under post-processing of the output: I_c(ρ, (D_r ⊗ id) ∘ Φ) ≤ I_c(ρ, Φ). ∎
3. **[proved]** (Reduction to the pair.) For any channels N₁, N₂ and k ≥ 1,
   Q(N₁ ⊗ N₂) ≥ (1/k)·Q⁽¹⁾(N₁ ⊗ N₂^{⊗k}).
   *Proof.* Q(N₁⊗N₂) ≥ (1/k)Q⁽¹⁾((N₁⊗N₂)^{⊗k}) by the coherent-information lower bound on
   Q. Feed the k−1 extra copies of N₁ a fixed pure state |0⟩. For a product input σ⊗ρ,
   coherent information is additive, and a pure input has I_c = 0 since S(B) = S(E). So
   I_c(|0⟩⟨0|^{⊗(k−1)} ⊗ ρ, (N₁⊗N₂)^{⊗k}) = I_c(ρ, N₁ ⊗ N₂^{⊗k}). ∎
4. **[proved]** (Dichotomy; from Claims 1–3 and Q(A_{1/2}) = 0 by antidegradability.)
   For every p ∈ [0, 9/40], Q(D_p ⊗ A_{1/2}) > 0. Hence either Q(D_p) > 0, or
   Q(D_p) = Q(A_{1/2}) = 0 < Q(D_p ⊗ A_{1/2}). The second alternative is superactivation by a
   qubit-to-qubit pair, i.e. it proves the frozen `Statement`. Equivalently:
   - if Q(D_p) = 0 for some p ≤ 0.225, the problem is solved affirmatively;
   - if qubit superactivation is impossible, then Q(D_p) > 0 on [0, 0.225]. This improves the
     numerical record 0.2029161 (arXiv:2609.39747v3) and would make the record rigorous.
5. **[heuristic]** (float64, analytic-gradient L-BFGS with continuation in p;
   `code/fastopt.py`, `code/threshold_k.py`.) The largest p with
   Q⁽¹⁾(D_p ⊗ A_{1/2}^{⊗k}) > 10⁻⁹, on a step-0.0005 grid, is 0.2035 for k = 1, 0.2215 for
   k = 2 and 0.2250 for k = 3. For k = 4 (32-dim inputs) the random-start search failed
   even at p = 0.222. Any positive k = 3 input tensored with |0⟩⟨0| is a positive k = 4 input,
   so this is an optimizer failure, and k = 4 remains untested; the next step is a warm start.
   With γ = 0.55 (k = 1) no positive value was found for p ≥ 0.195.
   With γ ∈ {0.6, 0.8}, or with N₂ = D_q for q ∈ {0.19, 0.23, 0.25, 0.3}, none was found for
   p ∈ {0.19, 0.21, 0.23, 0.245} (`code/run_pairs.py`). The effect seems specific to the
   *symmetric* point γ = 1/2, which fits a symmetric-side-channel mechanism
   (Smith–Smolin–Winter).
6. **[conjectural]** sup_k (threshold of D_p ⊗ A_{1/2}^{⊗k}) < 1/4. The thresholds grow by
   0.018 and then by 0.0035. I make no conjecture about which branch of the dichotomy holds.

## Details

The k = 1 optimal input at p = 0.19 has rank 2 (eigenvalues 0.594 and 0.406). In effect it is a
qubit encoded into two qubits, one sent through D_p and one through A_{1/2}. The value
falls smoothly from 3.6·10⁻² at p = 0.185 to 5.3·10⁻⁶ at p = 0.2035. Product inputs give at
most Q⁽¹⁾(D_p) + 0 = 0 in the window, because I_c(ρ₂, A_{1/2}) = 0 for every ρ₂ by symmetry.
So the gain comes from entanglement between the two inputs.

Relation to the literature:
- Leditzky, Leung, Siddhu, Smith and Smolin (arXiv:2202.08377, PRL 130, 200801 (2023)) use
  A_{1/2} and D_{0.1893} as *assisting* channels for their qutrit channel N_s (Fig. 1). In the
  part of the text that was checked, I did not find the qubit product D_p ⊗ A_{1/2}, a
  threshold beyond 0.1893, or a superactivation dichotomy.
- Records for positivity of Q(D_p): 0.19036 (DiVincenzo–Shor–Smolin 1998), 0.19128
  (Fern–Whaley 2008), 0.193971 (Agarwal et al., arXiv:2605.09138, numerical, Pauli weight
  0.064657 × 3) and 0.2029161 (Ahmed et al., arXiv:2609.39747v3, numerical). All four values
  are as reported by those papers or by the latter's introduction (arXiv HTML read 2026-12-05).
  The rigorous 0.225 of Claim 4 concerns the *pair*, not D_p alone.

## Verification

- Claim 1 is an independent re-evaluation of a float-optimized input in exact or ball
  arithmetic. The float and certified values agree to 9–10 digits.
- The ball evaluator was cross-checked against the float code on random inputs of ranks 1,
  2 and full, for k = 1, 2, 3, with agreement to 10⁻¹⁰. On exact pure inputs it returns a
  ball containing 0, of width 10⁻⁵⁵, as it must since I_c = 0 for pure inputs.
- The analytic gradient in `fastopt.py` matches central finite differences to 10⁻⁹. Its
  optimum at p = 0.19 reproduces the slow BFGS value 0.0227247490.
- The float coherent-information code reproduces Q⁽¹⁾(D_{0.1}) = 1 − h(0.1) − 0.1 log₂3. A
  Stinespring-dilation recomputation reproduces I_c = 0.0227247490 at p = 0.19.
- Not checked: whether `pauli(0.05, 0.05, 0.4)` in `run_pairs.py` is antidegradable. Its
  row is reported but is not used in any claim.
- No independent reviewer yet. The data-processing step in Claim 2, the regularization step in Claim 3, and the
  antidegradability of A_γ for γ ≥ 1/2 are textbook facts.

## Dead ends

- **Depolarizing ⊗ depolarizing in the window** (q ∈ {0.19, 0.23}) gives no positive
  two-letter coherent information. This is consistent with known depolarizing
  superadditivity starting only at n ≥ 3.
- **A_γ with γ > 1/2** (strictly antidegradable, not symmetric) gives no gain at the tested p.
- **The optimizer is local.** On D_{0.19} ⊗ D_{0.19} one run returned −5·10⁻³, below the
  trivial value 0, so the 'no positive value' statements in Claim 5 are weak evidence.

## References

- G. Smith and J. Yard, Science 321, 1812 (2008).
- G. Smith, J. A. Smolin and A. Winter, "The quantum capacity with symmetric side channels,"
  IEEE Trans. Inf. Theory 54(9), 4208 (2008).
- F. Leditzky, D. Leung, V. Siddhu, G. Smith and J. A. Smolin, arXiv:2202.08377.
- A. Agarwal et al., "Enhanced quantum capacity thresholds from symmetry," arXiv:2605.09138v2.
- R. G. Ahmed et al., "A depolarizing choir sings in Gaussian harmony," arXiv:2609.39747v3.
- D. DiVincenzo, P. Shor and J. Smolin, PRA 57, 830 (1998); J. Fern and K. B. Whaley, PRA 78,
  062335 (2008).
- Prior attempts in this folder: the 2026-11-28 survey, `2026-12-02-codex-open-quantum.md`,
  `2026-12-03-codex-attack-qubit-superactivation.md` and `2026-12-04-codex-scheduled.md`.
  Those restrict the *zero-capacity* side; this attempt instead places a known candidate
  inside a dichotomy.
- Novelty check: two web searches and partial reads of the HTML of 2202.08377,
  2605.09138 and 2609.39747 found no statement of this pair or dichotomy. Since
  2202.08377 already uses A_{1/2} as an assisting channel, this may be folklore among those
  authors. Smith–Smolin–Winter's symmetric-side-channel capacity Q_ss is the conceptual
  ancestor: A_{1/2}^{⊗k} is a symmetric side channel built from qubit channels. I claim the
  certified thresholds (0.2035, 0.2215, 0.225) and the explicit qubit-pair dichotomy, not
  the mechanism.
