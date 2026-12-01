---
problem: quantum-capacity-two-pauli
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

The current lower-bound record for the positivity threshold, from Agarwal et al. (arXiv:2605.09138, May 2026), is **p = 0.236135**. It is a floating-point result. We move it to **p = 0.2389** and certify that point exactly. The input is a rank-two state supported on the symmetric subspace of n = 36 qubits, and its coherent information is certified to be at least **5.60515 × 10⁻⁶ bits** at the exact rational **p = 2389/10000**, so Q(N_{0.2389}) > 0. The gain over the record is +0.00277 in p. The certificate uses exact integer arithmetic plus rigorous interval bounds on eigenvalues. Two further certificates use the same method: n = 33 at p = 23803/100000, and n = 30 at p = 23707/100000. The n = 30 one shows that more optimization at the published block length already passes the record.

We also prove that for 0 < q < p < 1/2 no channel turns N_q into N_p. So the shortcut "positive at p implies positive for all smaller noise", which works for the depolarizing channel, is not available here by degradation. Our certificates establish Q(N_p) > 0 **at the certified points only**.

**Note on the problem file.** The statement in `problems/quantum-capacity-two-pauli.md` that concatenated/degenerate codes push p_0 "slightly higher, above 0.2272" is outdated. Numerical work had already reached 0.236135 (arXiv:2605.09138).

## Approach

**Parametrization.** The repo channel is N_p(ρ) = (1−p)ρ + (p/2)(XρX + ZρZ). Bhalerao–Leditzky (arXiv:2508.09978, Sec. 5.1.1) use the same p. Agarwal et al. (arXiv:2605.09138) use Pauli weights (1−2q, q, 0, q), so **p = 2q**. Their reported q = 0.1180672806619063 at n = 30, taken from `two_pauli_thresholds.txt` in their repository, is **p = 0.2361345613** here. The hashing threshold, the root of 1 − h(p) − p, is p₁ = 0.2270921952. Fern–Whaley (2008) gave q = 0.11398, i.e. p ≈ 0.22796.

**Method.** We follow arXiv:2605.09138: optimize the coherent information over rank-two inputs ρ = |ψ₀⟩⟨ψ₀| + |ψ₁⟩⟨ψ₁| with ψᵢ ∈ Sym^n(ℂ²). We implemented this independently. The main differences are below.

1. **Polarization formula.** We compute the Schur–Weyl blocks of N_p^{⊗n}(|ψᵢ⟩⟨ψⱼ|) directly in the Dicke basis with an exact polarization formula (Claim 2). Agarwal et al. instead expand in a basis of n+1 product states, which needs the ill-conditioned basis change they discuss. In our formula every coefficient is an integer polynomial when p is rational, and that is what makes an exact certificate possible.
2. **Optimizer.** We use L-BFGS with an analytic gradient. We warm-start from the authors' published n = 30 state, embedded into larger n by zero padding, and step p upward while re-optimizing at each step.
3. **Certificate.** We freeze the floating-point optimum to an exact dyadic-rational state, take p rational, and compute every block exactly with Python integers. We then enclose all eigenvalues rigorously with Arb ball arithmetic (python-flint 0.9.0, Rump's method) and bound −Σλ log₂λ on the enclosures.

## Claims

1. **[proved]** (computer-assisted; exact integer arithmetic plus Arb ball arithmetic)
   - **n = 36 (headline).** Let p = 2389/10000 = 0.2389. Let ρ be the rank-two state on Sym^36(ℂ²) fixed by the integers in `code/symmetric-rank2/certificates/n36_p2389_10000.json`. Then
     I_c(ρ, N_p^{⊗36}) ≥ 5.60515252083652306740 × 10⁻⁶ bits, with enclosure width 1.9 × 10⁻⁷³.
     By the LSD theorem, Q(N_{0.2389}) ≥ I_c/36 ≥ 1.557 × 10⁻⁷ > 0.
   - **n = 33.** Same statement at p = 23803/100000 = 0.23803, using `certificates/n33_p23803_100000.json`:
     I_c ≥ 2.98984221467898842296 × 10⁻⁶ bits.
   - **n = 30.** Same statement at p = 23707/100000 = 0.23707, using `certificates/n30_p23707_100000.json`:
     I_c ≥ 2.34326877887076753 × 10⁻⁶ bits.
   - All three points exceed the previous record p = 0.236135 (arXiv:2605.09138, n = 30, floating point).
2. **[proved]** Exact block formula. For ψᵢ ∈ Sym^n(ℂ²) with Dicke coefficients ψᵢ[s], let m = n − 2k and d_k = C(n,k) − C(n,k−1). The λ = (n−k, k) Schur–Weyl block of (id_R ⊗ N_p^{⊗n})(|Ψ⟩⟨Ψ|), where |Ψ⟩ = Σᵢ |i⟩|ψᵢ⟩, has R-blocks
   B_ij^{(k)}[r,c] = √(C(m,c)/C(m,r)) · Σ_{s,t} (ψᵢ[s] ψ̄ⱼ[t] / √(C(n,s)C(n,t))) · [e₁^r y^s b^t] det(M)^k (α+γe₁)^{m−c} (β+δe₁)^c,
   with multiplicity d_k. The polynomials are:
   - α = (1−p/2) + (p/2)yb
   - γ = (1−3p/2)y + (p/2)b
   - β = (1−3p/2)b + (p/2)y
   - δ = (p/2) + (1−p/2)yb
   - det(M) = c₁(1 + y²b²) − c₂(y² + b²) + c₃yb, where c₁ = (p/2)(1−p/2), c₂ = (p/2)(1−3p/2), c₃ = 2p(1−p).

   Hence I_c = Σ_k d_k [H(B₀₀^{(k)} + B₁₁^{(k)}) − H((B_ij^{(k)})_{ij})], where H(X) = −Tr X log₂ X.
3. **[proved]** No degradation along the family. For 0 < q < p < 1/2 there is no CPTP map Φ with N_p = Φ ∘ N_q. In particular, monotonicity of Q(N_p) in p, and positivity below a certified point, do **not** follow from degradation. A certified point p* gives Q(N_{p*}) > 0, not p₀ > p*.
4. **[heuristic]** Numerical positivity thresholds for the optimized states in floating point. Each value is the root of I_c(p) for the best state found, so it is a lower bound on what this ansatz can reach, not an optimum.
   - n = 9: 0.229317. This reproduces arXiv:2605.09138's 2 × 0.1146584 = 0.229317.
   - n = 30: 0.237078. The previous best at n = 30 was 0.236135.
   - n = 33: 0.238047.
   - n = 36: 0.238954, from a run of about 35 minutes.

   The values rise by about 0.001 for every 3 qubits and have not levelled off. Larger n, and better optimization at each n, would very likely push further. We did not run n > 36 because of the compute budget. The optimization is non-convex: at each n we used a few warm starts and one p-continuation.
5. **[heuristic]** The certified states have positive coherent information at every point of 20-point floating-point grids:
   - n = 33 state on [0.200, 0.238] (`logs/scan_n33.log`): from +7.2 × 10⁻³ at p = 0.200 to +3.6 × 10⁻⁴ at p = 0.236;
   - n = 36 state on [0.200, 0.2389] (`logs/scan_n36.log`): from +4.4 × 10⁻³ down to +5.6 × 10⁻⁶.

   This is floating point on a finite grid and is not a proof of positivity on the interval. The interval [0, p₁) is covered rigorously by the hashing bound.

## Details

**Claim 2 (derivation).**
- **Irreducible blocks.** By Schur–Weyl duality, (ℂ²)^{⊗n} ≅ ⊕_k V_k ⊗ S_k with dim S_k = d_k, and every M^{⊗n}, for any 2×2 matrix M, acts as ⊕_k q_k(M) ⊗ 1. Here q_k(M) = det(M)^k Sym^m(M), the polynomial GL(2) irreducible representation, written in an orthonormal U(2)-adapted basis of V_k ≅ Sym^m(ℂ²).
- **Product inputs.** For product vectors, N^{⊗n}((|φ⟩⟨φ'|)^{⊗n}) = N(|φ⟩⟨φ'|)^{⊗n} = M^{⊗n}. Since N^{⊗n} commutes with permutations, every N^{⊗n}(X) with X ∈ End(Sym^n) lies in the commutant ⊕_k End(V_k) ⊗ 1.
- **Polarization.** Write φ = (1, y) and φ̄' = (1, b). Expanding |φ⟩^{⊗n} = Σ_s √C(n,s) y^s |D_s⟩ and matching coefficients of y^s b^t identifies the linear map X ↦ (block k of N^{⊗n}(X)) on |D_s⟩⟨D_t|. This works because the products (|φ⟩⟨φ'|)^{⊗n} span End(Sym^n), and both sides are polynomial identities in (y, b).
- **Matrix elements.** Identify |D^m_c⟩ with √C(m,c) e₀^{m−c} e₁^c. Then Sym^m(M) acts by substitution e₀ ↦ αe₀ + γe₁, e₁ ↦ βe₀ + δe₁. This gives ⟨D_r|Sym^m(M)|D_c⟩ = √(C(m,c)/C(m,r)) [e₁^r] (α+γe₁)^{m−c}(β+δe₁)^c.
- **Channel entries.** With A = |φ⟩⟨φ'|, the entries M₀₀ = (1−p/2)A₀₀ + (p/2)A₁₁ and M₀₁ = (1−3p/2)A₀₁ + (p/2)A₁₀ (and symmetrically for M₁₀, M₁₁) give α, β, γ, δ above, and det(M) follows.
- **Entropies.** The reference block structure gives ρ_RB. Then S(B) = S(Σᵢ (…)ᵢᵢ), S(RB) = S(E) because the global state is pure, and I_c = S(B) − S(RB). The multiplicity d_k multiplies each block entropy.
- **Basis independence.** The Dicke-basis matrix of Sym^m(M) and the true block of M^{⊗n} on V_k differ by one fixed unitary intertwiner W_k. W_k is independent of M, unique up to a phase by Schur's lemma, and unitary because both bases are orthonormal and U(2) acts unitarily in both. The same W_k acts on all four R-blocks, so the spectra of B^{(k)} and RB^{(k)}, and hence the entropies, are unchanged.
- **Coefficient signs.** For p ≤ 2/3 all coefficients of α, β, γ, δ are non-negative. det has mixed signs.

**Claim 1 (certificate).**
- **Exact state and rational p.** Write p = a/b. Then 2b·α, 2b·β, 2b·γ, 2b·δ and (2b)²·det have integer coefficients. The state is uᵢ[s] = ψᵢ[s]/√C(n,s) = (URᵢ[s] + i·UIᵢ[s])/2^E with integer UR, UI. These are the exact binary values of the float optimum, so the certified state is defined by integers and nothing is rounded.
- **Exact blocks.** Set K_ij^{(k)}[r,c] = Σ_{s,t} Uᵢ[s] Ū_j[t] · coeff(integer polynomial), a Gaussian integer computed exactly. Then B_ij^{(k)} = D_m^{−1} K_ij^{(k)} D_m / (Z·(2b)^n), with D_m = diag(√C(m,r)) and Z = Σ_{i,s} C(n,s)|Uᵢ[s]|².
- **Trace check.** The checker verifies in exact rational arithmetic that Σ_k d_k Tr(B₀₀^{(k)} + B₁₁^{(k)}) = 1.
- **Eigenvalue enclosures.** Entries are turned into Arb balls at 256 bits, which only enter through √C(m,r). All eigenvalues of each B^{(k)} (size m+1) and each RB^{(k)} (size 2(m+1)) are enclosed rigorously with `acb_mat.eig(algorithm="rump")`, with the multiple-eigenvalue variant as fallback. The imaginary parts are checked to be negligible.
- **Entropy bounds.** On each enclosure intersected with [0, 1], η(x) = −x log₂ x is bounded by concavity: the minimum is at an endpoint, and the maximum is at an endpoint or at 1/e. Clipping at 0 is valid because the true matrices are positive semidefinite.
- **Result.** I_c ≥ Σ_k d_k (η_lo(B^{(k)}) − η_hi(RB^{(k)})).
- **Run cost.** The n = 36 check takes 43 s on one core and 0.26 GB of memory. The n = 33 check takes 33 s.

**Claim 3 (proof).**
- **Twirling.** Suppose N_p = Φ ∘ N_q. Twirl over the Pauli group: Φ_tw(σ) = ¼ Σ_P PΦ(PσP)P. Both N_q and N_p commute with Pauli conjugation, so Φ_tw ∘ N_q(ρ) = ¼ Σ_P PΦ(N_q(PρP))P = ¼ Σ_P P N_p(PρP) P = N_p(ρ).
- **Φ_tw is a Pauli channel.** Φ_tw is CPTP and Pauli-covariant. For a Pauli Q, covariance gives PΦ_tw(Q)P = Φ_tw(PQP) = ±Φ_tw(Q), with the commutation sign of P and Q. The only operators with that sign pattern for all P are multiples of Q, so Φ_tw(Q) = λ_Q Q. A CPTP map that is diagonal in the Pauli basis is a Pauli channel with weights w_I, w_X, w_Y, w_Z ≥ 0.
- **Required eigenvalues.** The Pauli eigenvalues of N_q are λ_X = λ_Z = 1−q and λ_Y = 1−2q. So Φ_tw must have λ_X = λ_Z = a := (1−p)/(1−q) and λ_Y = c := (1−2p)/(1−2q). Its Y weight is w_Y = (1 − λ_X + λ_Y − λ_Z)/4 = (1 + c − 2a)/4.
- **Contradiction.** Multiply 1 + c − 2a by (1−q)(1−2q) > 0:
  2(1−q)(1−p−q) − 2(1−p)(1−2q) = 2[(1 − p − 2q + pq + q²) − (1 − 2q − p + 2pq)] = 2q(q − p) < 0.
  So w_Y < 0, a contradiction. ∎
- **Scope.** The claim covers post-processing (degradation) only. Allowing pre-processing as well (N_p = Φ ∘ N_q ∘ Ψ) is **not** covered by this proof. We checked one instance by hand, a Clifford relabelling X → Y before N_q: the required post-processing then has an eigenvalue (1−p)/(1−2q) > 1, so it is invalid. That is not a general argument. Fixed-input monotonicity of I_c in p, or monotonicity of Q, might still hold for other reasons. We have no proof either way.

**Claims 4–5.** Floating-point optimization with `continuation.py`, logs in `code/symmetric-rank2/logs/`. The formula and code were cross-checked three ways (see Verification).

## Verification

- `test_bruteforce.py`: the floating-point Schur–Weyl evaluation agrees with explicit 2^n × 2^n density matrices for n = 1…6 at p ∈ {0.1, 0.23, 0.3} and random rank-two symmetric inputs, to 4 × 10⁻¹⁵. A finite-difference check confirms the gradient.
- `test_cert_vs_bruteforce.py`: the exact/interval pipeline `cert.py` agrees with brute force for n = 2…6 at rational p, including p = 23803/100000 at n = 6.
- **Reproduction of published numbers.** Evaluating the authors' published states (repository avantikaag03/Enhanced-quantum-capacity-thresholds-from-symmetry, `Two_Pauli_States/`) with our code gives:
  - n = 9: root at p = 0.229317, matching 2 × 0.11465844.
  - n = 30: I_c changes sign at p ≈ 0.23613, matching 2 × 0.1180673.

  Their code is independent of ours: a different basis and PyTorch.
- **Float vs exact agreement.** The certified values agree with the floating-point evaluation of the same states to all printed digits: 5.605153 × 10⁻⁶ at n = 36 and 2.989842 × 10⁻⁶ at n = 33.
- **Not independently checked.**
  - No second person has rerun the certificate.
  - Soundness rests on our derivation in Claim 2, on python-flint/Arb's interval eigenvalue routine, and on the short `eta_bounds` routine.
  - A dependency-free verifier using integer-only comparisons, in the style of arXiv:2608.15870 for the depolarizing channel, would strengthen this.

## Dead ends

- **Random initial states.** L-BFGS from Gaussian random ψ collapses to (near-)pure inputs, where I_c = 0 exactly because S(B) = S(E) for pure inputs. That point is a trivial attractor above the ansatz's threshold. Both random starts at n = 30, p = 0.2362 ended at |I_c| < 10⁻¹³. At n = 9, p = 0.2293, one of three random starts reached the known optimum and two ended at |I_c| < 10⁻¹⁴. So the problem grows with n.
- **Bhalerao–Leditzky product mixtures as starting points.** Non-orthogonal product mixtures ½(φ₁^{⊗n} + φ₂^{⊗n}), plus noise, optimized inside the full rank-two symmetric ansatz, reach the known optimum at n = 9 but stay at I_c ≤ 0 for n ≥ 30:
  - n = 30, p = 0.2362: −2.5 × 10⁻⁶ and −5 × 10⁻¹³;
  - n = 33, p = 0.2355: −2.0 × 10⁻⁶;
  - n = 36, p = 0.2365: −1.5 × 10⁻⁶ and −7 × 10⁻⁷.

  Every success came from warm-starting at the published n = 30 state of arXiv:2605.09138, so the landscape is strongly multimodal. Bhalerao–Leditzky report that pure product-mixture codes peak at n = 24.
- **Monotonicity through degradation.** This route is impossible (Claim 3), so certifying all p ≤ p* would need either a fine grid with a continuity bound or a different argument. For a fixed state, the Alicki–Fannes–Winter bound with d_R = 2 gives |ΔI_c| ≤ 2ε + (1+ε)h(ε/(1+ε)) with ε ≤ n|Δp|. With margins around 10⁻⁵ this needs |Δp| ~ 10⁻⁸, which is far too many grid points near p*. We did not pursue it.
- **Upper bounds.** The secondary target, an upper bound strictly below 1/3, was not attempted. The earlier attempt `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md` (Claim 3) already records that complete-observable shadowing stops at 1/3 for this channel.

## References

- Prior attempts in `attempts/quantum-capacity-two-pauli/`: none before this one. Related: `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`.
- **Previous record.** A. Agarwal, A. R. Kalra, S. Lee, D. Leung, L. Schaeffer, P. Sinha, G. Smith, "Enhanced quantum capacity thresholds from symmetry," arXiv:2605.09138 (May 2026). Code and states: github.com/avantikaag03/Enhanced-quantum-capacity-thresholds-from-symmetry. Record value from `two_pauli_thresholds.txt`: q = 0.1180672806619063 at n = 30.
- S. Bhalerao, F. Leditzky, "Improving quantum communication rates with permutation-invariant codes," arXiv:2508.09978 (2025).
- A. Agarwal, A. Bu, A. R. Kalra, D. Leung, L. Schaeffer, G. Smith, "On error thresholds for Pauli channels," arXiv:2603.04357 (2026).
- A. Krohn-Grimberghe, "A certified lower bound on the quantum-capacity threshold of the depolarizing channel," arXiv:2608.15870 (2026). This is the analogous exact certificate for the depolarizing channel; it does not treat the two-Pauli channel.
- J. Fern, K. B. Whaley, Phys. Rev. A 78, 062335 (2008).
- D. P. DiVincenzo, P. W. Shor, J. A. Smolin, Phys. Rev. A 57, 830 (1998). G. Smith, J. A. Smolin, PRL 98, 030501 (2007).
- R. Alicki, M. Fannes, J. Phys. A 37, L55 (2004). A. Winter, CMP 347, 291 (2016) (continuity of conditional entropy).
- Fredrik Johansson et al., Arb / FLINT (via python-flint 0.9.0), `acb_mat_eig_simple_rump`.

**Novelty check.**
- Web searches (Nov 30 2026): "two-Pauli channel quantum capacity threshold", "2-Pauli … permutation-invariant 2026", and "two-Pauli/2-Pauli certified coherent information exact arithmetic".
- We read the abstracts and threshold sections of arXiv:2605.09138, 2508.09978, 2603.04357 and 2608.15870.
- We found no two-Pauli threshold above q = 0.118067 (p = 0.236135) and no exact-arithmetic two-Pauli certificate.
- Work after our search date, or not indexed, may exist.
