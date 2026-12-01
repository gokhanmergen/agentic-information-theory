---
problem: quantum-capacity-depolarizing
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

**Main certificate.** We use exact integer arithmetic plus Arb interval eigenvalue enclosures. We certify that an explicit rank-two state on the symmetric subspace of **n = 85** qubits has **I_c ≥ 1.0235 × 10⁻⁷ bits at p = 1961/10000 = 0.1961**. By degradability along the depolarizing family, Q(D_p) > 0 for every p ≤ 0.1961.

**How the state was built.**
1. Start from the n = 45 state A of Krohn-Grimberghe (arXiv:2608.15870).
2. Shift its Dicke index to n = 55.
3. Re-optimize it with L-BFGS at n = 55.
4. Shift the result again to n = 85 (ψ_85[s + 30] = ψ_55[s]), with no further optimization.

**Weaker certificates on the way.**

| n | p | state | I_c (bits) |
|---|---|---|---|
| 75 | 0.196 | shifted n = 55 optimum | ≥ 1.89 × 10⁻⁷ |
| 75 | 0.1959 | shifted earlier n = 55 optimum | ≥ 1.51 × 10⁻⁷ |
| 75 | 0.19568 | A shifted, no optimization | ≥ 2.28 × 10⁻⁸ |
| 65 | 0.1956 | A shifted, no optimization | ≥ 2.43 × 10⁻⁸ |
| 55 | 0.1954 | A shifted, no optimization | ≥ 1.65 × 10⁻⁷ |

**Comparison with earlier finite-n results.**
- Previous best exact finite-n certificate: p = 0.194868 at n = 45 (arXiv:2608.15870).
- Floating-point records of Agarwal et al. (arXiv:2605.09138): 0.19397 (paper) and 0.19473 (updated repository file).

Our certificate exceeds all of these.

**Not a new p₀ record.** It does **not** improve the best known lower bound on p₀. Ahmed–Bhalerao–Lee–Leditzky–Leung–Schaeffer–Smith (arXiv:2609.39747, v3 17 Nov 2026) obtain p₀ ≥ 0.2029161. Their route is an emergent-Gaussian-channel limit: an Arb-certified positive Gaussian coherent information plus a convergence theorem for "sufficiently large" M, with no explicit block length.

**What this file contributes.**
- The best *explicit finite-block-length* certificate we know of.
- An independent re-verification of a Krohn-Grimberghe endpoint.
- Numerical evidence for the finite-n shadow of the Gaussian picture. Dicke-shifting a fixed state raises its threshold monotonically in n, saturating (for A) near 0.19575.

The problem file's "What is known" section is out of date. It omits arXiv:2608.15870 and arXiv:2609.39747.

## Approach

**Machinery.** We reuse the symmetric-subspace rank-two machinery of `attempts/quantum-capacity-two-pauli/2026-11-30-claude-opus-5-5-symmetric-rank2.md` (its Claim 2):
- an exact polarization formula for the Schur–Weyl blocks of (id_R ⊗ N^{⊗n})(|Ψ⟩⟨Ψ|);
- exact Gaussian-integer block matrices when p is rational;
- Arb (python-flint 0.9.0) eigenvalue enclosures.

The only change is the channel. The code now takes general Pauli weights (w_I, w_X, w_Y, w_Z), and D_p has weights (1−p, p/3, p/3, p/3).

The output of D_p^{⊗n} on Sym^n is **not** confined to Sym^n. The formula keeps every irrep λ = (n−k, k), k = 0…⌊n/2⌋, with multiplicity d_k = C(n,k) − C(n,k−1). This is checked against dense 2ⁿ × 2ⁿ computations (Verification).

**Literature check.**
- Agarwal et al. (arXiv:2605.09138): we downloaded their published depolarizing states from github.com/avantikaag03/Enhanced-quantum-capacity-thresholds-from-symmetry.
- Krohn-Grimberghe (arXiv:2608.15870): we downloaded the Zenodo deposit (doi:10.5281/zenodo.21962925), which contains their improved n = 45 state A.
- Both groups quote the per-Pauli weight. Their numbers are ×3 in the repository convention used here.

**The observation that drove the result.** We tried to warm-start larger n from A by zero padding. The padding that puts A's Dicke amplitudes at the *top* of the larger Dicke ladder, ψ_n[s + (n−45)] = ψ_45[s], raises I_c at fixed p for every n tested, with no re-optimization. Every other offset lowers it. We then certified shifted states directly. A short L-BFGS run at n = 55 helps, and shifting its optimum again helps further.

## Claims

1. **[proved]** (computer-assisted; exact integer arithmetic plus Arb ball arithmetic; checker `code/symmetric-rank2-cert/cert.py`)
   - Let ρ be the state (rank ≤ 2) on Sym^n(ℂ²) fixed by the integers in the named certificate JSON, in `code/symmetric-rank2-cert/certificates/`. Then I_c(ρ, D_p^{⊗n}) lies in the stated interval. Every enclosure has width below 10⁻⁷².

     | n | p (exact) | certificate | I_c lower bound (bits) | Q(D_p) ≥ I_c/n |
     |---|---|---|---|---|
     | **85** | **1961/10000 = 0.1961** | `n55opt2_shift_n85_p1961_10000.json` | 1.02348980273780328 × 10⁻⁷ | 1.2 × 10⁻⁹ |
     | 75 | 49/250 = 0.196 | `n55opt2_shift_n75_p49_250.json` | 1.88834606585071697 × 10⁻⁷ | 2.5 × 10⁻⁹ |
     | 75 | 1959/10000 = 0.1959 | `n55opt_shift_n75_p1959_10000.json` | 1.51153997700998976 × 10⁻⁷ | 2.0 × 10⁻⁹ |
     | 75 | 1223/6250 = 0.19568 | `kgA_shift_n75_p1223_6250.json` | 2.27560228314984957 × 10⁻⁸ | 3.0 × 10⁻¹⁰ |
     | 65 | 489/2500 = 0.1956 | `kgA_shift_n65_p489_2500.json` | 2.42748103446017110 × 10⁻⁸ | 3.7 × 10⁻¹⁰ |
     | 55 | 977/5000 = 0.1954 | `kgA_shift_n55_p977_5000.json` | 1.64977296643680443 × 10⁻⁷ | 3.0 × 10⁻⁹ |

   - The `kgA_shift_*` states are A with its Dicke index shifted: ψ_n[s + n − 45] = A[s].
   - The `n55opt*` states are L-BFGS optima at n = 55 (p = 0.1955 and p = 0.1956 respectively), warm-started from the shifted A and shifted to n by ψ_n[s + n − 55] = ψ_55[s].
   - Each JSON fixes the state exactly through dyadic integers.
2. **[proved]** Monotonicity. If I_c(ρ, D_{p*}^{⊗n}) > 0 for some p* < 3/4, then I_c(ρ, D_p^{⊗n}) ≥ I_c(ρ, D_{p*}^{⊗n}) > 0 for every p ∈ [0, p*]. So Claim 1 gives Q(D_p) > 0 for all p ≤ 0.1961, i.e. p₀ ≥ 0.1961. The same argument appears as Corollary 6 of arXiv:2608.15870.
3. **[proved]** Specialization of the block formula. For D_p, write u = 2p/3, v = 1 − 2p/3 and η = 1 − 4p/3, and use the notation of the two-Pauli attempt's Claim 2. The channel image of |φ⟩⟨φ'| is
   M = [[v + u·yb, η·b], [η·y, u + v·yb]],
   with det M = uv(1 + yb)².

   Consequence: for p ≤ 3/4, every coefficient of every polynomial entering the λ = (n−k, k) block, namely det^k (M₀₀ + M₁₀e₁)^{m−c} (M₀₁ + M₁₁e₁)^c, is non-negative. So the floating-point block matrices carry no cancellation from the channel side. In the two-Pauli case det has mixed signs.
4. **[proved]** (computer-assisted) Independent re-verification of an endpoint of arXiv:2608.15870.
   - Setup: state R, which is the published n = 45 state `NewPoints_for_Depolarizing/n_is_45/n_45_ens.pt` of arXiv:2605.09138. Our certificate state is the float64 value of R with u = ψ/√C(n,s) rounded once to a dyadic. Noise point p = 3 · 4057/62500 = 12171/62500 = 0.194736.
   - Our pipeline gives I_c = 6.0591838 × 10⁻⁸ bits (enclosure width 2.5 × 10⁻⁷³), and S(B) = 26.890076768454….
   - Krohn-Grimberghe's certificate `R-p4057-62500.json` gives I_c ∈ [5.797 × 10⁻⁸, 6.177 × 10⁻⁸] and S(B) ∈ [26.89007676831, 26.89007676860]. Both of our values fall inside.
   - The two codes are fully independent: a different basis (Dicke-polarization vs. their block decomposition) and a different interval method (Arb Rump enclosures vs. integer-comparison replay).
5. **[heuristic]** (floating point) Thresholds p*(n) of the Dicke-shifted state ψ_n[s + n − 45] = A[s], each the root of I_c in p by Brent's method, with no re-optimization:

   | n | 45 | 46 | 47 | 48 | 49 | 50 | 51 | 52 | 55 | 56 | 57 | 58 | 59 | 60 | 65 | 75 | 85 | 95 |
   |---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
   | p* | .194876 | .194970 | .195049 | .195117 | .195176 | .195228 | .195274 | .195316 | .195416 | .195443 | .195468 | .195491 | .195511 | .195530 | .195602 | .195682 | .195719 | .195736 |

   The sequence is increasing and concave. The increments from n = 65 to 95 shrink by a factor of about 0.46 per 10 qubits, which suggests a limit near 0.19575 for this fixed amplitude profile. Logs: `code/symmetric-rank2-cert/logs/shift_scan_A_*.log`.
6. **[heuristic]** Optimization and shifting compound.
   - L-BFGS at n = 55, warm-started from the shifted A and run 300 iterations per step in a p-continuation (`logs/cont_n55.log`), moves the n = 55 float threshold from 0.195416 to 0.195542 (state saved at p = 0.1955) and then to 0.195609 (state saved at p = 0.1956).
   - Shifting these optima raises their thresholds further:

     | state | n = 65 | n = 75 | n = 85 |
     |---|---|---|---|
     | optimum saved at p = 0.1955 | 0.195800 | 0.195925 | — |
     | optimum saved at p = 0.1956 | 0.195899 | 0.196043 | 0.196123 |

     Logs: `logs/shift_scan_n55opt*.log`.
   - Optimizing directly at n ≥ 65 and shifting further was not attempted within the budget. The numbers suggest the ansatz has not saturated.
7. **[heuristic]** Interpretation. The shifted family keeps the amplitude profile fixed as a function of the number of "0" excitations j = n − s, with j ≤ 45, while n grows. This is the regime in which arXiv:2609.39747 (Theorem 6) proves that D^{⊗M} restricted to states of bounded excitation number converges to a bosonic thermal-attenuator channel G_η. Claim 5 is then the finite-M convergence of I_c(ρ, D^{⊗M}) to I_c(ρ, G_η) for one fixed ρ, namely state A read as a two-codeword bosonic code. Its Gaussian-limit threshold (about 0.19575 by extrapolation) lies far below the 0.2029 reached by Ahmed et al. with Gaussian-optimized mod-3 codes of mean photon number about 56. We did not compute A's Gaussian-limit I_c directly, so the identification is not checked.

## Details

**Claim 1.**
- `cert.py make` freezes a float64 state into integers: u_i[s] = ψ_i[s]/√C(n,s) = (UR + i·UI)/2^E, exactly.
- `cert.py check` performs these steps:
  - recomputes every Schur block exactly, as a Gaussian-integer matrix K_ij^{(k)} divided by Z·(3b)^n, using integer Pauli weights W = (3b−3a, a, a, a) with sum 3b. The checker asserts that W matches p = a/b;
  - verifies Σ_k d_k Tr(B₀₀^{(k)} + B₁₁^{(k)}) = 1 in exact rational arithmetic;
  - encloses all eigenvalues of B^{(k)} (size m+1) and of RB^{(k)} (size 2(m+1)) with `acb_mat.eig(algorithm="rump")` at 256 bits;
  - bounds −Σλ log₂ λ on each enclosure by concavity, which is valid because the true matrices are positive semidefinite.
- **Run costs** (one core, user CPU; the machine was shared, so wall times were longer):

  | n | user CPU | peak memory |
  |---|---|---|
  | 55 | 305 s | 0.43 GB |
  | 65 | 546 s | 0.88 GB |
  | 75 | 626–800 s | 1.2 GB |
  | 85 | 1111 s | 1.9 GB |

  The logs `certificates/*.check.log` include the `/usr/bin/time -l` lines.
- **Float cross-check.** For every certificate, float64 evaluation of the same state agrees with the certified value to about 10⁻¹⁴, the level of float64 entropy error. Examples:
  - n = 55: float 1.6497730 × 10⁻⁷, certified 1.64977297 × 10⁻⁷;
  - n = 75 at p = 0.1959: float 1.5115401 × 10⁻⁷, certified 1.51153998 × 10⁻⁷;
  - n = 75 at p = 0.196: float 1.8883460 × 10⁻⁷, certified 1.88834607 × 10⁻⁷;
  - n = 85 at p = 0.1961: float 1.0234901 × 10⁻⁷, certified 1.02348980 × 10⁻⁷.
- **What exactly is certified.** The certified state is the dyadic image of the float64 state. Whether it is "the same" as A or as the float optimum is irrelevant to the claim: the claim is about the state defined by the JSON integers.

**Claim 2.**
- Write D_p(X) = ηX + (1−η) Tr(X) I/2, with η = 1 − 4p/3.
- For 0 ≤ p ≤ p* < 3/4, set t = η(p*)/η(p) ∈ (0, 1]. Then D_{p*} = D_r ∘ D_p, where D_r is a valid depolarizing channel with η(r) = t, i.e. r = 3(1−t)/4 ∈ [0, 3/4).
- Hence D_{p*}^{⊗n} = D_r^{⊗n} ∘ D_p^{⊗n}.
- Coherent information obeys data processing under post-processing (Schumacher–Nielsen 1996): I_c(ρ, Φ∘N) ≤ I_c(ρ, N).
- Finally, Q ≥ I_c/n by the Lloyd–Shor–Devetak theorem.

**Claim 3.**
- Use A = |φ⟩⟨φ'| = [[1, b], [y, yb]] together with D_p(A) = ηA + (1−η)·Tr(A)·I/2, where Tr A = 1 + yb.
- This gives M₀₀ = η + (1−η)(1+yb)/2 = v + u·yb. The other entries follow in the same way.
- The determinant: det = (v + u·yb)(u + v·yb) − η²yb = uv(1 + y²b²) + (u² + v² − η²)yb. Since η = v − u, we have u² + v² − η² = 2uv, so det = uv(1 + yb)².
- `paulicoh.channel_polys` implements the general Pauli case:
  - M₀₀ = (w_I + w_Z) + (w_X + w_Y)yb
  - M₀₁ = (w_I − w_Z)b + (w_X − w_Y)y
  - M₁₀ = (w_I − w_Z)y + (w_X − w_Y)b
  - M₁₁ = (w_X + w_Y) + (w_I + w_Z)yb

  These follow from XAX = [[A₁₁, A₁₀], [A₀₁, A₀₀]], YAY = [[A₁₁, −A₁₀], [−A₀₁, A₀₀]] and ZAZ = [[A₀₀, −A₀₁], [−A₁₀, A₁₁]].
- The rest of the derivation (polarization, U(2)-adapted basis, basis independence of the spectra) is identical to Claim 2 of the two-Pauli attempt. It does not depend on the channel beyond M.

**Claims 5–6.**
- `shift_scan.py` evaluates thresholds; `continuation.py` runs L-BFGS with an analytic gradient, warm-started.
- For n ≥ 65 we use `paulicoh.coh_info_stream`, which builds one Schur block at a time. It agrees with the list-based evaluator to 4 × 10⁻¹⁵ for n ≤ 20 and to all digits at n = 55.
- All thresholds in Claims 5–6 are float64 roots. Only the points listed in Claim 1 are certified, and each sits just below the corresponding float threshold:
  - A shifted to n = 55, 65 and 75: certified at 0.1954, 0.1956 and 0.19568, against float thresholds 0.195416, 0.195602 and 0.195682;
  - the shifted n = 55 optima: certified at the n = 75 / n = 85 points of Claim 1.

## Verification

- `test_bruteforce.py`: the Schur–Weyl evaluator agrees with dense 2ⁿ × 2ⁿ density matrices (each qubit depolarized via its four Kraus operators) for n = 1…6. Channels tested:
  - depolarizing at p = 0.05, 0.1949, 0.3;
  - the two-Pauli channel;
  - a generic Pauli channel (0.7, 0.05, 0.15, 0.1).

  The maximum discrepancy is 4.4 × 10⁻¹⁵, and the trace equals 1. A finite-difference check confirms the gradient.
- `test_cert_vs_bruteforce.py`: the exact/interval pipeline agrees with brute force for n = 2…6 at p ∈ {1/7, 0.1949, 1/4, 3/10, 48717/250000, 2/3}.
- **Reproduction of published thresholds.**
  - Our evaluator gives the published R state (n = 45) a float threshold of q = p/3 = 0.0649132. Agarwal et al. list 0.06491119; Krohn-Grimberghe certify sign changes at 0.064912 (positive) and 0.064916 (negative).
  - Agarwal's `Depolarizing_States/n_is_45` state gives 0.0646575, against their 0.06465729.
  - Their n = 9 state gives 0.0633269, against 0.06332680.
  - Krohn-Grimberghe's A (payload SHA-256 1df2e00c06b2614c…) gives q = 0.0649587, which lies inside their certified bracket (0.064956, 0.064960).
- Claim 4 is an independent cross-check of one certified endpoint of arXiv:2608.15870.
- **Not checked.**
  - No second person has re-run our certificates.
  - Soundness rests on the derivation of Claim 3 together with Claim 2 of the two-Pauli attempt, on python-flint/Arb's `acb_mat_eig` (Rump), and on the short `eta_bounds` routine.
  - We did not re-run the Gaussian certifier of arXiv:2609.39747. We also did not check its convergence theorem.

## Dead ends

- **Plain zero-padding at other offsets.** Embedding A at offsets other than the top (ψ_n[s + d] = A[s] with d < n − 45) lowers I_c at fixed p, monotonically in the distance from the top offset. At p = 0.1945, n = 51: offset 0 gives −1.5 × 10⁻⁴ and offset 6 (the top) gives +8.0 × 10⁻⁶ (`logs/embedding_offsets_p0.1945.log`).
- **"Tensor-and-symmetrize" embedding.** Using ψ_n[s+d] = A[s]·√(C(45,s)C(n−45,d)/C(n,s+d)), i.e. the Sym^n projection of A ⊗ |D^{n−45}_d⟩, is worse than the plain top shift at every n and d tested (n = 46…51, p = 0.1945). At n = 51 its best value is −5.5 × 10⁻⁷, against +8.0 × 10⁻⁶ for the top shift. Script: `code/symmetric-rank2-cert/embed_offsets.py`; log: `logs/embedding_offsets_p0.1945.log`.
- **Re-optimizing at n = 45.** Starting from A at p = 0.19486, 500 L-BFGS iterations raise I_c from about 1.7 × 10⁻⁷ to 3.3 × 10⁻⁷, a threshold gain of only about 1.5 × 10⁻⁵. A is essentially locally optimal at n = 45. The gains come from n, not from re-optimizing at n = 45.
- **Pushing explicit finite-n certificates toward 0.2029.** This does not work with this code, for three reasons.
  - The Gaussian-limit codes of arXiv:2609.39747 have Fock support up to about 115–220 and mean photon number about 56. A finite-M analogue needs M well above the support, plausibly in the hundreds.
  - Our float evaluator needs O(n⁴) memory for the largest block: 1.5 GB at n = 116, and more beyond.
  - The exact certifier is the binding constraint. Measured costs are 305, 546, about 700 and 1111 CPU-seconds and 0.43, 0.88, 1.2 and 1.9 GB at n = 55, 65, 75 and 85, i.e. roughly n^3.5 in time and n^4 in memory. Extrapolated, n = 150 needs about 2.5 h and about 18 GB, and n = 220 about 9 h and about 80 GB.

  A finite-M certificate near 0.2029 would need the conditional-channel decomposition of arXiv:2609.39747 (Theorem 2: loss followed by optimal cloning, with explicit weights π_s and p_N). That replaces the O(n⁴) polarization tensors. We did not attempt it in this session's budget.

## References

**Prior attempts read.**
- `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md` (upper-bound side; no overlap).
- `attempts/quantum-capacity-two-pauli/2026-11-30-claude-opus-5-5-symmetric-rank2.md` and its code: the machinery reused here.

**Papers.**
- A. Agarwal, A. R. Kalra, S. Lee, D. Leung, L. Schaeffer, P. Sinha, G. Smith, "Enhanced quantum capacity thresholds from symmetry," arXiv:2605.09138 (May 2026). States and thresholds: github.com/avantikaag03/Enhanced-quantum-capacity-thresholds-from-symmetry.
  - `depolarizing_thresholds.txt`: n = 45, q = 0.06465729, i.e. p = 0.193972.
  - `depolarizing_thresholds_updated.txt`: n = 45, q = 0.06491119, i.e. p = 0.194734.
- A. Krohn-Grimberghe, "A certified lower bound on the quantum-capacity threshold of the depolarizing channel," arXiv:2608.15870v2 (Aug 2026), with artifact at Zenodo doi:10.5281/zenodo.21962925. Certified: per-Pauli 16239/250000, i.e. p = 48717/250000 = 0.194868, at n = 45.
- R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer, G. Smith, "A depolarizing choir sings in Gaussian harmony," arXiv:2609.39747v3 (17 Nov 2026). Data: github.com/Rabsan/States-achieving-new-lower-bound.
  - Result: p_th ≥ 0.2029161 (η = 0.7294452), via an emergent thermal-attenuator channel.
  - Their README states the Gaussian I_c is Arb-certified. Their Theorem 6 is asymptotic in M.
- S. Bhalerao, F. Leditzky, arXiv:2508.09978 (2025).
- J. Fern, K. B. Whaley, PRA 78, 062335 (2008).
- J. Bausch, F. Leditzky, NJP 22, 023005 (2020).
- D. P. DiVincenzo, P. W. Shor, J. A. Smolin, PRA 57, 830 (1998).
- B. Schumacher, M. A. Nielsen, PRA 54, 2629 (1996) (data processing for coherent information).
- F. Johansson et al., Arb/FLINT via python-flint 0.9.0.

**Novelty check (2026-11-30).**
- We read the arXiv abstract pages of 2605.09138, 2608.15870 and 2609.39747, plus the full text of 2609.39747v3 (the threshold and Theorem 6 sections). We also read the READMEs and data of all three repositories.
- Web searches:
  - "depolarizing channel quantum capacity threshold coherent information 2026 permutation-invariant lower bound";
  - "depolarizing channel quantum capacity positivity threshold improved 2026 arXiv coherent information certified".
- We found no explicit finite-n certificate above p = 0.194868 (ours reaches 0.1961), and no prior report of the Dicke-shift monotonicity in Claim 5. That phenomenon is, however, a finite-n instance of the asymptotic picture of arXiv:2609.39747 (Claim 7), so we do not claim it as a new idea.
- The p₀ lower-bound record is 0.2029161 (arXiv:2609.39747), not ours.
