---
problem: quantum-capacity-two-pauli
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

We certify **Q(N_p) > 0 at p = 0.246** for the two-Pauli channel N_p = (1−p)ρ + (p/2)(XρX + ZρZ). The previous certified point was p = 0.2389 (`2026-11-30-claude-opus-5-5-symmetric-rank2.md`, unrefereed). The new certificate uses exact integer arithmetic plus Arb eigenvalue enclosures. It gives **I_c ≥ 2.2345 × 10⁻⁶ bits** for an explicit rank-two state on **n = 85** qubits at the exact rational **p = 123/500**.

Further certificates:
- n = 66 at p = 0.2432;
- n = 45 at p = 0.2409. This point was re-certified, after a frame change, by the independent checker of the 2026-11-30 attempt.

**What drives it.** We rotate the problem by the Clifford C = exp(−iπ/4 X), which maps Y ↦ Z. In the rotated frame the 2026-11-30 record state turns out to be a mod-3 rotation-symmetric bosonic code sitting near one pole of the collective spin. Zero-padding it in that frame moves it toward the Holstein–Primakoff (bosonic) limit, and its threshold then rises monotonically with n:

| n | 36 | 45 | 54 | 60 | 66 | 75 |
|---|---|---|---|---|---|---|
| float threshold | 0.23895 | 0.24093 | 0.24218 | 0.24279 | 0.24328 | 0.24386 |

One L-BFGS run at n = 60, padded to n = 85, gives the headline certificate.

**The bosonic limit.** At the Y pole the two-Pauli channel becomes a phase-insensitive Gaussian *amplifier-type* channel, Amp_{(1−p)/(1−2p)} ∘ Loss_{1−p}. This identification is a sketch plus numerics (Claim 3). In that limit:
- infinite-energy Gaussian codes have I_c > 0 up to p = 0.24149;
- optimized rank-two codes still have I_c > 0 at p = 0.253, and a rank-three code at p = 0.256 (float).

That is still below the curvature-criterion ceiling p_curv = 0.259635 of `hypotheses/coherent-information-rank2-curvature-criterion.md`. Kill-Switch Test 1 therefore did **not** fire for this channel.

## Approach

1. **Frame change.** Q is invariant under a fixed local unitary, so we work with N'_p := C N_p C†. Its Pauli weights are (1−p, p/2, p/2, 0): no Z errors.
2. **Bosonic limit (Claim 3).** Near the |0…0⟩ pole of Sym^n, N'_p^{⊗n} acts on states with few excitations like a single-mode Gaussian channel. That channel is phase-insensitive because λ_X = λ_Y. Its power gain is λ_X²/λ_Z = (1−p)²/(1−2p) > 1.
3. **Reading the record state.** In this frame the 2026-11-30 n = 36 record state has Dicke weight only on s ≢ 2 (mod 3) and is concentrated at s ≲ 25 (Claim 4). It is a finite-n shadow of a bosonic rotation code of the kind used by Ahmed et al. (arXiv:2609.39747) for the depolarizing channel.
4. **Padding and certification.** Zero-padding ψ_n[s] = ψ_36[s] keeps the bosonic code fixed while n → ∞. We certify the padded states with the exact Schur–Weyl block formula and Arb (`cert_pauli.py`).

## Claims

1. **[proved]** (computer-assisted: exact integers plus Arb ball arithmetic; Clifford invariance of I_c.) Let ρ be the rank-two Sym^n state fixed by the integers in the named JSON (rotated frame). Its I_c through N'_p^{⊗n} lies in the stated interval. Every enclosure has width below 10⁻⁷².

   | n | p (exact) | certificate (`code/claude-curvature/certificates/`) | I_c lower bound (bits) |
   |---|---|---|---|
   | **85** | **123/500 = 0.246** | `fin60_pad85_p123_500.json` | 2.23455496198957732 × 10⁻⁶ |
   | 66 | 304/1250 = 0.2432 | `n36rec_rot_pad66_p304_1250.json` | 7.47640711334398211 × 10⁻⁶ |
   | 45 | 2409/10000 = 0.2409 | `n36rec_rot_pad45_p2409_10000.json` | 3.49211245671304672 × 10⁻⁶ |
   | 45 | 2409/10000 (original X,Z frame, independent checker) | `xcheck_origframe_n45_p2409_10000.json` | 3.49211245671316777 × 10⁻⁶ |

   - Since N'_p = C N_p C†, we have I_c(C^{†⊗n}ρC^{⊗n}, N_p^{⊗n}) = I_c(ρ, N'^{⊗n}_p).
   - Hence Q(N_{0.246}) ≥ 2.23 × 10⁻⁶/85 = 2.6 × 10⁻⁸ > 0, and Q(N_{0.2432}) ≥ 7.47 × 10⁻⁶/66 = 1.1 × 10⁻⁷.
   - **The n = 85 state.** It is a 1500-iteration L-BFGS optimum at n = 60 and p = 0.2435, warm-started from the padded record state. It was then zero-padded to n = 85 (ψ_85[s] = ψ_60[s] for s ≤ 60), with no optimization at n = 85.
   - As in the 2026-11-30 attempt (its Claim 3), no degradation argument transfers positivity to smaller p. **The claim is positivity at the listed points only, not p₀ ≥ 0.246.** Lower points are covered by the n = 45 certificate (p = 0.2409), the 2026-11-30 certificates, and hashing (p < 0.22709).
2. **[proved]** Frame-change identities.
   - C = exp(−iπ/4 X) gives C X C† = X, C Y C† = Z and C Z C† = −Y. So C N_p(C†·C) C† has Pauli weights (1−p, p/2, p/2, 0).
   - On Sym^n, C^{⊗n} = exp(−i(π/2)J_x), with J_x tridiagonal in the Dicke basis.
3. **[sketch]** for the coherent-state computation, **[heuristic]** for the convergence of I_c: the bosonic limit.
   - **Setting.** Fix a code with Fock support ≤ M, embedded as ψ_n[s] = c[s] (s = number of |1⟩s). Let n → ∞.
   - **Two-Pauli, Y pole (rotated frame).** I_c(c, N'^{⊗n}_p) → I_c(c, Φ_p) with Φ_p = Amp_g ∘ Loss_τ, τ = 1−p, g = (1−p)/(1−2p).
   - **Depolarizing.** The analogous limit is the thermal attenuator with transmissivity η = 1−4p/3 and vacuum output mean (1−η)/(2η). Equivalently τ = 2η²/(1+η) and g = (1+η)/(2η).
   - **Two-Pauli, X or Z pole.** The limit is phase-sensitive. This is not used here.
4. **[heuristic]** (observation) Rotated into the Y-pole frame, the certified n = 36 state of the 2026-11-30 attempt is a mod-3 code. Of its squared norm, codeword 0 carries 0.544 on s ≡ 1 and 0.036 on s ≡ 0 (mod 3); codeword 1 carries 0.367 on s ≡ 0 and 0.053 on s ≡ 1. The weight on s ≡ 2 (mod 3) is 1.4 × 10⁻¹¹ and 3.4 × 10⁻¹⁰, so the mod-3 structure is essentially exact. The weight at s > 27 is 5.2 × 10⁻⁴ and 1.1 × 10⁻⁴ (`rotate.py`, printout in Details).
5. **[heuristic]** (float) Thresholds of fixed states.
   - **Padded record state.** Thresholds as in the Summary table, n = 45…75 (`logs/pad_scan_n36rec.log`). The sequence is increasing in n.
   - **Optimized at n = 60.** A 1500-iteration L-BFGS run at n = 60, p = 0.2435, warm-started from the padded state, ends with I_c = +8.4 × 10⁻⁶ (`logs/fin_cont_n60.log`). Zero-padded, its float thresholds are 0.243864 (n = 60), 0.245395 (n = 75) and 0.246099 (n = 85) (`logs/pad_scan_fin60.log`).
   - **Bosonic limit of the record state.** I_c(Φ_p) of the fixed record state is still +2.8 × 10⁻⁴ at p = 0.245 (Details). The padded family can therefore be expected to pass 0.245 at large n. That is not certified.
6. **[heuristic]** (float) Bosonic-limit thresholds for this channel.
   - **Gaussian codes.** Infinite-energy Gaussian (Holevo–Werner) coherent information of Φ_p, log₂(G/(G−1)) − g_th(N) with G = (1−p)²/(1−2p) and N = (1−p)/p, is positive for p < 0.241485.
   - **Rank-two codes.** p-continuation from the rotated record state (Fock cutoff M = 45) gives I_c(Φ_p) = 6.5 × 10⁻⁴, 3.0 × 10⁻⁴, 1.1 × 10⁻⁴, 3.5 × 10⁻⁵ and 8.0 × 10⁻⁶ at p = 0.245, 0.247, 0.249, 0.251 and 0.253 (`logs/cont_limit_M45.log`). The run was stopped at 0.253 for compute, so the rank-two limit threshold of this ansatz is ≈ 0.254.
   - **Higher rank.**
     - Random-start rank-three and rank-four codes at p = 0.245 collapsed to the trivial pure-input attractor (`logs/lim_r3*`, `logs/lim_r4*`).
     - A rank-three code warm-started from the p = 0.253 rank-two code, with the third codeword seeded on the empty residue class s ≡ 2 (mod 3), gives I_c(Φ_p) = 7.99 × 10⁻⁶ at 0.253, 1.12 × 10⁻⁶ at 0.255 and 3.1 × 10⁻⁷ at 0.256, and −8.7 × 10⁻⁸ at 0.257 (`logs/cont_limit_rank3_M45.log`). The best bosonic-limit point found is therefore p = 0.256 (float), 0.0036 below p_curv.
   - **Kill-Switch Test 1 (p = 0.260 > p_curv = 0.259635).** No positive code was found in the bosonic limit or at finite n, so Test 1 did not fire. This is a failure to refute, not evidence of a ceiling: rank > 2 and larger Fock cutoffs were not explored seriously.

## Details

**Claim 3 (sketch).**
- **Product inputs.** Take a product input |φ⟩^{⊗n} with φ at small polar angle θ from the pole. Then N'^{⊗n}(|φ⟩⟨φ|^{⊗n}) = ω^{⊗n}. Here ω = N'(|φ⟩⟨φ|) has Bloch vector (λ_X sinθ cosϕ, λ_Y sinθ sinϕ, λ_Z cosθ), with (λ_X, λ_Y, λ_Z) = (1−p, 1−p, 1−2p).
- **Block structure.** The Schur block λ = (n−k, k) of ω^{⊗n} is det(ω)^k Sym^m(ω) with m = n−2k. Sym^m(ω) is a geometric ("thermal") distribution with ratio β/(1−β) in the Dicke basis adapted to ω's eigenvector, where β ≈ (1−λ_Z)/2 = p. That eigenvector sits at polar angle θ' ≈ (λ_X/λ_Z)θ.
- **Dominant blocks.** The block weights concentrate at k ≈ βn, so m ≈ λ_Z n.
- **Holstein–Primakoff limit.** In this limit a spin-coherent state of spin m/2 at angle θ' is a coherent state with amplitude √m·θ'/2. The input |φ⟩^{⊗n} is the coherent state α = √n·θ/2.
- **Result.** The limit channel maps |α⟩ to a displaced thermal state, with displacement (λ_X/√λ_Z)α and thermal mean β/(1−2β).
  - Two-Pauli: power gain (1−p)²/(1−2p) and vacuum noise p/(1−2p). This is Amp_g ∘ Loss_τ with gτ = (1−p)²/(1−2p) and g − 1 = p/(1−2p).
  - Depolarizing: gain η and vacuum noise (1−η)/(2η).
- **What is not proved.** Coherent states determine a channel, but we have not proved that I_c converges, or that the flag k shared by B and E is harmless in the limit. Ahmed et al. (arXiv:2609.39747, Thm. 6) prove convergence for the depolarizing channel. We did not check that their G_η coincides with our parameters; the transmissivity η = 1−4p/3 matches their stated η = 0.7294452 at p = 0.2029161.
- **Numerical evidence** (`test_limit.py`; random rank-two code with Fock cutoff M = 8):
  - two-Pauli Y pole at p = 0.24: I_c = −0.1315, −0.0926, −0.0601, −0.0487 and −0.0430 at n = 10, 20, 40, 60 and 80. A fit a + b/n to n = 60, 80 gives a = −0.0256, against the limit value −0.02532;
  - depolarizing at p = 0.19: n = 80 gives −0.04229, the fit gives −0.0437, and the limit value is −0.04372.
- **Caveat at the 10⁻⁶ level.** For the depolarizing state A of arXiv:2608.15870, finite-n values at p = 0.195 (6.04 × 10⁻⁶ at n = 65, 7.09 × 10⁻⁶ at n = 85) exceed our limit value 5.86 × 10⁻⁶. So either the approach to the limit is non-monotone or the model is off at the 10⁻⁶ level. We could not resolve this.

**Claim 1.**
- **Running the checker.** `cert_pauli.py` reuses `exact_blocks` and `eta_bounds` from `attempts/quantum-capacity-depolarizing/code/symmetric-rank2-cert/cert.py` unchanged, with integer weights W = (2b−2a, a, a, 0). The checker asserts W, verifies Σ_k d_k Tr B_k = 1 exactly, and encloses all eigenvalues with `acb_mat.eig(algorithm="rump")` at 256 bits.
- **Run cost.** On a heavily loaded machine: the n = 85 check took 1352 s user CPU and 1.81 GB; the n = 66 check took 554 s and 0.81 GB; the n = 45 check took 92 s and 0.21 GB.
- **n = 85 float check.** The float evaluation at p = 0.246 gives 2.2345550 × 10⁻⁶, against the certified 2.23455496 × 10⁻⁶.
- **The cross-check certificate.**
  1. `states/n36rec_rot_pad45_backrot.npy` is the n = 45 rotated state mapped back to the original frame with `rotate.from_rotated`.
  2. It was frozen and checked with the 2026-11-30 two-Pauli `cert.py`. That checker has its own hard-coded (X,Z) channel polynomials and was not written for this attempt.
  3. Both certificates agree to 1.2 × 10⁻¹⁹, the difference coming from re-freezing to dyadics. The float evaluators `symcoh.py` (2026-11-30) and `paulicoh.py` both give 3.4921124659 × 10⁻⁶.
- **Float values before certification.** At n = 66, p = 0.2432 the float value is 7.4764071 × 10⁻⁶, against the certified 7.47640711 × 10⁻⁶. At n = 66, p = 0.2431 it is 1.74 × 10⁻⁵.

**Claim 4: the rotated record state.** |ψ_i[s]|² of the normalized rank-two state (total trace 1), s = 0…26, rounded to 10⁻³ (codeword 1 shown up to s = 24):
- codeword 0: .001 .024 0 .003 .058 0 .006 .099 0 .008 .122 0 .008 .111 0 .006 .075 0 .003 .038 0 .001 .013 0 0 .003 0
- codeword 1: .012 .002 0 .030 .006 0 .058 .010 0 .079 .012 0 .079 .011 0 .059 .007 0 .033 .004 0 .013 .001 0 .004

## Verification

- `test_cert_pauli.py`: `cert_pauli.py` agrees with dense 2ⁿ × 2ⁿ brute force for n = 2…5 at p = 2389/10000 and 1/4, to 10⁻¹⁵. The brute force uses explicit Kraus operators √(1−p)I, √(p/2)X, √(p/2)Y.
- The n = 45 point is certified twice, by two independently written exact checkers, in the two frames.
- `rotate.py`: the rotated and original-frame I_c of the n = 36 record state agree (5.6051525 × 10⁻⁶ both).
- `test_limit.py`: gradient check of `bosonic.py` (finite difference vs analytic, 3 × 10⁻⁴ relative), and the convergence check of Claim 3.
- **Not checked.**
  - No human has re-run the certificates.
  - Soundness rests on the block formula (Claim 2 of the 2026-11-30 attempt), on Arb's `acb_mat_eig`, and on `eta_bounds`.

## Dead ends

- **Random starts in the bosonic limit.** Rank-two codes from random mod-R starts reach I_c ≈ 0.030 at p = 0.235 and 3.6 × 10⁻³ at p = 0.24 with cutoff M = 20. At p ≥ 0.245 they, like random rank-three and rank-four starts, collapse to the pure-input attractor (I_c = 0). Only warm starts from the rotated record state worked.
- **Finite-n optimization at n = 60** costs about 75 min wall time per continuation step on the shared machine (n⁵/6 memory, 1.6 GB). We stopped after one step: p = 0.2435, I_c = 8.4 × 10⁻⁶. Padding that single optimum was far cheaper and gave the n = 85 certificate.
- **Padding limit-optimized codes.** Zero-padding a code optimized directly in the bosonic limit (p = 0.247, M = 45) to n = 60 gives I_c < 0 at p = 0.2435 (−2.4 × 10⁻⁴). Limit-optimal codes are not finite-n-good, because the finite-size penalty (≈ −1.4/n for the random test code) depends strongly on the code.
- **Upper bounds.** We did not attempt an upper bound below 1/3. Remark on the bosonic limit at the antidegradability point p = 1/3: there Φ_{1/3} = Amp_2 ∘ Loss_{2/3}, and Loss_{2/3} is not antidegradable (2/3 > 1/2). The limit channels of antidegradable two-Pauli channels are thus not themselves antidegradable in the obvious decomposition. If I_c-convergence held for every finite-support code, every such code would have I_c(Φ_{1/3}) ≤ 0 (`[conjectural]`; unchecked against the Gaussian-channel literature).

## References

- Prior attempts read:
  - `attempts/quantum-capacity-two-pauli/2026-11-30-claude-opus-5-5-symmetric-rank2.md`. Its record p = 0.2389 (n = 36, `certificates/n36_p2389_10000.json`, status `unverified`) is the starting point here.
  - `attempts/quantum-capacity-depolarizing/2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md`, for the Dicke-shift idea and the certifier we reuse.
  - `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`.
- Hypothesis tested: `hypotheses/coherent-information-rank2-curvature-criterion.md`. The curvature tests (Kill-Switch Test 3) for both channels are in `attempts/quantum-capacity-depolarizing/2026-12-01-claude-opus-5-5-curvature.md`.
- A. Agarwal et al., arXiv:2605.09138 (2026); R. G. Ahmed et al., "A depolarizing choir sings in Gaussian harmony," arXiv:2609.39747 (2026); A. Krohn-Grimberghe, arXiv:2608.15870 (2026). All are cited as described in the two 2026-11-30 attempts. We did not re-read them in this session.
- A. S. Holevo, R. F. Werner, Phys. Rev. A 63, 032312 (2001): Gaussian coherent information of single-mode channels. F. Caruso, V. Giovannetti, Phys. Rev. A 74, 062307 (2006): degradability of bosonic Gaussian channels.
- Arb/FLINT via python-flint 0.9.0.

**Novelty check.**
- We did no new web search in this session. We rely on the 2026-11-30 two-Pauli literature check (no two-Pauli threshold above p = 0.236135 in arXiv:2605.09138, 2508.09978, 2603.04357 and 2608.15870) and on the problem file.
- Ahmed et al. treat only the depolarizing channel, according to the 2026-11-30 depolarizing attempt, which read its v3. We do not know whether a two-Pauli version of their Gaussian limit exists. A bosonic-limit argument could already give a non-certified two-Pauli threshold above ours.
- The certified point p = 0.246 is, to our knowledge, the best *certified* two-Pauli positivity point. That rests on the searches above only.

**Reproduction.**
```sh
cd attempts/quantum-capacity-two-pauli/code/claude-curvature
python cert_pauli.py check certificates/fin60_pad85_p123_500.json         # ~23 min CPU, 1.8 GB -> CERTIFIED POSITIVE, I_c >= 2.2345549619e-6
python cert_pauli.py check certificates/n36rec_rot_pad66_p304_1250.json   # ~10 min CPU, 0.8 GB -> CERTIFIED POSITIVE, I_c >= 7.4764071133e-6
python cert_pauli.py check certificates/n36rec_rot_pad45_p2409_10000.json # ~1.5 min -> I_c >= 3.4921124567e-6
(cd ../symmetric-rank2 && python cert.py check ../claude-curvature/certificates/xcheck_origframe_n45_p2409_10000.json)
python test_cert_pauli.py; python test_limit.py
python pad_scan.py n36rec_rotated.npy 0.236 0.252 45 54 60 66 75        # Claim 5, ~15 min
python cont_limit.py twopauli 45 0.245 0.002 n36rec_rotated.npy states/lim2p_M45   # Claim 6
```
