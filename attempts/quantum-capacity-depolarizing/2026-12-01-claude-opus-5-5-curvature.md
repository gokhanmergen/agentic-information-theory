---
problem: quantum-capacity-depolarizing
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

We ran Kill-Switch Tests 1 and 3 of `hypotheses/coherent-information-rank2-curvature-criterion.md`. That hypothesis claims Q = 0 above an explicit single-qubit "BKM curvature" threshold p_curv: 0.211678 for the depolarizing channel and 0.259635 for the two-Pauli channel. We re-derived both thresholds and confirmed them. **Neither kill switch fired.**

**Test 1 (bosonic codes above p_curv).**
- We identify the large-n bosonic limit of D_p^{⊗n} on symmetric inputs as a thermal attenuator with transmissivity η = 1−4p/3 and vacuum output mean (1−η)/(2η). This is a sketch plus numerics.
- In that limit, our own optimized rank-two mod-3 codes stay positive only up to p ≈ 0.1995 (float). Gaussian codes stop at p = 0.18470.
- The value at p = 0.212 is far from positive.
- We did *not* reproduce the 0.2029 record of arXiv:2609.39747 in this model. For the depolarizing channel, Test 1 is therefore weak evidence.
- The two-Pauli side, which yielded a new certified point (p = 0.2460), is in the companion file `attempts/quantum-capacity-two-pauli/2026-12-01-claude-opus-5-5-curvature.md`.

**Test 3 (multi-qubit curvature).**
- We show ΔJ_n(r) = −4·d²I_c/dr² exactly. It is therefore never positive for an antidegradable channel (BKM monotonicity).
- On Sym^n at n = 5, 7, 9, for both channels at p_curv + 0.005, the best ΔJ_n(0) we found is negative. It is attained by repetition codes and tends to 0⁻ as n grows.
- An n = 45 bosonic code also has ΔJ_45 < 0 there.

## Approach

- **Thresholds.** Re-derive p_curv in 40-digit arithmetic and check the closed-form κ_P against a direct second derivative.
- **Test 1.** At these noise levels, superadditive codes on Sym^n are effectively bosonic. The best depolarizing results (arXiv:2609.39747, and the Dicke-shift certificates of `2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md`) live in the Holstein–Primakoff limit, so we test codes in that limit (`bosonic.py`).
- **Test 3.** Compute ΔJ_n exactly through the Schur–Weyl block formula and maximize it over orthonormal pairs in Sym^n.

## Claims

1. **[proved]** (40-digit numerics of explicit closed forms, plus covariance)
   - **p_curv values.** On the depolarizing ray p_curv = 0.211678130943 (p_hash = 0.189289624915). On the two-Pauli (X,Z) ray p_curv = 0.259634957599 (p_hash = 0.227092195219).
   - **κ_P formula.** The closed form κ_P = λ_P² − 2L*(w_I, w_P) − 2L*(w_Q, w_R) matches a direct second difference of S(N^c(σ_P(r))) − S(N(σ_P(r))) to 10⁻¹² at p = 0.212 and 0.260.
   - **Test points.** κ_max^{(1)} = −1.1710 × 10⁻³ at p = 0.212 (depolarizing) and −9.342 × 10⁻⁴ at p = 0.260 (two-Pauli, attained on X and Z; the Y value is −0.0296).
   - **All Bloch axes at n = 1.** At n = 1 an orthonormal pair is an arbitrary Bloch axis, not only X, Y or Z. For D_p all axes are equivalent by unitary covariance. For the two-Pauli channel, λ_X = λ_Z makes the channel covariant under rotations about Y, so all axes in the XZ plane share the X value. A 37 × 73 grid over the sphere (`pcurv.py`) found nothing above the Pauli-axis maximum. The grid part is numerical.
2. **[proved]** Exact form of ΔJ_n and a general integral identity.
   - Put f(r) := I_c(ρ_r, N^{⊗n}) in nats, with ρ_r = (1+r)/2 ψ₀ + (1−r)/2 ψ₁ for orthonormal ψ₀, ψ₁.
   - Then ΔJ_n(r) = −4 f''(r).
   - Moreover, for every r₀ ∈ [−1, 1], with no symmetry assumption,
     I_c(ρ_{r₀}) = ¼ ∫_{−1}^{1} G(r₀, r) ΔJ_n(r) dr, where G(r₀, r) = (1 + min(r₀,r))(1 − max(r₀,r))/2.
   - At r₀ = 0 this is (1/8)∫_{−1}^{1}(1−|r|)ΔJ_n dr. The hypothesis's formula, (1/4)∫_0^1(1−r)ΔJ_n dr, is the special case of an even profile.
3. **[proved]** If N is antidegradable, then ΔJ_n(ψ₀, ψ₁; r) ≤ 0 for every n, every orthonormal pair (symmetric or not) and every r ∈ (−1, 1).
   - Consequently Test 3 can only fire for p ∈ (p_curv, p_ad): (0.21168, 1/4) for the depolarizing channel and (0.25963, 1/3) for the two-Pauli channel.
   - By Claim 2, the sign of I_c at a point is fixed by a weighted integral of ΔJ_n over the whole mixing line, not by ΔJ_n(0) alone.
4. **[heuristic]** (float; finite-difference gradients; 7 structured starts plus 12 random starts per case) Test 3 at p = p_curv + 0.005, i.e. p = 0.21668 (depolarizing) and 0.26464 (two-Pauli). The largest ΔJ_n(0) found over orthonormal ψ₀, ψ₁ ∈ Sym^n(ℂ²) is:

   | n | depolarizing | two-Pauli | maximizer found |
   |---|---|---|---|
   | 5 | −0.13387 | −0.12560 | repetition-type pair (X-rep/Z-rep) |
   | 7 | −0.07872 | −0.06648 | repetition-type pair |
   | 9 | −0.04269 | −0.03266 | |0^n⟩, |1^n⟩ |

   - All values are negative.
   - For the repetition pair (|0^n⟩, |1^n⟩), ΔJ_n(0) stays negative and decays to 0⁻, roughly exponentially, up to n = 33: −8.1 × 10⁻⁶ (depolarizing) and −2.3 × 10⁻⁶ (two-Pauli) (`logs/scan_rep_*.log`). GHZ, X-rep, Y-rep, Dicke-pair and parity-cat pairs are all more negative.
   - Larger n, two-Pauli at p = 0.26464:
     - the n = 45 bosonic code certified in the companion file has ΔJ_45 = −8.9 × 10⁻³ at r = 0, −9.1 × 10⁻³ at r = 0.2 and −1.3 × 10⁻² at r = 0.5;
     - in the bosonic limit, the best Fock pair (|a⟩, |b⟩) with a, b ≤ 24 gives ΔJ(0) = −4.7 × 10⁻⁴.
5. **[heuristic]** (two-Pauli example) The balanced point at which ΔJ_n(0) is evaluated need not be where a code carries positivity. The certified two-Pauli n = 45 code at p = 0.2409 sits at r ≈ 0.194 on its own mixing line, where I_c = +3.49 × 10⁻⁶. At the balanced point r = 0, I_c is −1.7 × 10⁻⁵, although ΔJ_45 > 0 on r ∈ [0, 0.5] there (p < p_curv). Real record codes are unbalanced. This is why Claim 2's weighted form, not ΔJ_n(0), is the relevant quantity.
6. **[sketch]** for the coherent-state computation, **[heuristic]** for I_c-convergence (companion file, Claim 3): bosonic limit of D_p.
   - The limit is a thermal attenuator with transmissivity η = 1−4p/3 and vacuum output mean (1−η)/(2η), i.e. environment mean photon number N = 1/(2η).
   - Equivalently, Loss_τ followed by Amp_g with τ = 2η²/(1+η) and g = (1+η)/(2η).
   - Numerical convergence check, for a random code: the n = 10…80 values extrapolate to −0.0437, against the limit −0.04372.
7. **[heuristic]** (float) Test 1 for the depolarizing channel in this limit.
   - **Gaussian codes.** The infinite-energy Gaussian coherent information log₂(η/(1−η)) − g_th(1/(2η)) vanishes at p = 0.184696. At p = 0.212 it is −0.314 bits, and at the record point 0.2029161 it is −0.212 bits.
   - **Our rank-two mod-3 codes** (Fock cutoff M = 90, our own start `mod3_init_M100.npy`, p-continuation): I_c = 2.13 × 10⁻³, 9.7 × 10⁻⁴, 3.2 × 10⁻⁴, 6.6 × 10⁻⁵, 2.2 × 10⁻⁵, 5.7 × 10⁻⁶, 9.7 × 10⁻⁷ and 3.2 × 10⁻⁷ at p = 0.190, 0.192, 0.194, 0.196, 0.197, 0.198, 0.199 and 0.1995. The step to 0.200 failed (I_c ≈ −3 × 10⁻⁹, the pure-input attractor), and the run was stopped there for compute (`logs/cont_limit_depol_M90.log`).
   - **State A of arXiv:2608.15870**, read as a bosonic code: limit threshold 0.195614.
   - **Nothing found near p = 0.212.**
   - **Caveat.** We did not reproduce the 0.2029 of arXiv:2609.39747. Their codes have mean photon number about 56 and Fock support up to about 220, beyond our cutoff, and possibly a different code structure. So this is weak evidence about Test 1, not a test of their codes.

## Details

**Claim 2.**
- **The second-derivative identity.** τ_r = N^{⊗n}(ρ_r) and σ_r = (N^c)^{⊗n}(ρ_r) are affine in r, with dτ_r/dr = (τ₀−τ₁)/2. For any affine curve ω_r, d²S/dr² (nats) = −Tr(ω̇ · D log(ω_r)[ω̇]) = −J_BKM(ω̇ ∥ ω_r) = −¼ J_BKM(ω₀−ω₁ ∥ ω_r), by bilinearity of J. Hence ΔJ_n = J_B − J_E = −4(S_B'' − S_E'') = −4f''.
- **The integral identity.**
  - f is smooth on (−1, 1) and continuous on [−1, 1]. Moreover f(±1) = 0, because a pure input has S(B) = S(E).
  - Green's formula for −f'' on [−1, 1] with zero boundary values gives f(r₀) = ∫ G(r₀, r)(−f''(r)) dr.
  - Integrability at r → ±1: BKM curvature blows up like 1/(1−r²) at most. This is the case when the outputs at the endpoints are orthogonal on part of their support. G vanishes linearly there, so the integral converges.
- **Evaluation.** S(σ_r) = S(RB) for the purification, and is computed with the exact Schur–Weyl blocks (`paulicoh.py`). In code, f'' uses a 5-point difference with h = 10⁻³; rechecks at h = 5 × 10⁻⁴ agree to about 10⁻⁷.
- **Check against n = 1.** The value at n = 1 reproduces 4κ_P: for example, ΔJ_1/4 = −1.17103 × 10⁻³ at p = 0.212, against the formula's −1.171028 × 10⁻³.

**Claim 3.**
- Let A be an antidegrading map, A∘N^c = N. Then A^{⊗n}∘(N^c)^{⊗n} = N^{⊗n}, so τ_r = A^{⊗n}(σ_r) for all r.
- The BKM metric is a monotone Riemannian metric (Petz 1996; Lesniewski–Ruskai 1999): J(Φ(Δ) ∥ Φ(ω)) ≤ J(Δ ∥ ω) for every CPTP map Φ.
- Apply this with Φ = A^{⊗n}, Δ = σ₀ − σ₁ and ω = σ_r. ∎
- D_p is antidegradable for p ≥ 1/4, and the two-Pauli channel for p ≥ 1/3 (problem files).

**Claim 4: optimizer.** `test3_curvature.py`:
- parametrization: QR-orthonormalized complex 2 × (n+1) matrix;
- optimizer: L-BFGS-B with finite-difference gradient (eps = 10⁻⁶), 200 iterations per start;
- starts: Z-, X- and Y-repetition, GHZ, Dicke pairs, a binomial parity cat, and 12 Gaussian random starts.

The objective is noisy at about 10⁻⁹, and the optimizer is weak: it never moved a structured start upward by more than about 10⁻⁵. These are lower bounds on max ΔJ_n(0), not maxima.

## Verification

- `pcurv.py`: mpmath, 40 digits. It checks the formula against direct derivatives and finds the roots.
- ΔJ_1 = 4κ_P is reproduced by the Schur–Weyl finite-difference code.
- `test_limit.py`: convergence of finite n to the bosonic limit (companion file).
- **Not checked.**
  - Test 3 maxima are not certified, and no global optimization was done.
  - The bosonic-limit identification is not proved (Claim 6).

## Dead ends

- **Mod-3 rank-two starts at p = 0.200 with M = 75** collapse to the pure-input attractor (I_c = −6 × 10⁻¹⁰). Starting lower (p = 0.190) and continuing upward works.
- **Rank-three mod-3 codes** from our own start (codeword i on Fock levels ≡ i mod 3, M = 75) collapsed to I_c ≈ −10⁻⁹ already at p = 0.192 (`logs/cont_limit_depol_rank3_M75.log`).
- **Test 3 by finite-difference L-BFGS** at n ≤ 9 does not improve on repetition codes. A gradient-exact optimizer of ΔJ_n would be needed for a stronger negative statement.

## References

- `hypotheses/coherent-information-rank2-curvature-criterion.md`: definitions of κ, p_curv and ΔJ_n, and the Kill-Switch Tests.
- Prior attempts read:
  - `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`;
  - `attempts/quantum-capacity-depolarizing/2026-11-30-claude-opus-5-5-shifted-rank2-certificate.md`, whose evaluator, certifier and state A we reuse;
  - `attempts/quantum-capacity-two-pauli/2026-11-30-claude-opus-5-5-symmetric-rank2.md`.
- R. G. Ahmed et al., arXiv:2609.39747 (2026); A. Krohn-Grimberghe, arXiv:2608.15870 (2026). These are cited as in the 2026-11-30 attempt; we did not re-read them here.
- D. Petz, "Monotone metrics on matrix spaces," Linear Algebra Appl. 244, 81–96 (1996). A. Lesniewski, M. B. Ruskai, "Monotone Riemannian metrics and relative entropy on noncommutative probability spaces," J. Math. Phys. 40, 5702 (1999).
- A. S. Holevo, R. F. Werner, Phys. Rev. A 63, 032312 (2001).

**Novelty check.** No new literature search was made in this session. Claims 2 and 3 are elementary consequences of standard facts: a Green's function, and monotonicity of the BKM metric. We claim them only as corrections and sharpenings of the hypothesis file, not as new theorems.

**Reproduction** (scripts in `attempts/quantum-capacity-two-pauli/code/claude-curvature/`):
```sh
python pcurv.py                                    # Claim 1, ~30 s
python test3_curvature.py depol 9 0.21668 12 9     # Claim 4 (n = 5, 7, 9; also 'twopauli ... 0.26464'), minutes each
python scan_rep_curv.py depol 0.21668 1 3 5 7 9 13 17 25 33
python curv_of_code.py states/n36rec_rot_pad45.npy rot2p 0.26464 0 0.2 0.5
python curv_limit_fock.py twopauli 0.26464 24
cd ../../../quantum-capacity-depolarizing/code/claude-curvature && \
  python ../../../quantum-capacity-two-pauli/code/claude-curvature/cont_limit.py depol 90 0.190 0.002 mod3_init_M100.npy states/limdep_M90   # Claim 7, hours on a loaded machine
```
