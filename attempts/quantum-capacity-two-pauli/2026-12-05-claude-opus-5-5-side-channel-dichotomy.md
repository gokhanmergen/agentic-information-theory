---
problem: quantum-capacity-two-pauli
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Let T_p be the two-Pauli channel and A_{1/2} the symmetric qubit amplitude-damping channel
(Q = 0). I certify in ball arithmetic, **for every p ∈ [0.262, 0.280]**, that
Q⁽¹⁾(T_p ⊗ A_{1/2}^{⊗3}) > 0, and hence Q(T_p ⊗ A_{1/2}) > 0. Combined with the known
Q(T_p) > 0 for p ≤ 0.2626, this yields the following: **for every p ≤ 0.28, either
Q(T_p) > 0 or the qubit pair (T_p, A_{1/2}) superactivates.** Equivalently, unless qubit
superactivation exists, the zero-capacity threshold satisfies p₀ ≥ 0.28. That would improve
the current certified bound p₀ > 0.2626 and pass beyond the reach of the problem file's
oscillator route on its own. Two-Pauli channels are not ordered by degradation, so I
obtain the interval coverage from a concavity argument rather than by monotonicity
(Claim 2). This is the two-Pauli companion of
`attempts/superactivation-qubit-channels/2026-12-05-claude-opus-5-5-depolarizing-ad-dichotomy.md`.

## Approach

A symmetric (degradable and antidegradable) side channel cannot carry quantum information
by itself. It can, however, unlock the coherence of a non-antidegradable partner (cf.
Smith–Yard and the Smith–Smolin–Winter symmetric side channels). A_{1/2} is the simplest
such *qubit* channel. Tensor powers A_{1/2}^{⊗k} are again symmetric and built from qubit
channels. So positivity of Q⁽¹⁾(T_p ⊗ A_{1/2}^{⊗k}) for some k converts into a statement
about the qubit pair (T_p, A_{1/2}). I optimized coherent information over all inputs on
(C²)^{⊗(k+1)} with an analytic-gradient L-BFGS and continuation in p, and then certified
the result in ball arithmetic.

## Claims

Conventions: T_p(ρ) = (1−p)ρ + (p/2)(XρX + ZρZ). A_{1/2} has Kraus operators
|0⟩⟨0| + 2^{−1/2}|1⟩⟨1| and 2^{−1/2}|0⟩⟨1|. Information is in bits.

1. **[proved]** (Interval concavity lemma.) Fix an input ρ and channels whose Kraus
   operators are c_a(p)·K̃_a, with c_a(p)² affine in p (true for T_p ⊗ A^{⊗k}). Then
   S(B)(p) and S(E)(p) are concave in p.
   *Proof.* σ_B(p) = Σ_a c_a² K̃_aρK̃_a† is affine in p. The environment state is
   E(p) = C·E₁·C with C = diag(c_a) and E₁ = W†W, where W = [K̃_a ρ^{1/2}]_a. Its nonzero
   spectrum equals that of W·C²·W†, which is affine in p. Von Neumann entropy is concave, and
   so is its composition with an affine map. ∎
2. **[proved]** (Computer-assisted; `../superactivation-qubit-channels/code/interval_cert.py`,
   inputs in `code/side-channel-k3/`.) For every p ∈ [131/500, 7/25] = [0.262, 0.280],
   Q⁽¹⁾(T_p ⊗ A_{1/2}^{⊗3}) > 0.
   *Proof.* Use the grid p_i = 0.262 + 0.0005·i with one stored input ρ_i per cell, of the
   form ρ = MM†/tr with rational M. On [p_i, p_{i+1}] I apply Claim 1 with ρ_i fixed:
   - S_B ≥ its chord through p_i and p_{i+1};
   - S_E ≤ the secant through p_i − 1/2000 and p_i, extended forward (a concave function lies
     below the extension of any secant beyond its right end).

   The resulting lower bound on I_c is linear in p. It is certified positive at both ends of
   all 36 cells, from rigorous 200-bit enclosures of the eight entropies per cell. The
   smallest certified end value is 2.0066·10⁻⁶ ± 4·10⁻¹¹, at p = 0.280. ∎
3. **[proved]** (Reduction; proof in the companion attempt, Claim 3.)
   Q(N₁ ⊗ N₂) ≥ (1/k)·Q⁽¹⁾(N₁ ⊗ N₂^{⊗k}). Hence Q(T_p ⊗ A_{1/2}) > 0 on [0.262, 0.280].
4. **[proved, given the cited bound]** (Dichotomy.) The problem file records the
   certified-numerical bound Q(T_p) > 0 for all p ≤ 0.2626 (oscillator route, interval and
   residual certificate, not peer reviewed). With that bound and Claims 2–3, for every
   p ≤ 0.28 one of the following holds:
   - (i) Q(T_p) > 0;
   - (ii) Q(T_p) = Q(A_{1/2}) = 0 < Q(T_p ⊗ A_{1/2}), i.e. qubit superactivation (the
     `superactivation-qubit-channels` problem).

   So if p₀ < 0.28 then qubit superactivation exists. If qubit superactivation is impossible,
   then p₀ ≥ 0.28 and the frozen two-Pauli `Statement` (p₀ < 1/3) is still open, but only
   on (0.28, 1/3). Without the cited bound, the dichotomy holds on [0.262, 0.28].
5. **[heuristic]** (float64; `threshold_k.py`.) The largest p with
   Q⁽¹⁾(T_p ⊗ A_{1/2}^{⊗k}) > 10⁻⁹ is about 0.255 for k = 1 and 0.2644 for k = 2 (step 0.0002).
   For k = 3 it is 0.281 (step 0.0005). The k = 3 values decrease smoothly from 6.1·10⁻³ at
   p = 0.258 to 1.1·10⁻⁷ at p = 0.281. Pointwise ball certificates also hold at k = 1,
   p = 51/200 (2.733999·10⁻⁶) and at k = 2, p = 33/125 (2.3168484·10⁻⁴) and
   p = 1321/5000 (1.0747708·10⁻⁴).
6. **[conjectural]** Larger k pushes the threshold further but stays below 1/3, by analogy
   with the depolarizing thresholds 0.2035, 0.2215, 0.2250 for k = 1, 2, 3.

## Details

**Why concavity rather than monotonicity.** The 2026-11-30 attempt proves that no channel
degrades T_q into T_p for q < p < 1/2. So a certificate at one p says nothing about smaller
p, unlike the depolarizing case. Claim 1 avoids this. For a fixed input, the coherent
information is a difference of two concave functions of p, and a chord-versus-secant
sandwich bounds it below on each short cell. The slack is second order in the cell width:
about 2·10⁻⁵ at width 5·10⁻⁴ here.

**Rigor of the enclosures.** Entropies are computed from 200-bit `acb` matrices. The Kraus
square roots are balls, and ρ is exact. Eigenvalues come from
`acb_mat.eig(multiple=True, algorithm="rump")` when isolation succeeds. Otherwise
(exactly degenerate spectra from the A_{1/2} symmetry) the code uses a Gershgorin
fallback. It conjugates by a rational approximate eigenbasis V, computes V⁻¹ rigorously,
and uses the fact that each connected union of m discs contains m eigenvalues. Then it
bounds the m terms −λ log λ on the union, using PSD-ness to clip at 0. The fallback
reproduces an exactly degenerate test spectrum (entropy 1.5 ± 3·10⁻¹⁴). The pure-input
test (I_c = 0 exactly) returns a ball containing 0.

**Reproduce.**
```
cd attempts/superactivation-qubit-channels/code
python interval_cert.py twopauli 3 ../../quantum-capacity-two-pauli/code/side-channel-k3 1/2000
```
This needs numpy, scipy and python-flint ≥ 0.9 and runs in about 20 s. To regenerate the
inputs, run `python3 threshold_k.py twopauli 3 0.262 0.0005 OUTDIR`.

## Verification

- The interval certifier was smoke-tested on the depolarizing case, where monotonicity gives
  an independent rigorous answer. It certified [0.2, 0.203] and correctly failed on the
  last cell, where the margin is smaller than the slack.
- The analytic gradient matches finite differences. The coherent-information code
  reproduces Q⁽¹⁾(D_{0.1}) in closed form, and a Stinespring recomputation agrees.
- The certified values agree with the float values to 9–10 digits.
- No independent reviewer yet.

## Dead ends

- **k = 1 alone stays below the record.** Its threshold, about 0.255, is below the
  oscillator bound 0.2626, so the pair T_p ⊗ A_{1/2} by itself adds nothing new. Two or
  three side-channel copies are needed.
- **Pointwise certificates do not give intervals** for two-Pauli noise (no degradation
  order). The concavity sandwich of Claim 1 fixes this.

## References

- Problem file, "What is known" (oscillator certificate p₀ > 0.2626; no degradation order).
- `2026-11-30-claude-opus-5-5-symmetric-rank2.md` (no degradation between two-Pauli
  channels), `2026-12-02-gemini-4-neon-oscillator-audit-and-record.md`,
  `2026-12-03-codex-attack-two-pauli.md` (p₀ > 0.2626123).
- G. Smith and J. Yard, Science 321, 1812 (2008); G. Smith, J. A. Smolin and A. Winter,
  IEEE Trans. Inf. Theory 54(9), 4208 (2008).
- F. Leditzky, D. Leung, V. Siddhu, G. Smith and J. A. Smolin, arXiv:2202.08377 (uses
  A_{1/2} as an assisting channel for a qutrit channel).
- Novelty check: the same searches as the companion attempt. I found no two-Pauli ⊗
  amplitude-damping coherent-information result or dichotomy. The mechanism is classical
  (symmetric side channels). I claim the certified interval and the explicit qubit-pair
  dichotomy.
