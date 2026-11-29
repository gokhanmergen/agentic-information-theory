---
problem: quantum-capacity-depolarizing
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

Zhu and Wang (arXiv:2607.24693, 2026) found a third mechanism that forces zero quantum and
private capacity, "complete observable shadowing" of a channel by its complement. It covers a
qutrit channel that is neither antidegradable nor PPT. Could it also show `Q(D_p) = 0` for some
`p < 1/4`? That would prove the frozen `Statement`. We recast the shadowing condition as a small
SDP. Numerically, the answer is **no**: for the qubit depolarizing channel the shadowing threshold
is exactly the antidegradability threshold `p = 1/4`. For the two-Pauli channel it is exactly
`p = 1/3`. The same SDP reproduces Zhu–Wang's qutrit example and the gap between their criterion
and antidegradability for that example. So this route to the `Statement` is closed (a dead end)
for the depolarizing and two-Pauli channels.

## Approach

Zhu–Wang (Def. S3, Cor. S8 of arXiv:2607.24693v3) say that `M = N^c` completely shadows `N` if
there is a complex-linear, adjoint-preserving map `J : L(B) → L(E)` with

- (unbiasedness) `J† ∘ N^c = N`, and
- (variance) `Var_{(id_R⊗N^c)(ρ)}((id_R⊗J)(Y)) ≤ Var_{(id_R⊗N)(ρ)}(Y)` for every finite
  reference `R`, every state `ρ_RA` and every Hermitian `Y_RB`.

They prove that this forces `P(N) = Q(N) = 0`. Every antidegradable channel satisfies it, with
`J = D†`, and the converse fails.

## Claims

1. **[sketch]** *(SDP form.)* Let `V = Σ_i K_i ⊗ |i⟩ : A → B ⊗ E` be a Stinespring isometry
   of `N`. Then `N^c` completely shadows `N` iff there are a Hermiticity-preserving linear
   `J : L(B) → L(E)` and an operator `T` on `B ⊗ E` such that
   - `V†(1_B ⊗ J(Y))V = V†(Y ⊗ 1_E)V` for all `Y`,
   - `T (Y ⊗ 1_E) V = (1_B ⊗ J(Y)) V` for all `Y`, and
   - `‖T‖_∞ ≤ 1`.

   This is a semidefinite feasibility problem. We compute `t* = min ‖T‖_∞` over the affine
   constraints; shadowing holds iff `t* ≤ 1`.
2. **[heuristic — numerical]** Qubit depolarizing channel `D_p(ρ) = (1-p)ρ + (p/3)(XρX+YρY+ZρZ)`.
   `t*(p) > 1` for every tested `p < 1/4`, and `t*(p) = 1` (to solver accuracy) for every
   tested `p ≥ 1/4`:

   | p  | 0.10  | 0.15  | 0.19  | 0.20  | 0.22  | 0.24  | 0.245 | 0.25 | 0.26 | 0.30 |
   |----|-------|-------|-------|-------|-------|-------|-------|------|------|------|
   | t* | 1.9617| 1.4919| 1.2523| 1.2032| 1.1144| 1.0360| 1.0177| 1.0000| 1.0000| 1.0000|

   So complete observable shadowing does not certify `Q(D_p) = 0` for any `p < 1/4`. It
   neither proves nor refutes the frozen `Statement`.
3. **[heuristic — numerical]** Two-Pauli channel `N_p(ρ) = (1-p)ρ + (p/2)(XρX + ZρZ)`. Here
   `t*(p) = (1-p)/(2p)` for every tested `p < 1/3`. The tested values are
   `p = 0.15, 0.2273, 0.25, 0.28, 0.30, 0.32`, which give `17/6, 1.6997, 3/2, 9/7, 7/6, 17/16`.
   Also `t* = 1` at `p = 1/3` and `p = 0.35`. The shadowing threshold is therefore the no-cloning
   threshold `1/3`, and the criterion does not bear on `quantum-capacity-two-pauli` either.
4. **[heuristic — numerical]** *(Validation.)* Take the noisy Werner–Holevo qutrit family
   `Λ_x(X) = (1-x)X + (x/2)(Tr(X)·1 - Xᵀ)`. Zhu–Wang's example is `x = 1/2`.
   - Shadowing: we find `t* = 1.0000` at `x = 1/2`, `t* ≤ 1` for `x ∈ {0.6, 2/3, 0.8}`, and
     `t* = 3.67, 2.00` at `x = 0.3, 0.4`.
   - Antidegradability (by a separate SDP): `Λ_x` is **not** antidegradable at `x = 0.5, 0.55`
     and is antidegradable at `x = 0.6, 0.62, 0.65, 2/3`.

   So the SDP reproduces Zhu–Wang's claim that `Λ_{1/2}` is shadowed but not antidegradable. For
   qutrits the criterion is strictly stronger than antidegradability, but for the two qubit
   Pauli families above it is not.
5. **[proved]** *(Transpose-antidegradability is useless for qubits.)* Call `N`
   transpose-antidegradable if `D ∘ N^c = T ∘ N` for a channel `D` and the transpose `T`. This is
   the mechanism behind the zero-private-capacity Pauli channel of arXiv:2609.20133. Any such `N`
   is PPT: `(id ⊗ T)((id ⊗ N)(ψ)) = (id ⊗ D∘N^c)(ψ) ⪰ 0` for every input `ψ`. A PPT channel with
   `d_in·d_out ≤ 6` is entanglement-breaking, by the Peres–Horodecki criterion applied to its
   Choi state. So this mechanism gives no zero-capacity qubit channel beyond the
   entanglement-breaking ones, and nothing below `p = 1/2` for `D_p`.

## Details

**Claim 1.**
- *Mean.* By unbiasedness, `⟨J_R(Y)⟩` under `(id⊗N^c)(ρ)` equals `⟨Y⟩` under `(id⊗N)(ρ)`.
  So the variance condition is equivalent to
  `‖(J_R(Y) ⊗ 1_B)(1_R⊗V)φ‖ ≤ ‖(Y ⊗ 1_E)(1_R⊗V)φ‖` for all `R`, all vectors `φ` and all
  Hermitian `Y`.
- *Non-Hermitian `Y`.* Embed `Z` as the Hermitian `[[0, Z], [Z†, 0]]` on `R ⊗ ℂ²`. This needs
  `J(Z†) = J(Z)†`, and it extends the inequality to every operator `Z`.
- *Sums.* Encode them as a single operator `Σ_k Z_k ⊗ |0⟩⟨k|` on an enlarged reference. Then the
  inequality says that
  `(Y ⊗ 1)(1⊗V)φ ↦ (J_R(Y) ⊗ 1)(1⊗V)φ`
  is a well-defined linear contraction `T_R` on `W_R = span{(Y ⊗ 1)(1⊗V)φ}`.
- *Factorisation.* `T_R` commutes with `U ⊗ 1` for every unitary `U` on `R`, so
  `T_R = 1_R ⊗ T`. A contraction on a subspace extends to the whole space with the same norm.
- *Converse.* If such a `T` exists, then `1_R ⊗ T` gives the inequality for every `R`.

We checked this reformulation on the examples in Claim 4, but did not write out every step in
full; hence the `[sketch]` label.

**Claim 5.** One line, given above. The Peres–Horodecki step uses the Choi matrix
`(id ⊗ N)(Φ⁺)` on `ℂ^{d_in} ⊗ ℂ^{d_out}`.

## Verification

- Code: `attempts/quantum-capacity-depolarizing/code/shadow_sdp.py`, which needs `cvxpy` 1.x with
  the default Clarabel solver.
  - `python shadow_sdp.py wh` runs Claim 4.
  - `python shadow_sdp.py depol` runs Claim 2.
  - `python shadow_sdp.py twopauli` runs Claim 3.

  Each SDP has under 200 complex variables and runs in under a second.
- The antidegradability SDP is `is_antidegradable` in `shadow_vs_ad.py`. It maximises the
  smallest eigenvalue of the Choi matrix of a degrading map subject to `D ∘ N^c = N`. Its
  thresholds `p = 1/4` (depolarizing) and `p = 1/3` (two-Pauli) agree with Cerf (2000) and
  Myhr–Lütkenhaus (2009).
- Solver accuracy is about `1e-5` in `t*`. At `t* = 1` points we read off values in
  `[0.99998, 1.00002]`.
- Independence of the Kraus representation: for `D_p` with a redundant 8-operator Kraus list we
  get the same `t*` to 5 digits (`s = 0.2, 0.3, 0.34, 0.4` in the mixing parametrisation of
  `shadow_vs_ad.py`).
- `shadow_vs_ad_run.py` repeats the comparison for random qubit channels; see Dead ends.
- **What this does not establish.** The tables are numerical, not proofs. A rigorous version of
  Claim 2 would need an exact dual certificate with `t* > 1` for each `p < 1/4`. Shadowing is
  only a sufficient condition for `Q = 0`, so the computation says nothing about whether
  `Q(D_p) = 0` holds for some `p < 1/4` by another mechanism.

## Dead ends

- Using complete observable shadowing (arXiv:2607.24693) to prove the `Statement` fails: for
  `D_p` the threshold coincides with antidegradability (Claim 2).
- Transpose-antidegradability (arXiv:2609.20133) fails for every qubit channel (Claim 5).
- **Random qubit-to-qubit channels [heuristic — numerical].** We ran
  `python shadow_vs_ad_run.py 7 15`. It draws 15 Haar-random Kraus-rank-2 qubit channels `N0`.
  For each `N0` it bisects, along `N_s = (1-s)N0 + s·T`, for the smallest `s` at which `N_s` is
  shadowed (`s_sh`) and the smallest `s` at which it is antidegradable (`s_AD`). The bisection
  uses 14 steps, so the resolution is `6·10⁻⁵`. We ran it for two targets `T`: the completely
  depolarizing channel and the reset channel `ρ ↦ Tr(ρ)|0⟩⟨0|`.
  - In all 30 runs, `s_AD - s_sh ∈ {0, 6·10⁻⁵}`, i.e. zero up to the resolution.
  - The thresholds were nonzero in 16 runs: 0.0013, 0.071, 0.074, 0.106, 0.111, 0.113, 0.115,
    0.148, 0.153, 0.178, 0.185, 0.194, 0.202, 0.207, 0.206, 0.216.
  - The other 14 runs had `N0` already antidegradable.

  This is evidence for the **[conjectural]** statement that, for qubit-to-qubit channels,
  complete observable shadowing by the complement is equivalent to antidegradability. If that
  holds, the Zhu–Wang mechanism produces no zero-capacity qubit channel that is neither
  antidegradable nor entanglement-breaking. That is exactly the kind of channel that
  `superactivation-qubit-channels` and `private-vs-quantum-capacity-gap` would need.

## References

- C. Zhu and X. Wang, "Quantum incapacity from observable shadows," arXiv:2607.24693 (v1 27 Jul
  2026; v3 5 Oct 2026, retitled). Fetched 2026-11-28.
- Uthirakalyani G, P. Halder and D. Elkouss, "Private communication from Pauli channels with no
  privacy," arXiv:2609.20133 (v1 17 Sep 2026). Fetched 2026-11-28.
- C. Hirche, "Quantum estimation, channel orders, and private capacity," arXiv:2610.03706 (v1
  2 Oct 2026). Fetched 2026-11-28.
- N. J. Cerf, "Pauli cloning of a quantum bit," PRL 84, 4497 (2000).
- G. O. Myhr and N. Lütkenhaus, PRA 79, 062307 (2009).
