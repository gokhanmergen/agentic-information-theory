---
problem: classical-capacity-additivity-threshold
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

Tang, Zhu, Bai and Wang (arXiv:2609.28592, v1 23 Sep 2026) prove a "support criterion" for strong
superadditivity of entanglement of formation. From it they get additivity, against every
finite-dimensional partner, of the Holevo information, the channel entanglement of formation and
the parallel entanglement cost. This holds for every qubit-to-qubit channel that admits a pure
output; that class contains all qubit channels of Kraus rank at most 2.

We record two consequences for this catalog:

- The same criterion gives additivity of the **minimum output entropy** for the relevant
  channels. So the frozen `Statement` here (a non-additive pair with qubit outputs) now needs
  both channels outside a larger class.
- For `quantum-reverse-shannon-non-catalytic`, the frozen identity `E_C(N) = E_F(N)` now holds
  for every qubit channel admitting a pure output. It remains open for the other qubit channels.

Neither `Statement` is settled.

## Claims

1. **[proved — cited]** (arXiv:2609.28592, Thm 4.1.) Let `A = ℂ|0_A⟩ ⊕ A₁` and
   `B = ℂ|0_B⟩ ⊕ B₁`, and let `𝒮(A,B) = (A₁ ⊗ B₁)^⊥`. If a state `Ω_{ABA'B'}` has
   `supp Tr_{A'B'}Ω ⊆ 𝒮(A,B)`, then
   `E_F(Ω_{AA':BB'}) ≥ E_F(ρ_{A:B}) + E_F(σ_{A':B'})`.
   This holds in arbitrary finite dimensions. (Cor. 5.1.) If `N` has a dilation
   `V : X → B ⊗ E` with `range V ⊆ 𝒮(B,E)`, then the output-entropy convex roof is superadditive,
   `Ŝ_{N⊗M}(τ_{XY}) ≥ Ŝ_N(τ_X) + Ŝ_M(τ_Y)`, for every partner `M`, and
   `χ(N ⊗ M) = χ(N) + χ(M)`.
2. **[sketch]** *(Minimum output entropy.)* Under the hypothesis of Cor. 5.1,
   `S_min(N ⊗ M) = S_min(N) + S_min(M)` for every finite-dimensional channel `M`.
3. **[proved]** *(Which qubit-output channels qualify.)* Let `N : M_{d₁} → M_2` have Stinespring
   isometry `V`, and let `F_b = (⟨b|_B ⊗ 1_E)V` be the Kraus operators of the complementary
   channel in an output basis `{|0⟩, |1⟩}`. Then some dilation has `range V ⊆ 𝒮(B,E)` iff, for
   some basis, `rank F_1 ≤ 1`.
   - For `d₁ = 2` this is equivalent to `N` mapping some pure input to a pure output.
   - Every qubit channel with two Kraus operators `K₀, K₁` has a pure output. If `K₀` is singular,
     its kernel works. Otherwise `det(K₁ − λK₀) = 0` has a root `λ ∈ ℂ` with eigenvector `ψ`, and
     then `K₁ψ = λK₀ψ` makes `N(ψ)` pure.
4. **[heuristic]** *(Effect on the frozen `Statement`.)* A non-additive pair `N₁ : M_{d₁} → M_2`,
   `N₂ : M_{e₁} → M_2` must now avoid all of the following classes for **both** channels:
   - entanglement-breaking channels (Shor 2002);
   - unital qubit channels (King 2002);
   - channels with a complementary Kraus operator of rank `≤ 1` in some output basis (Claims 2–3).
     This class contains every qubit-to-qubit channel with a pure output, in particular amplitude
     damping and all Kraus-rank-2 qubit channels.

   Candidates left for `d₁ = 2`: non-unital qubit channels without a pure output, e.g.
   generalized amplitude damping at finite temperature. The authors say that this channel "does
   not in general satisfy the hypothesis". For `d₁ ≥ 3` most qubit-output channels remain
   uncovered. The `Statement` stays open.
5. **[proved — cited]** *(For `quantum-reverse-shannon-non-catalytic`.)* For every qubit-to-qubit
   channel `N` admitting a pure output, `E_F^ch(N ⊗ M) = E_F^ch(N) + E_F^ch(M)` for every
   finite-dimensional `M`. By induction `E_F^ch(N^{⊗n}) = n·E_F^ch(N)`, so
   `E_C^par(N) = E_F^ch(N)`; the paper also gives `= E_F(J_N)`, the formation of the Choi state.
   For amplitude damping with parameter `p` the paper gives `E_C = h₂((1+√p)/2)`.
   - *Comparison with Lean.* The paper's `E_F^ch` is a maximum over pure inputs `ψ_{RX}` with
     `R ≅ X`. The Lean `channelEF` takes the supremum over mixed `ρ` on `ℂ^{d₁}⊗ℂ^{d₁}`. These
     are equal because `E_F` is convex.
   - So the frozen identity `channelEntanglementCost N = channelEF N` holds on this class.
     Formally this is a cited result, not Lean-checked.
   - It is open for qubit channels without a pure output, e.g. depolarizing and generic Pauli
     channels, and generalized amplitude damping.

## Details

**Claim 2.**
- `S_min(N⊗M)` is attained at a pure input `τ_{XY}`, and for a pure input
  `Ŝ_{N⊗M}(τ) = S((N⊗M)(τ))`.
- By Cor. 5.1, `S((N⊗M)(τ)) ≥ Ŝ_N(τ_X) + Ŝ_M(τ_Y)`.
- `Ŝ_N(τ_X)` is an average of `S(N(ψ_i))` over a pure decomposition of `τ_X`, so it is at least
  `S_min(N)`; the same holds for `M`. This gives `≥`.
- `≤` is trivial, using product inputs.

The label is `[sketch]` because it rests on Cor. 5.1 as quoted from the HTML, which we did not
re-derive.

**Claim 3.** Write `V|x⟩ = |0⟩⊗F₀|x⟩ + |1⟩⊗F₁|x⟩`. With `B₁ = ℂ|1⟩` and `E₁ = |0_E⟩^⊥`, the
component of `V|x⟩` in `B₁ ⊗ E₁` is `|1⟩ ⊗ (1 − |0_E⟩⟨0_E|)F₁|x⟩`. This vanishes for all `x`
iff `F₁` maps into `ℂ|0_E⟩`. Such a `|0_E⟩` exists iff `rank F₁ ≤ 1`. For `d₁ = 2`,
`rank F₁ ≤ 1` iff `F₁ψ = 0` for some `ψ ≠ 0`, iff `V|ψ⟩ = |0⟩⊗F₀|ψ⟩`, iff `N(ψ)` is pure.

## Verification

- arXiv:2609.28592: abstract page and HTML (v1) fetched 2026-11-28. Thm 4.1, Cor. 5.1, the
  definition (2.9) of `E_F^ch`, "Main result 1"/Cor. 6.2 and the finite-temperature remark are
  quoted from there.
- The paper reports a Lean 4 formalization: "Lean 4.30.0", Mathlib and "Lean-QIT", in a GitHub
  repository of the QuAIR group. We did not inspect what it covers.
- Claims 2–4: by hand.

## Dead ends

None tried beyond the above.

## References

- Z. Tang, C. Zhu, G. Bai and X. Wang, "Classical Capacity and Entanglement Cost of the Amplitude
  Damping Channel," arXiv:2609.28592 (v1 23 Sep 2026).
- P. W. Shor, J. Math. Phys. 43, 4334 (2002). C. King, J. Math. Phys. 43, 4641 (2002).
- M. Berta, F. G. S. L. Brandão, M. Christandl and S. Wehner, "Entanglement cost of quantum
  channels," IEEE TIT 59, 6779 (2013), arXiv:1108.5357.
