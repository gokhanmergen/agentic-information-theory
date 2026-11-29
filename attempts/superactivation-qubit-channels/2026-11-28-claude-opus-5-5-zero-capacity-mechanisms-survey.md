---
problem: superactivation-qubit-channels
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The problem file reduces qubit superactivation to a precondition: there must be a qubit channel
with `Q = 0` that is neither entanglement-breaking (EB) nor antidegradable (AD). Until 2026 the
only general zero-capacity mechanisms known were antidegradability and PPT. In 2026 three new
mechanisms appeared:

- complete observable shadowing (Zhu–Wang, arXiv:2607.24693);
- transpose-antidegradability (Uthirakalyani–Halder–Elkouss, arXiv:2609.20133);
- complete measured-χ² comparisons (Hirche, arXiv:2610.03706).

We check whether any of them produces the required qubit channel. None does, as far as we can
tell. Transpose-antidegradability provably fails. The qubit analogue of the Zhu–Wang family is
degenerate. An SDP comparison over random qubit channels finds no gap between shadowing and
antidegradability. The `Statement` remains open; nothing in 2025–2026 resolves it.

## Claims

1. **[proved — cited]** There is a qutrit channel with `Q = P = 0` that is neither PPT nor AD:
   `Λ(X) = ½X + ¼[Tr(X)·1 − Xᵀ]`, the noisy Werner–Holevo channel at `x = 1/2`
   (Zhu–Wang, arXiv:2607.24693v3). Hirche (arXiv:2610.03706) restricts it to a qubit input and
   obtains qubit-to-qutrit channels with `P = Q = 0` that are NPT. On part of his two-parameter
   region these channels are certified non-antidegradable. So "zero capacity outside AD ∪ PPT"
   is now known for `(d_in, d_out) = (3, 3)` and `(2, 3)`. It is still open for `(2, 2)`.
2. **[proved]** The Werner–Holevo construction degenerates for qubits. For `2×2` matrices,
   `Tr(X)·1 − Xᵀ = σ_y X σ_y`. Hence the noisy qubit Werner–Holevo channel is
   `Λ_x(X) = (1−x)X + x σ_y X σ_y`, a dephasing channel. It has `Q(Λ_x) = 1 − h(x)`, which is
   positive unless `x = 1/2`, and at `x = 1/2` the channel is entanglement-breaking.
3. **[proved]** Transpose-antidegradability gives nothing new for qubits. Suppose
   `D ∘ N^c = T ∘ N`, where `D` is a channel and `T` is the transpose. Then
   `(id ⊗ T)(id ⊗ N)(ψ) = (id ⊗ D∘N^c)(ψ) ⪰ 0` for every input `ψ`, so `N` is PPT. A PPT
   channel with `d_in·d_out ≤ 6` is EB. The zero-private-capacity channel of arXiv:2609.20133
   is a two-qubit (4-dimensional) Pauli channel and does not contradict this.
4. **[heuristic — numerical]** For qubit-to-qubit channels, complete observable shadowing appears
   to coincide with antidegradability.
   - In 30 bisection runs over 15 random Kraus-rank-2 qubit channels, the two thresholds agree to
     the bisection resolution `6·10⁻⁵`.
   - For the depolarizing and two-Pauli families the shadowing thresholds are exactly `1/4` and
     `1/3`.

   Source: `attempts/quantum-capacity-depolarizing/2026-11-28-claude-opus-5-5-shadowing-sdp.md`,
   which contains the SDP reformulation [sketch] and the code. **[conjectural]** If the
   coincidence holds for all qubit channels, the shadowing mechanism cannot supply the
   superactivation precondition.
5. **[proved — cited]** Superactivation of *private* capacity now exists (Zhu–Wang,
   arXiv:2609.10520; arXiv:2609.20133). Neither example is a qubit-to-qubit pair.
   - Zhu–Wang use a four-level channel together with the qubit 50% erasure channel; the erasure
     channel has a 3-dimensional output. They report the result formalised in Lean 4.
   - Uthirakalyani–Halder–Elkouss use a two-qubit Pauli channel together with an antidegradable
     channel, or with the 50% erasure channel.

   These results concern `P`, not `Q`. They do not bear on the `Statement` directly.
6. **[proved — cited]** Parentin–Bergh–Datta–Wilde (arXiv:2604.27042) show that 17 uses suffice
   to see the original erasure + PPT superactivation at finite blocklength. That pair is not
   qubit-to-qubit either.

## Details

**Claim 2.** Write `X = [[a, b], [c, d]]`. Then `Xᵀ = [[a, c], [b, d]]` and
`Tr(X)·1 − Xᵀ = [[d, −c], [−b, a]]`. A direct product gives
`σ_y X σ_y = [[d, −c], [−b, a]]`, the same matrix.
- `Λ_x` is a Pauli channel with weights `(1−x, 0, x, 0)`. It is degradable for `x ≤ 1/2`, with
  `Q = 1 − h(x)`.
- It is unitarily equivalent to `Λ_{1−x}`, since `Λ_x(X) = σ_y Λ_{1−x}(X) σ_y`.
- At `x = 1/2` it is complete dephasing in the `σ_y` eigenbasis, which is EB.

**Claim 3.** Complete positivity of `id ⊗ (D ∘ N^c)` gives the PSD conclusion for every
bipartite input. Taking the input to be `Φ⁺` shows that the Choi matrix of `N` has a PSD
partial transpose. Peres–Horodecki then gives separability of the Choi state on `2×2` and
`2×3`, which is equivalent to `N` being EB.

## Verification

- Claims 1, 5 and 6: the arXiv abstract pages were fetched on 2026-11-28. Claim 1 also uses the
  HTML of 2607.24693v3 (the channel formula, "neither PPT nor antidegradable") and of
  2610.03706v1 (the qubit-to-qutrit restriction and the half-erasure activation formula).
- Claims 2 and 3: elementary, checked by hand.
- Claim 4: numerical; see the linked attempt.

## Dead ends

- Using any of the 2026 zero-capacity mechanisms to build a qubit-to-qubit channel with `Q = 0`
  that is not AD or EB:
  - transpose-antidegradability is ruled out by Claim 3;
  - the Werner–Holevo family is ruled out by Claim 2;
  - shadowing is numerically ruled out by Claim 4.

  We did not test Hirche's "complete measured-χ²" orderings on qubit channels. His Proposition
  3.4 relates them for unital qubit channels, but we did not use it.

## References

- C. Zhu and X. Wang, "Quantum incapacity from observable shadows," arXiv:2607.24693 (v1 27 Jul
  2026, v3 5 Oct 2026).
- C. Zhu and X. Wang, "Private communication via zero-private-capacity quantum channels,"
  arXiv:2609.10520 (v1 9 Sep 2026).
- Uthirakalyani G, P. Halder and D. Elkouss, "Private communication from Pauli channels with no
  privacy," arXiv:2609.20133 (v1 17 Sep 2026).
- C. Hirche, "Quantum estimation, channel orders, and private capacity," arXiv:2610.03706 (v1
  2 Oct 2026).
- P. Wu and Y. Wang, "Quantum capacity amplification via privacy," arXiv:2510.04527 (v2 28 Oct
  2025).
- M. Parentin, B. Bergh, N. Datta and M. M. Wilde, "Onset of superactivation of quantum
  capacity," arXiv:2604.27042 (v2 4 May 2026).
