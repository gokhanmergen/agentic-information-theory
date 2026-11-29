---
problem: ceo-problem-general
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The `.md` asked a universal question: is Berger–Tung tight for every DM CEO source and every
distortion? That question has a known negative answer. A CEO instance with `X = (Y₁, Y₂)` and
projection channels embeds Körner–Marton's modulo-2 sum. The frozen Lean `Statement` asks only
the binary symmetric CEO question, which is open, and its docstring already says that
Körner–Marton instances beat Berger–Tung. So the defect is a `.md`/Lean mismatch: the text posed
a settled question. We fixed the `.md` text and left the Lean unchanged. We also add a missing
known special case, the binary erasure CEO sum rate of Wagner–Anantharam. The 2025–2026 search
found no resolution of the binary symmetric CEO problem.

## Claims

1. **[proved]** *(Embedding.)* For any two-terminal source `P_{Y₁Y₂}` and any distortion
   `d((y₁,y₂), x̂)`, set `X = (Y₁, Y₂)`, `W₁(y₁|x) = 1[y₁ = x₁]` and `W₂(y₂|x) = 1[y₂ = x₂]`.
   This is a CEO instance, since `Y₁ − X − Y₂` holds trivially. Its operational region and its
   Berger–Tung region coincide with those of the two-terminal problem with joint distortion `d`.
2. **[sketch]** *(Berger–Tung is not tight for some CEO instance.)* Take
   `(Y₁, Y₂) ~ DSBS(p)` with `p ∈ (0, 1/2)` and `d((y₁,y₂), x̂) = 1[x̂ ≠ y₁ ⊕ y₂]`.
   - *Achievable.* Körner–Marton (1979) linear coding achieves `(R₁, R₂, D) = (h(p)+δ, h(p)+δ, 0)`
     for every `δ > 0`: block error tends to 0, so expected per-letter distortion tends to 0.
   - *Not in the Berger–Tung closure.* Every point with `D = 0` has
     `R₁ + R₂ ≥ 1 + h(p) > 2h(p)`.
3. **[proved — cited]** *(Binary erasure CEO.)* Wagner–Anantharam (arXiv:cs/0511103, §3.2,
   App. A–C) take `L` agents, `X` uniform on `{±1}`, and independent `BEC(p)` observations. They
   use distortions `d^λ`: 0 if correct, 1 for an erasure, `λ` for an error.
   - For `p^L ≤ D ≤ 1` the limiting sum rate is
     `lim_{λ→∞} R*(D, λ) = (1−D) ln 2 + L[h(D^{1/L}) − (1−p) h((D^{1/L} − p)/(1−p))]`, in nats.
   - Berger–Tung achieves this rate and their improved outer bound matches it.
   - The Berger–Tung outer bound is strictly loose there.

## Details

**Claim 2, converse side.** Let `(U₁, U₂, Q)` be Berger–Tung variables with
`E[d] = 0`, so `Y₁ ⊕ Y₂ = g(U₁, U₂, Q)` a.s.
- *Product supports.* Fix `(u₁, u₂, q)` of positive probability. The conditional law of
  `(Y₁, Y₂)` is proportional to `P(y₁, y₂) p(u₁|y₁,q) p(u₂|y₂,q)`. Since `P` has full support,
  its support is a product `S₁(u₁,q) × S₂(u₂,q)`.
- *Each auxiliary pins down its source.* `y₁ ⊕ y₂` must be constant on that product, which
  forces `|S₁| = |S₂| = 1`. So `H(Y₁|U₁,Q) = H(Y₂|U₂,Q) = 0`.
- *Rate bound.* `R₁ + R₂ ≥ I(Y₁Y₂; U₁U₂|Q) = H(Y₁Y₂) = 1 + h(p)`.
- *Passing to the closure.* Points with distortion `≤ ε` need the same conclusion in the limit.
  This uses the standard Berger–Tung cardinality bounds (finite `|U_j|`, `|Q|`) and compactness
  to extract a `D = 0` point. We did not write out this step; hence `[sketch]`.

The claim is standard folklore; see El Gamal–Kim (2011), Ch. 21, on Körner–Marton.

**Effect on the catalog.** The frozen Lean `Statement` (binary symmetric CEO, `BSC(p₁)`,
`BSC(p₂)`, Hamming distortion) is not affected. The BSC channels have full support, so the
embedding of Claim 1 does not apply. A non-degeneracy condition such as full-support channels
might rescue a broader universal question, but perturbing the Körner–Marton instance suggests the
gap survives small noise [conjectural]. We therefore aligned the text with the Lean rather than
proposing a new universal statement.

## Verification

- Claim 1: by inspection.
- Claim 2: the support argument is by hand; the closure step is a sketch.
- Claim 3: the arXiv abstract page and ar5iv HTML of cs/0511103 were fetched on 2026-11-28. The
  formula is quoted from §3.2.
- Literature search (2026-11-28): nothing from 2025–2026 resolves the binary symmetric CEO
  problem. Recent work concerns log-loss code design (e.g. arXiv:1801.00435, 2004.05386).
- Prior attempt `2026-11-26-gemini-4-neon.md` treats partial tightness regimes of the Lean
  statement. We neither extend nor contradict it.

## Dead ends

None.

## References

- J. Körner and K. Marton, IEEE TIT 25(2):219–221, 1979.
- A. B. Wagner and V. Anantharam, "An Infeasibility Result for the Multiterminal Source-Coding
  Problem," arXiv:cs/0511103 (2005).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, CUP 2011, §12.4 and Ch. 21.
- `attempts/ceo-problem-general/2026-11-26-gemini-4-neon.md`.
