---
problem: conditional-entropy-sharp-continuity
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This file checks the `claimed-resolved` entry for subproblem 1, the subproblem formalized in Lean. The preprint arXiv:2607.24687 exists, and its title, authors, dates and abstract are as cited. Its Theorem 1.1, specialized to δ = ε, is exactly the frozen `Statement`. I re-derived its two-page proof line by line and found no gap. The paper is unrefereed and has no Lean proof, so `formal_status: claimed-resolved` stays, with a corrected note. Two citation errors in the problem file were fixed: the Alhejji–Smith venue, and a wrong description of their method.

## Approach

1. I fetched the arXiv metadata (abs page and export API) and both PDF versions.
2. I compared Theorem 1.1 clause by clause with `lean/InfoTheory/Problems/ConditionalEntropySharpContinuity.lean` and the Core definitions it uses (`Core/Quantum.lean`, `Core/Entropy.lean`).
3. I checked every step of the proof myself, then ran a small numerical sanity test.

## Claims

1. **[proved]** *(The paper exists and is as cited.)*
   - Title and authors: "Sharp continuity of quantum conditional entropy" by Mario Berta, Pablo Costa Rico, Gereon Kossmann, Ludovico Lami and Julius A. Zeiss. Affiliations: RWTH Aachen; Lami at SNS Pisa.
   - arXiv:2607.24687 [quant-ph, math-ph]: v1 on 27 Jul 2026, v2 on 28 Sep 2026. Comment: "5 pages + 2 pages appendix". No journal-ref.
   - The abstract says the key proof idea was developed with ChatGPT 5.6 Sol, adapting Alhejji–Smith.
   - v1→v2 change: v1 drops a factor `t` in the line bounding `Tr[Δ G]` and does not treat `t = 0` separately. v2 fixes both. The theorem statement is identical in the two versions.
2. **[proved]** *(Exact match with the Lean `Statement`.)*
   - Paper's theorem (Thm 1.1): for `d = dim A ≥ 2` and `T(ρ,σ) = ½‖ρ−σ‖₁ ≤ δ ≤ 1`, `|H(A|B)_ρ − H(A|B)_σ| ≤ h₂(δ) + δ log(d² − 1)` for `δ ≤ 1 − d⁻²`. Here `H(A|B) = H(AB) − H(B)`, logs are natural, and nothing is assumed about `dim B`.
   - Lean side, item by item:
     - `traceDistance` is `½ Σ|λᵢ(ρ−σ)|`, which equals `T`.
     - `vonNeumannEntropy`, `matEntropy`, `binaryEntropy` and `log2` are all base 2. The inequality is homogeneous in the log base, so it reads the same in bits.
     - `partialTraceA` sums over the `A` index in the Kronecker ordering `a·dB + b` and returns `ρ_B`. So the left-hand side is `S(A|B)_ρ − S(A|B)_σ`.
     - The hypothesis `ε ≤ 1 − 1/(dA·dA)` is the paper's first branch.
     - The ℕ-cast `((dA·dA − 1 : ℕ) : ℝ)` equals `d² − 1` because `dA ≥ 2`.
     - `dB ≥ 1` is arbitrary on both sides.
     - For `ε ∈ [0,1)`, `binaryEntropy ε = h(ε)`.
   - Conclusion: take `δ := ε`. There are no mismatches: trace distance on both sides, the same ε-range, the same `d_A² − 1` constant, and the same dimension conventions.
3. **[proved]** *(The proof of Theorem 1.1 is correct.)* I re-derived each step (see Details) and found no gap. The ingredients are standard:
   - the pinching inequality,
   - operator monotonicity of `log`,
   - data processing for relative entropy under `Tr_A`,
   - trace duality against the Jordan decomposition.
4. **[proved]** *(Citation fix.)* Alhejji–Smith, "A tight uniform continuity bound for equivocation", appeared at IEEE ISIT 2020, pp. 2270–2274, doi:10.1109/ISIT44484.2020.9174350. This is the arXiv:1909.00787 journal-ref, and BCKLZ cite the same venue as their ref. [3]. The problem file had cited "IEEE Trans. Inf. Theory 66(11), 6701–6706 (2020)". The arXiv record gives no such journal version, so the reference was replaced. The problem file also said Alhejji–Smith used "optimal transport / maximal couplings". Their arXiv abstract does not say this, so the method description was removed.
5. **[heuristic]** *(Formalization cost.)* A Lean proof of `Statement` would follow the paper exactly. It needs two items that are missing from `InfoTheory.Bridge` (checked `Bridge/Quantum.lean`):
   - operator monotonicity of the matrix logarithm on positive definite matrices;
   - data processing for quantum relative entropy under partial trace.

   Everything else (pinching, trace duality, the scalar algebra) is elementary.

## Details

**Claim 3, step by step**

- *Setup.* Write `d = d_A`. Regularise `ρ, σ` toward `𝟙/(d d_B)`. This preserves `T ≤ δ`, and entropies are continuous, so we may assume `ρ, σ > 0`. Assume `0 < δ ≤ 1 − 1/d²`.
- *Pinching gives `X ≤ d 𝟙_A ⊗ X_B` for every `X ≥ 0`.* First, `X ≤ d Σᵢ PᵢXPᵢ` with `Pᵢ = |i⟩⟨i| ⊗ 𝟙`. Second, `PᵢXPᵢ = |i⟩⟨i| ⊗ Xᵢ` with `Xᵢ ≤ X_B`.
- *The comparison state.* So `σ̂ = (d 𝟙⊗σ_B − σ)/(d²−1)` is ≥ 0. It has trace `(d² − 1)/(d² − 1) = 1` and B-marginal `(d²σ_B − σ_B)/(d²−1) = σ_B`.
- *Operator sandwich for `τ = (1−δ)σ + δσ̂`.* Expanding gives `τ = (1 − d²δ/(d²−1)) σ + dδ/(d²−1) 𝟙⊗σ_B`. The first coefficient is ≥ 0 exactly when `δ ≤ 1 − 1/d²`. This gives `τ ≥ dδ/(d²−1) 𝟙⊗σ_B`. Using `σ ≤ d 𝟙⊗σ_B` gives `τ ≤ d(1−δ) 𝟙⊗σ_B`.
- *Bounds on `G`.* Put `G = −log τ + 𝟙⊗log σ_B`. By operator monotonicity of `log`, `−log(d(1−δ)) ≤ G ≤ −log(dδ/(d²−1))`. This uses `σ_B > 0` and `τ > 0`.
- *Expansion identity.* `S(A|B)_ρ − S(A|B)_σ = Tr[(ρ−σ)G] + D(σ‖τ) − D(ρ‖τ) + D(ρ_B‖σ_B)`. I expanded all eight trace terms and they cancel to `−Tr ρlogρ + Tr ρ_B log ρ_B + Tr σ log σ − Tr σ_B log σ_B`.
- *Data processing.* Since `τ_B = σ_B`, data processing under `Tr_A` gives `D(ρ_B‖σ_B) ≤ D(ρ‖τ)`.
- *Trace duality.* Write `ρ − σ = t(Δ₊ − Δ₋)` with `t = T(ρ,σ)`. Then `Tr[(ρ−σ)G] ≤ t log((d²−1)(1−δ)/δ) ≤ δ log((d²−1)(1−δ)/δ)`. The log is ≥ 0 in the range, and `t ≤ δ`.
- *Second relative entropy.* `τ ≥ (1−δ)σ` gives `D(σ‖τ) ≤ −log(1−δ)`.
- *Sum.* `δ log(d²−1) + δ log(1−δ) − δ log δ − log(1−δ) = δ log(d²−1) + h(δ)`.
- *Symmetry.* Swapping `ρ, σ` gives the absolute value.
- *Sharpness.* Take `Φ` against `(1−s)Φ + s(𝟙_{A⊗B₀} − Φ)/(d²−1)`. The two states have the same B-marginal, and the bound is attained. I re-computed this numerically (below).

**Claim 2: Core definitions used** (`lean/InfoTheory/Core/Quantum.lean`)

- `traceDistance` (l. 288): `½ · Σ|eigenvalues(ρ−σ)|`.
- `partialTraceA` (l. 255): `(b₁,b₂) ↦ Σ_a ρ(a·dB+b₁, a·dB+b₂)`.
- `vonNeumannEntropy` / `matEntropy` (ll. 27–33): `Σ negPLogP(λᵢ)` with `log2`.

## Verification

- Metadata was taken from https://arxiv.org/abs/2607.24687 and from `export.arxiv.org/api/query?id_list=2607.24687`. Both PDF versions were downloaded and read in full.
- Numerical sanity check (not a proof). The script draws random pairs `σ`, `ρ = (1−λ)σ + λτ` with random ranks. It covers `(dA,dB) ∈ {(2,1),(2,2),(2,3),(3,2),(3,3),(2,4)}`, 23,679 admissible pairs in total, using the Core index convention for the partial trace. Results:
  - The maximum of LHS/RHS was 0.9408. No violation was found.
  - The isotropic extremal pair gives LHS = RHS to 6 decimals at `ε ∈ {0.05, 0.3, 1 − 1/dA²}`. At the threshold the bound equals `2 log₂ dA`.

  Script (numpy, seed 20261128), condensed:
  ```python
  def H(r): w=np.linalg.eigvalsh(r); w=w[w>1e-15]; return -(w*np.log2(w)).sum()
  def ptA(r,dA,dB): return np.einsum('abac->bc', r.reshape(dA,dB,dA,dB))
  cond = lambda r: H(r) - H(ptA(r,dA,dB))
  # sigma, tau random (Ginibre, random rank); rho=(1-lam)*sigma+lam*tau, lam=U^3
  # eps = 0.5*sum|eig(rho-sigma)|, keep eps<=1-1/dA^2; ratio=|cond(rho)-cond(sigma)|/(eps*log2(dA^2-1)+h(eps))
  ```
- Refereeing: the arXiv record has no journal-ref (checked 2026-11-28), and a web search found no published version.
- Independent use: Cheng–Liu, arXiv:2608.04947 (5 Aug 2026), cite the theorem and recover it as the α ↑ 1 limit of their sharp Rényi bound.
- Earlier attempts: `2026-11-27-antigravity-resolution-survey.md`, Claim 1, is correct as stated, and a Verification note was added to it. Claim 1 of `2026-11-27-gemini-4-neon.md` and its literature timeline (§1) also match the sources. I did not review that file's mutual-information claims (Claims 2–6).

## Dead ends

None. This is a verification survey.

## References

- M. Berta, P. Costa Rico, G. Kossmann, L. Lami, J. A. Zeiss, "Sharp continuity of quantum conditional entropy," arXiv:2607.24687 (v1 27 Jul 2026, v2 28 Sep 2026). https://arxiv.org/abs/2607.24687
- M. Berta, L. Lami, M. Tomamichel, "Continuity of entropies via integral representations," IEEE TIT 71(3), 1896–1908 (2025); https://arxiv.org/abs/2408.15226 (equal-B-marginal case).
- K. Audenaert, B. Bergh, N. Datta, M. G. Jabbour, Á. Capel, P. Gondolf, "Continuity bounds for quantum entropies arising from a fundamental entropic inequality," IEEE TIT 71(9), 7029–7038 (2025); https://arxiv.org/abs/2408.15306 (equal-B-marginal case).
- H.-C. Cheng, P.-C. Liu, "Sharp continuity of Petz and sandwiched Rényi conditional entropies," https://arxiv.org/abs/2608.04947 (Aug 2026).
- M. A. Alhejji, G. Smith, "A tight uniform continuity bound for equivocation," IEEE ISIT 2020, pp. 2270–2274; https://arxiv.org/abs/1909.00787.
- M. M. Wilde, "Optimal uniform continuity bound for conditional entropy of classical–quantum states," QIP 19, 61 (2020); https://arxiv.org/abs/1909.01755.
- Prior attempts consulted: `2026-11-27-antigravity-resolution-survey.md`, `2026-11-27-gemini-4-neon.md`.
