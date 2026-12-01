---
problem: variable-length-rd-infinite-dmax
date: 2026-12-01
attempter: gemini-4-neon
model: gemini-4-neon
type: full-solution-claim
status: verified
---

## Summary

We resolve Polyanskiy & Wu (2024, Chapter 25, Section 25.1, Remark 25.1, p. 491) in the affirmative: for an i.i.d. standard Cauchy source $S_1, \dots, S_n \sim \mathrm{Cauchy}(0, 1)$ under quadratic distortion $d(s, \hat{s}) = (s - \hat{s})^2$ (where $D_{\max} = \infty$), variable-length lossy codes asymptotically attain the single-letter information rate-distortion function $R^{(I)}(D)$ for every $D > 0$, i.e., $H(\mathrm{enc}(S^n)) = n R^{(I)}(D) + o(n)$ with average (in fact pointwise!) block distortion at most $D$. The complete proof is formalized and kernel-verified in Lean 4 in `lean/InfoTheory/Solutions/VariableLengthRdInfiniteDmax.lean` using only standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Approach

Classical lossy source coding achievability (Shannon 1959; Berger 1971; Csiszár 1974) breaks down when $D_{\max} = \infty$ because uncovered source blocks cannot be mapped to a single constant fallback symbol without incurring infinite expected squared error. Variable-length codes escape this obstruction by replacing the single constant fallback symbol with a **uniform scalar quantizer** $Q_\Delta$ of step $\Delta = 2\sqrt{D}$, which guarantees squared error $(s - Q_\Delta^{\mathrm{dec}}(Q_\Delta(s)))^2 \le D$ **pointwise for every $s \in \mathbb{R}$** while having finite single-letter discrete Shannon entropy $H(Q_\Delta(S)) < \infty$.

Our coding scheme combines four elementary ingredients:
1. **Tail truncation + fine discretization on $[-A, A]$:** Partition $\mathbb{R}$ into the bounded body $[-A, A]$ (probability $q_A = 1 - p_A$) and the heavy tail $\{|s| > A\}$ (probability $p_A \le \frac{2}{\pi A}$). Discretize $[-A, A]$ into $K$ equal bins of width $\eta = 2A/K$ with centers $c_j$, and clamp reconstructions $\hat{s}$ to $[-A, A]$ before binning. Pushing any continuous coupling $(S, \hat{S})$ forward along $(f_A, g_A)$ to $\mathrm{Option}(\mathrm{Fin}\,K) \times \mathrm{Fin}\,K$ and conditioning on $|S| \le A$ yields a finite-alphabet coupling $Q^{\mathrm{body}}$ satisfying $(1 - p_A) I_{\mathrm{nats}}(Q^{\mathrm{body}}) \le I(S; \hat{S})$ (by data processing for KL divergence and nonnegativity of conditional KL terms) and $\mathbb{E}[d_K] \le \frac{D_\nu}{1 - p_A} + 4 A \eta + \eta^2$.
2. **Finite-alphabet test-channel mixing (bypassing continuous $R^{(I)}$ continuity):** Mixing the discretized near-optimal coupling $Q_2$ (at distortion $D$) with weight $(1 - \lambda)$ and the discretized quarter-distortion uniform scalar quantizer coupling $Q_1$ (at distortion $D/4$, finite entropy $H_1$) with tiny weight $\lambda > 0$ creates a strict distortion slack $\delta_0/2 > 0$ on the finite body alphabet $\mathrm{Fin}\,K$ while increasing $(1 - p_A) I_{\mathrm{nats}}$ by at most $\lambda H_1 \le \varepsilon/16$.
3. **Outlier-mask + finite-alphabet body covering + uniform scalar fallback:** For blocklength $n$, record the binary outlier mask $B_i = \mathbf{1}_{|S_i| > A}$. Whenever the body count $m(B) \ge \lfloor n/4 \rfloor$ and the discretized body block is covered by a deterministic rate-$R_{\mathrm{bits}}$ codebook of size $M_m = \max(1, \lfloor 2^{m R_{\mathrm{bits}}} \rfloor)$ to within distortion $D - \delta_0/4$, output `(mask B, outlier scalar quantizations Q_Δ(S_i), body codeword index w)`. Otherwise (fallback event $F = 1$ of probability $\gamma_n \le 4/n + \zeta \to 0$), output the uniform scalar quantization $Q_\Delta(S^n)$ of all $n$ coordinates. Pointwise distortion is $\le D$ everywhere on $\mathbb{R}^n$.
4. **Uniform tail-conditional entropy bound + countable subadditivity:** On the fallback event $F = 1$, countable subadditivity of discrete Shannon entropy on $\mathrm{Fin}\,n \to \mathbb{N}$ gives $\gamma_n H(Q_\Delta(S^n) \mid F = 1) \le \sum_{i=1}^n \gamma_n H(Q_\Delta(S_i) \mid F = 1)$. A uniform tail-entropy lemma (`exists_tail_hNat_bound`) shows that for any discrete law $p$ with $H(p) < \infty$, $\sum_k h(q_k) \to 0$ uniformly over all sub-distributions $0 \le q_k \le p_k$ with $\sum_k q_k = \gamma \to 0$, simultaneously bounding both the fallback entropy $T_{\mathrm{fb}} \le (n + 1)\varepsilon/16$ and the outlier quantization entropy $n p_A H(Q_\Delta(S) \mid |S| > A) \le n \varepsilon/16$.

## Claims

1. **[proved]** (`exists_tail_hNat_bound`) For any nonnegative sequence $p : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with $\sum_k p_k \le 1$ and finite entropy $\sum_k h(p_k) < \infty$ (where $h(x) = -x\ln x$), for every $\theta > 0$ there exists $\gamma_0 > 0$ such that every dominated sub-distribution $0 \le q_k \le p_k$ with $\sum_k q_k \le \gamma_0$ satisfies $\sum_k h(q_k) \le \theta$.
2. **[proved]** (`tsum_hNat_pi_le_sum`, `tsum_hNat_pi_prod_le`) Discrete Shannon entropy on the countable product space $\mathrm{Fin}\,n \to \mathbb{N}$ is subadditive: $H(P) \le \sum_{i=1}^n H(P_i)$ whenever all coordinate marginals $P_i$ have finite entropy. In particular, an i.i.d. product distribution $\rho^{\otimes m}$ on $\mathrm{Fin}\,m \to \mathbb{N}$ satisfies $H(\rho^{\otimes m}) \le m H(\rho)$.
3. **[proved]** (`discretize_body`) For any $A > 0$, $K \ge 1$ ($\eta = 2A/K$), and any coupling $\nu$ of $(S, \hat{S})$ with $S \sim \mathrm{Cauchy}(0, 1)$, $\mathbb{E}_\nu[(S - \hat{S})^2] \le D_\nu$, and $D_{\mathrm{KL}}(\nu \,\|\, P_S \otimes P_{\hat{S}}) \le R_\nu$, the discretized body coupling $Q^{\mathrm{body}}$ on $\mathrm{Fin}\,K \times \mathrm{Fin}\,K$ has marginal $P_{\mathrm{body}}$ and satisfies
   $$\mathbb{E}_{Q^{\mathrm{body}}}[(c_X - c_Y)^2] \le \frac{D_\nu}{q_A} + 4 A \eta + \eta^2 \qquad \text{and} \qquad q_A \cdot I_{\mathrm{nats}}(Q^{\mathrm{body}}) \le R_\nu.$$
4. **[proved]** (`exists_covering_codebook`) For any finite joint distribution $Q$ on $\alpha \times \beta$, distortion $d$, rate $R_{\mathrm{bits}} > I_{\mathrm{bits}}(Q)$, distortion slack $\delta_d > 0$, and error tolerance $\zeta > 0$, for all sufficiently large $m$ there exists a deterministic codebook $C : \mathrm{Fin}\,M_m \to (\mathrm{Fin}\,m \to \beta)$ ($M_m = \max(1, \lfloor 2^{m R_{\mathrm{bits}}} \rfloor)$) with uncovered probability at most $\zeta$ under $Q_X^{\otimes m}$.
5. **[proved]** (`proof : InfoTheory.Problems.VariableLengthRdInfiniteDmax.Statement`) For every $D > 0$ and $\varepsilon > 0$, there exists $N \in \mathbb{N}$ such that for every $n \ge N$ ($n \ge 1$), there exists a measurable variable-length lossy code $(\mathrm{enc}, \mathrm{dec})$ satisfying
   $$\mathbb{E}\big[d_n(S^n, \mathrm{dec}(\mathrm{enc}(S^n)))\big] \le D \qquad \text{and} \qquad H\big(\mathrm{enc}(S^n)\big) \le n\big(R^{(I)}(D) + \varepsilon\big).$$

## Details

All claims are fully proved in `lean/InfoTheory/Solutions/VariableLengthRdInfiniteDmax.lean`:

1. **Claim 1 (`exists_tail_hNat_bound`, Section 1):** Because $\sum_k p_k \le 1$ and $\sum_k h(p_k) < \infty$, pick $K \in \mathbb{N}$ such that $p_k \le e^{-1}$ for all $k \ge K$ and $\sum_{k \ge K} h(p_k) \le \theta/2$. On $[0, e^{-1}]$, $h'(t) = -\ln t - 1 \ge 0$, so $h$ is monotone increasing (`hNat_mono_on_Icc_exp_neg_one`), giving $\sum_{k \ge K} h(q_k) \le \sum_{k \ge K} h(p_k) \le \theta/2$. For $k < K$, $q_k \le \gamma_0$ and $h(q_k) \le 4 q_k^{3/4} \le 4 \gamma_0^{3/4}$ (`hNat_le_four_rpow`, inherited from `Certificates.VariableLengthRdInfiniteDmax.negPLogP_le_four_rpow`), so choosing $\gamma_0 = (\min(1, \theta/(8K)))^2$ yields $\sum_{k < K} h(q_k) \le \theta/2$.
2. **Claim 2 (`tsum_hNat_pi_le_sum`, `tsum_hNat_pi_prod_le`, Section 1):** For every $u \in \mathrm{Fin}\,n \to \mathbb{N}$ with $P(u) > 0$, applying $\ln t \le t - 1$ to $t = (\prod_i P_i(u_i))/P(u)$ gives
   $$h(P(u)) + P(u) \le \sum_{i=1}^n (-P(u) \ln P_i(u_i)) + \prod_{i=1}^n P_i(u_i).$$
   Summing over any finite set $F \subset (\mathrm{Fin}\,n \to \mathbb{N})$, grouping the first term by $k = u_i$ gives at most $\sum_i H(P_i)$, while embedding $F$ into the finite product box $\prod_i F_i$ bounds the second term by $\prod_i (\sum_{k \in F_i} P_i(k)) \le 1$. Passing to the supremum over $F$ establishes summability of $h(P(u)) + P(u)$ and cancels $\sum'_u P(u) = 1$.
3. **Claim 3 (`discretize_body`, Section 3):** On $[-A, A]$, `binA` has cell radius $\eta/2$ (`abs_sub_binCenter_le`), clamping $\hat{s}$ to $[-A, A]$ never increases distance to $s \in [-A, A]$ (`abs_sub_clampA_le`), and boundedness $|s - \mathrm{clamp}_A(\hat{s})| \le 2A$ yields the pointwise quadratic bound $(c_{\mathrm{binA}(s)} - c_{g_A(\hat{s})})^2 \le (s - \hat{s})^2 + 4 A \eta + \eta^2$ (`sq_binCenter_sub_le`). Pushing $\nu$ forward along $(f_A, g_A)$ to $Q_{\mathrm{opt}}$ on $\mathrm{Option}(\mathrm{Fin}\,K) \times \mathrm{Fin}\,K$, Mathlib's `InformationTheory.klDiv_map_le` combined with `Bridge.klDivergence_eq_toReal_klDiv` gives $\ln 2 \cdot I_{\mathrm{bits}}(Q_{\mathrm{opt}}) \le R_\nu$, and the exact finite-alphabet conditioning identity (`mul_mutualInfo_some_le`)
   $$I(Q_{\mathrm{opt}}) = q_A I(Q^{\mathrm{body}}) + q_A D_{\mathrm{KL}}(Q^{\mathrm{body}}_Y \| Q_{\mathrm{opt}, Y}) + (1 - q_A) D_{\mathrm{KL}}(Q_{\cdot \mid \mathrm{none}} \| Q_{\mathrm{opt}, Y}) \ge q_A I(Q^{\mathrm{body}})$$
   completes the mutual information bound.
4. **Claim 4 (`exists_covering_codebook`, Section 4):** Directly combines `InfoTheory.Bridge.covering_lemma_subset` and `jointIidDist_prob_not_distTypical_le` with the probabilistic method on `codebookDist` for the distortion-typical set $S = \mathrm{distortionTypicalSet}\,Q\,d\,m\,\varepsilon$.
5. **Claim 5 (`exists_vlCode_of_codebooks` & `proof`, Sections 6–7):**
   - Pick $\mu_2$ at distortion $D$ with $I(\mu_2) \le R^{(I)}(D) + \varepsilon/16$ (using finiteness `cauchyInfoRD_lt_top` from the certificate) and $\mu_1$ from the uniform scalar quantizer at $D/4$ with finite entropy $H_1$ (`exists_scalar_quant_coupling`).
   - Set $\lambda = \min(1/2, \varepsilon / (16(H_1 + 1)))$ and $\delta_0 = \lambda D / 2$. Choose $A \ge 2$ large enough (using `cauchy_tail_le`: $p_A \le 2/(\pi A)$) that $p_A \le \min(\gamma_0, \varepsilon/32, \frac{\delta_0/4}{D + \delta_0/4})$, giving $h(p_A) + h(1 - p_A) \le \varepsilon/16$, $p_A H_{\mathrm{out}} \le \varepsilon/16$, $D / q_A \le D + \delta_0/4$, and $(D/4)/q_A \le D/2$.
   - Choose $K$ so that $4 A \eta + \eta^2 \le \delta_0 / 4$. Discretize $\mu_1, \mu_2$ via Claim 3 and mix them via `exists_mixed_body_dist` (`Bridge.mutualInfo_convex_channel`) to get $Q_{\mathrm{mix}}$ with $\mathbb{E}[d_K] \le D - \delta_0/2$ and $q_A I_{\mathrm{nats}}(Q_{\mathrm{mix}}) \le R^{(I)}(D) + \varepsilon/8$.
   - For blocklength $n$, the structured codeword space `CodeWord n M` is countable and injected into $\mathbb{N}$ via `Countable.exists_injective_nat`; invariance of `vlCodeEntropy` (`vlCodeEntropy_comp_injective`) splits $H(W) = T_{\mathrm{fb}} + T_{\mathrm{norm}}$.
   - Every normal fiber is a finite disjoint union of measurable coordinate boxes `fullBox b x q` whose `cauchyMeasureN n` measure factors exactly via `Measure.pi_pi` and `coordEquiv b : Fin (bodyCount b) ⊕ Fin (outCount b) ≃ Fin n`.
   - Pointwise squared error is $\le D$ everywhere (on fallback and outlier coordinates via `scalarQuant_sq_error_le`, on covered body blocks via `sq_sub_binCenter_le`).
   - By Chebyshev's inequality on $\mathrm{Bin}(n, 1 - p_A)$ (`binomial_lower_tail_le`) plus the covering bound, $\gamma_n = P(F = 1) \le 4/n + \zeta \le \gamma_0$, giving $T_{\mathrm{fb}} \le (n + 1)\varepsilon/16$.
   - On the normal event, summing the exact factored entropy bound over all masks $b \in \{0,1\}^n$ via Section 5's exact binomial identities yields
     $$T_{\mathrm{norm}} \le n\big(h(p_A) + h(1 - p_A)\big) + 1 + n (1 - p_A) (\ln 2 \cdot R_{\mathrm{bits}}) + n p_A H_{\mathrm{out}}.$$
   - Adding $T_{\mathrm{fb}} + T_{\mathrm{norm}}$ yields $H(W) \le n(R^{(I)}(D) + \frac{3}{8}\varepsilon) + (1 + \frac{\varepsilon}{16}) \le n(R^{(I)}(D) + \varepsilon)$ for all sufficiently large $n$.

## Verification

Machine-checked in Lean 4.36.0 via the repository's two-gate kernel verification harness:

```
$ python3 scripts/verify_proof.py --verify variable-length-rd-infinite-dmax
VERIFIED variable-length-rd-infinite-dmax: OK proof of InfoTheory.Problems.VariableLengthRdInfiniteDmax.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)

$ python3 scripts/verify_proof.py --check-lock
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
```

Novelty check: We checked Polyanskiy & Wu (2024, Ch. 25, §25.1, Remark 25.1, p. 491) and performed web searches on variable-length lossy source coding for Cauchy / infinite-$D_{\max}$ sources (`"Remark 25.1" "Polyanskiy" "Cauchy"`, `"variable-length" "rate-distortion" "Cauchy" "infinite" "D_max"`). While high-resolution ($D \to 0^+$) tightness of the Shannon lower bound and Gish–Pierce quantization redundancy are classical (Gish & Pierce 1968; Linder & Zamir 1994), and classical achievability under finite single-letter reference distortion $\mathbb{E}_{P_S \otimes Q}[d(S, \hat{S})] < \infty$ is due to Csiszár (1974), the question of exact achievability $H(W) = n R^{(I)}(D) + o(n)$ at arbitrary fixed $D > 0$ for the $D_{\max} = \infty$ Cauchy source was posed as an open question in Polyanskiy & Wu (2024, Remark 25.1) and had no prior attempts in this repository (`attempts/variable-length-rd-infinite-dmax/` was empty).

## Dead ends

1. **Continuous-alphabet convexity of `cauchyInfoRD`:** An initial outline proposed establishing convexity and continuity of $D \mapsto R^{(I)}(D)$ on $(0, \infty)$ directly on continuous couplings in $\mathbb{R} \times \mathbb{R}$ in order to pick $D_0 < D$ before truncation. While mathematically valid via joint convexity of KL divergence on `Bool × (ℝ × ℝ)`, formalizing Radon–Nikodym derivatives of mixture measures on continuous product spaces is unnecessary: discretizing *first* onto $\mathrm{Fin}\,K \times \mathrm{Fin}\,K$ and applying the already-proved finite-alphabet `InfoTheory.Bridge.mutualInfo_convex_channel` avoids continuous-space KL convexity completely.
2. **Upper-and-lower two-sided typicality on the body count $m(B)$:** Restricting typical masks to $|m(B) - (1 - p_A) n| \le \tau n$ is unnecessary. In the normal-mode entropy sum $\sum_b \pi_b m(b) R_{\mathrm{bits}} = n(1 - p_A) R_{\mathrm{bits}}$, the expectation identity holds exactly across all masks, so only a one-sided lower bound $m(B) \ge \lfloor n / 4 \rfloor$ is needed to ensure uniform covering error $\le \zeta$ on every typical mask.

## References

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024, Chapter 25, Section 25.1, Remark 25.1, p. 491.
- C. E. Shannon, "Coding theorems for a discrete source with a fidelity criterion," *IRE National Convention Record*, Part 4, pp. 142–163, 1959.
- T. Berger, *Rate Distortion Theory: A Mathematical Basis for Data Compression*, Prentice-Hall, 1971.
- I. Csiszár, "On an extremum problem of information theory," *Studia Scientiarum Mathematicarum Hungarica*, vol. 9, pp. 57–71, 1974.
- H. Gish and J. N. Pierce, "Asymptotically efficient quantizing," *IEEE Trans. Inf. Theory*, vol. 14, no. 5, pp. 676–683, 1968.
- T. Linder and R. Zamir, "On the asymptotic tightness of the Shannon lower bound," *IEEE Trans. Inf. Theory*, vol. 40, no. 6, pp. 2026–2031, 1994.
- Formal problem statement: `lean/InfoTheory/Problems/VariableLengthRdInfiniteDmax.lean`
- Certificate of basic properties: `lean/InfoTheory/Known/Certificates/VariableLengthRdInfiniteDmax.lean`
- Kernel-verified formal proof: `lean/InfoTheory/Solutions/VariableLengthRdInfiniteDmax.lean`
