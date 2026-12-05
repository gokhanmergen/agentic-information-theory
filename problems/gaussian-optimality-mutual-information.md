---
id: gaussian-optimality-mutual-information
title: Gaussian Optimality for Multi-Branch Vector Information Bottleneck Functionals
summary: Under a covariance limit, does a Gaussian maximize β times a signal's entropy minus the entropies of that signal after passing through two Gaussian noise channels? Yes: this follows from a known 2018 theorem of Liu, Courtade, Cuff and Verdú on Gaussian optimality.
status: solved-externally
category: entropy-inequalities
posed_by: Venkat Anantharam, Varun Jog, and Chandra Nair; Thomas A. Courtade
posed_year: 2016
tags: [entropy-inequalities, gaussian-optimality, information-bottleneck, brascamp-lieb]
lean_module: InfoTheory.Problems.GaussianOptimalityMutualInformation
lean_file: lean/InfoTheory/Problems/GaussianOptimalityMutualInformation.lean
formal_status: statement-true
formal_status_note: "Published Gaussian extremality implies the frozen two-branch statement. Liu–Courtade–Cuff–Verdú, author v3 Corollary 16 and Theorem 11, apply with c_j = 1/beta and c_0 = 0. Centering converts the covariance constraint to the frozen second-moment constraint. Only the scalar subcase has local Lean coverage."
---

## Statement

Let $d \ge 1$, let $g_1, g_2$ be two centered non-degenerate multivariate Gaussian densities on $\mathbb{R}^d$, let $K \in \mathbb{R}^{d \times d}$ be a symmetric positive-definite covariance bound, and let $\beta \in (1, 2)$. Consider the constrained differential-entropy functional
$$\Phi_{\beta, g_1, g_2}(f) := \beta\, h(f) - h(f * g_1) - h(f * g_2)$$
over all probability densities $f$ on $\mathbb{R}^d$ satisfying the covariance constraint $\mathrm{Cov}(f) \preceq K$ (i.e., $\mathbb{E}_{X \sim f}[\langle v, X \rangle^2] \le v^\top K v$ for all $v \in \mathbb{R}^d$).

**Conjecture (Multi-Branch Gaussian Optimality).** For every dimension $d \ge 1$, every pair of centered Gaussian densities $g_1, g_2$ on $\mathbb{R}^d$, every positive-definite covariance bound $K$, and every $\beta \in (1, 2)$, the supremum of $\Phi_{\beta, g_1, g_2}(f)$ over all densities $f$ with $\mathrm{Cov}(f) \preceq K$ is achieved by a centered Gaussian density $f^*$ with $\mathrm{Cov}(f^*) \preceq K$:
$$\sup_{\mathrm{Cov}(f) \preceq K} \big(\beta\, h(f) - h(f * g_1) - h(f * g_2)\big) \;=\; \sup_{\substack{f^* \text{ centered Gaussian} \\ \mathrm{Cov}(f^*) \preceq K}} \big(\beta\, h(f^*) - h(f^* * g_1) - h(f^* * g_2)\big).$$

## Background

A central theme of continuous network information theory and geometric functional analysis is **Gaussian optimality**: identifying which linear combinations of differential entropies (or mutual informations) subject to covariance constraints are extremized by Gaussian distributions. For single-branch functionals of the form $h(f * g_1) - \beta h(f)$ (or equivalently $\sup_{U - X - Y} [I(U; Y) - \beta I(U; X)]$, the Gaussian Information Bottleneck of Chechik–Globerson–Tishby–Weiss 2005) and two-receiver Gaussian broadcast / wiretap differences $h(f * g_1) - h(f * g_2)$, Geng and Nair (2014) established Gaussian optimality via the **doubling trick** (inspired by Lieb's 1990 proof of Gaussian extremizability for Brascamp–Lieb inequalities).

Liu, Courtade, Cuff, and Verdú (2018) and Anantharam, Jog, and Nair (2022) embedded these results into a unified **entropic forward–reverse Brascamp–Lieb** framework. The catalog originally said that the doubling argument fails for two negative-sign convolutions, $\beta h(f) - h(f * g_1) - h(f * g_2)$, when the noise covariances of $g_1$ and $g_2$ do not commute. **That claim is wrong (catalog correction 2026-11-28).** Liu–Courtade–Cuff–Verdú proved Gaussian optimality, via doubling, for $h(X) - \sum_j c_j h(Y_j)$ under a covariance constraint. Their result covers any positive weights $c_j$ and any non-degenerate linear Gaussian channels $Y_j = B_j X + W_j$, with no commutativity assumption. See "What is known".

## What is known

- **The formalized question is a known theorem (Liu–Courtade–Cuff–Verdú; found 2026-11-28).**
  - *Their result.* arXiv:1702.06260v3, §VI-A. Corollary 16 concerns $F_0(P_X) = h(X) - \sum_j c_j h(Y_j) - c_0 \mathrm{Tr}[M\Sigma_X]$; Theorem 11 is the conditional version with an auxiliary $U$, from which Corollary 16 follows. Here each $c_j > 0$ and each $Q_{Y_j|X}$ is a non-degenerate Gaussian channel. In the nondegenerate setting with a positive-definite covariance upper bound, the supremum is attained by a Gaussian, uniquely up to translation. *(Independent second opinion 2026-11-28 agrees, including attainment and the absence of any commutativity hypothesis: `attempts/gaussian-optimality-mutual-information/2026-11-28-claude-opus-5-5-second-opinion.md`.)*
  - *Why it settles the Statement.* Take $Y_j = X + Z_j$, $c_j = 1/\beta$, $c_0 = 0$ and $\Sigma = K$. Then $\beta F_0$ is exactly the catalog functional. A centred maximizer meets the Lean second-moment constraint $E[XX^\top] \preceq K$. Every Lean-admissible $f$ has $\mathrm{Cov} \preceq K$, so it is feasible for Corollary 16. Hence the Lean `Statement` holds for every $\beta > 0$, not only $\beta \in (1,2)$.
  - *Details.* See `attempts/gaussian-optimality-mutual-information/2026-11-28-claude-opus-5-5-lccv-known-theorem.md`.
- **Single-branch Gaussian Information Bottleneck (Chechik–Globerson–Tishby–Weiss, 2005; Geng–Nair, 2014):** For $\sup_{\mathrm{Cov}(f) \preceq K} (\beta h(f) - h(f * g_1))$ with $\beta \ge 1$ (and for $h(f * g_1) - h(f * g_2)$), Gaussian optimality is completely proved via Lieb's doubling method and channel-enhancement arguments (Weingarten–Steinberg–Shamai 2006; Liu–Viswanath 2007).
- **Forward–reverse Brascamp–Lieb duality (Liu–Courtade–Cuff–Verdú, 2018; Anantharam–Jog–Nair, 2022):** Establishes Gaussian optimality for unconstrained Brascamp–Lieb data satisfying the Bennett–Carbery–Christ–Tao scaling and finiteness conditions, and clarifies when doubling arguments succeed or fail under covariance constraints.
- **Scalar case $d = 1$ (true, elementary):** By the EPI, $h(X + Z_j) \ge \tfrac12\log(e^{2h(X)} + 2\pi e\sigma_j^2)$ with equality for Gaussian $X$, so $\Phi(f) \le \psi(h(f))$ where $\psi$ is the value at the Gaussian with the same entropy; by max-entropy that Gaussian has variance $e^{2h(f)}/(2\pi e) \le K$, and $\psi$ is continuous with $\psi \to -\infty$ as $h \to -\infty$, so the supremum is attained by a centered Gaussian. *(Catalog correction 2026-11-27: this holds for all parameters, not only "certain regimes".)* In $d \ge 2$ this EPI argument breaks down, because EPI equality needs a Gaussian proportional to the noise covariance, which need not satisfy $\mathrm{Cov} \preceq K$. The general case in every $d$ is nonetheless covered by Liu–Courtade–Cuff–Verdú (first bullet).
- **AJN (2022) does not cover it** (but LCCV does, see the first bullet): Anantharam–Jog–Nair prove Gaussian extremality for $\sum_i d_i h(X_i) - \sum_j c_j h(A_j X)$ over independent components with *no* covariance constraint and *free* (not fixed) components, so fixed Gaussian noises $g_1, g_2$ plus the constraint $\mathrm{Cov} \preceq K$ fall outside their theorem.
- **Related multi-terminal problems:** Counterexamples to naive Gaussian optimality are known for some *non-convex* multi-terminal functionals (such as certain three-receiver broadcast or interference regions), making the exact boundary between Gaussian-optimal and non-Gaussian-optimal mutual-information functionals a subtle open question.

## Formal statement and certificate

- **Lean statement** (`Problems/GaussianOptimalityMutualInformation.lean`) quantifies over all
  dimensions `d ≥ 1`, centered Gaussian noises `g₁, g₂` (`IsCenteredGaussian`), positive-definite
  `K`, `β ∈ (1, 2)`, using the `Core` objects `Density d`, `diffEntropy`, `densityConv`; the
  inner `∀ f` requires finite entropies of `f, f * g₁, f * g₂`, finite second moment, and
  `E[⟨v, X⟩²] ≤ vᵀ K v`. Same objects as `Bridge.Gaussian` / `Bridge.EntropyPower` in `d = 1`
  (no translation lemma needed).
- **Certificate** (`Known/Certificates/GaussianOptimalityMutualInformation.lean`):
  - `statement_d_one : SliceAt 1` — **the scalar case is machine-checked**: EPI
    (`Bridge.entropyPower_awgnOutput_ge`) + Gaussian max-entropy (`Bridge.diffEntropy_le_gaussian`)
    + compactness of `ψ` on `(0, K₀₀]`; maximizer `N(0, p₀)`. With
    `statement_iff_forall_slice : Statement ↔ ∀ d ≥ 1, SliceAt d`, this is one slice only and
    does **not** prove `Statement`;
  - `isCenteredGaussian_one_iff` (in `d = 1` the Gaussian predicate is exactly `N(0, v)`),
    `hasSecondMomentLe_one_iff`;
  - non-junk: `gaussian_value` (Gaussian input gives the finite value
    `ψ(p) = (β/2) log 2πe p - ½ log 2πe(p+v₁) - ½ log 2πe(p+v₂)`), `gaussian_feasible` (it meets
    every hypothesis of the inner `∀ f`), `isCenteredGaussian_standard` and
    `identity_admissible` (hypotheses satisfiable in every `d`).
- **Not certified:** anything in `d ≥ 2`.
- **Defect (2026-11-28): the Statement is a known theorem** (LCCV, Corollary 16; see above), so
  the entry is marked `status: solved`, `formal_status: statement-true`.
  - *Lean proof.* A proof for `d ≥ 2` needs three things the library lacks: the doubling
    argument, existence of maximizers under the covariance constraint, and a Gaussian
    characterization.
  - *Recommendation for the `Known/` owner.* Do not prove `statement_true` until that
    infrastructure exists. If the catalog wants an open multi-branch question here, it must be a
    functional outside LCCV's class, for example one with a positive-weight noisy term
    `+h(f * g)`. No such question was found posed in the literature.

## Literature and scope audit

Corollary 16 of the author version gives Gaussian attainment of the unconditional objective under a covariance upper bound for non-degenerate Gaussian channels. With two identity-plus-noise channels, positive-definite noises and $c_j=1/\beta$, multiplication by $\beta>0$ gives the frozen entropy functional. Any admissible second moment bound implies the covariance bound. Translation changes neither the input entropy nor either convolution entropy, so a maximizing Gaussian can be centered and is then admissible for the frozen second-moment constraint. A positive-definite bound permits a full-rank Gaussian, and a singular Gaussian has input differential entropy $-\infty$ while the noisy outputs have finite entropy. This covers every frozen $d\ge1$ and $1<\beta<2$, including noncommuting covariances. The theorem concerns this entropy objective. Additional non-Gaussian channel models or operational bottleneck characterizations require separate arguments.

[Liu–Courtade–Cuff–Verdú, author v3](https://arxiv.org/pdf/1702.06260v3)

[Audit record](../attempts/gaussian-optimality-mutual-information/2026-12-05-sol-lit-audit.md)

## References

- Y. Geng and C. Nair, "The capacity region of the two-receiver Gaussian vector broadcast channel with private and common messages," *IEEE Trans. Inf. Theory*, 60(4):2087–2104, 2014.
- J. Liu, T. A. Courtade, P. Cuff, and S. Verdú, "Information-theoretic perspectives on Brascamp–Lieb inequality and its reverse," arXiv:1702.06260v3 (Dec 2017), Theorem 11, Corollary 16. (The IEEE TIT 64(4) citation formerly listed here was not verified.)
- V. Anantharam, V. Jog, and C. Nair, "Unifying the Brascamp–Lieb inequality and the entropy power inequality," *IEEE Trans. Inf. Theory*, 68(12):7665–7684, 2022.
- G. Chechik, A. Globerson, N. Tishby, and Y. Weiss, "Information bottleneck for Gaussian variables," *J. Mach. Learn. Res.*, 6:165–188, 2005.
- T. Liu and P. Viswanath, "An extremal inequality motivated by multiterminal information-theoretic problems," *IEEE Trans. Inf. Theory*, 53(5):1839–1851, 2007.
- E. H. Lieb, "Gaussian kernels have only Gaussian maximizers," *Invent. Math.*, 102:179–208, 1990.
