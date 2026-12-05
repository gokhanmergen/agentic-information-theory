---
id: mmse-dimension-single-crossing
title: Matrix-SNR Single-Crossing Inequality and MMSE Dimension for Non-Gaussian Vectors
summary: Compare the estimation error for a non-Gaussian vector signal in Gaussian noise with a Gaussian reference. If the non-Gaussian error is smaller at one matrix signal-to-noise ratio, does that persist at every larger one? Yes: a short known argument settles the formalized version.
status: partially-solved
formal_status: statement-true
formal_status_note: "Reeves–Pfister–Dytso (ISIT 2018), Lemma 5 and Theorem 2, imply frozen matrix single crossing, including degenerate finite supports by approximation with comparator slack. The in-repo Cantor paper addresses a separate scalar subproblem. General singular laws remain open."
category: statistical-info-theory
posed_by: Dongning Guo, Shlomo Shamai (Shitz), and Sergio Verdú; Yihong Wu and Sergio Verdú
posed_year: 2005
tags: [i-mmse, mmse-dimension, single-crossing, gaussian-channels, estimation-theory]
lean_module: InfoTheory.Problems.MmseDimensionSingleCrossing
lean_file: lean/InfoTheory/Problems/MmseDimensionSingleCrossing.lean
---

## Statement

Consider estimating a $d$-dimensional random vector $X \in \mathbb{R}^d$ (with finite second moment) observed through a linear additive Gaussian noise channel $Y = H X + Z$, where $H \in \mathbb{R}^{d \times d}$ has matrix SNR $S = H^\top H \succeq 0$ and $Z \sim \mathcal{N}(0, I_d)$ is independent standard Gaussian noise. Let
$$
\mathbf{E}_X(S) := \mathbb{E}\big[(X - \mathbb{E}[X \mid H X + Z])(X - \mathbb{E}[X \mid H X + Z])^\top\big]
$$
denote the $d \times d$ MMSE covariance matrix. For a Gaussian reference vector $X_G \sim \mathcal{N}(0, J^{-1})$ with positive definite precision matrix $J \succ 0$, $\mathbf{E}_{X_G}(S) = (J + S)^{-1}$.

This entry records two closely linked estimation-theoretic questions arising from the I-MMSE
framework. The matrix implication and the universal existence question have answers. The general characterization in the second question remains open.

1. **Matrix-SNR single crossing (open question of Bustin–Payaró–Palomar–Shamai 2012/2013; formalized in Lean; answered by Reeves–Pfister–Dytso 2018):** For any dimension $d \ge 2$, any non-Gaussian vector input $X \in \mathbb{R}^d$, any Gaussian reference precision matrix $J \succ 0$, and any pair of SNR matrices $S_1 \succeq S_0 \succeq 0$ in the Loewner positive-semidefinite order, does
$$
\mathbf{E}_X(S_0) \preceq (J + S_0)^{-1} \implies \mathbf{E}_X(S_1) \preceq (J + S_1)^{-1} \quad ?
$$
2. **MMSE Dimension Existence and Equality with Rényi Information Dimension (Wu–Verdú 2011; answered negatively for the Cantor distribution):** For a general scalar or vector distribution $X$ (such as the singular middle-thirds Cantor distribution), determine whether the MMSE dimension $D(X) := \lim_{\gamma \to \infty} \gamma \, \operatorname{mmse}(X, \gamma)$ exists whenever the Rényi information dimension $d_R(X)$ exists, and characterize when $\underline{D}(X) = \overline{D}(X) = d_R(X)$.

## Background

Guo, Shamai, and Verdú (2005) discovered the fundamental I-MMSE identity $\frac{d}{d\gamma} I(X; \sqrt{\gamma} X + Z) = \frac{1}{2} \operatorname{mmse}(X, \gamma)$, forging a deep bridge between Shannon theory and Bayesian estimation. In scalar Gaussian channels, Guo, Wu, Shamai, and Verdú (2011) proved the celebrated **single-crossing property**: the MMSE curve of any non-Gaussian input $X$ can cross the MMSE curve of a Gaussian input at most once, from above to below, yielding short, conceptual proofs of the Entropy Power Inequality and Gaussian broadcast converses.

Extending single-crossing to general vector channels with non-commuting matrix SNRs $S_1 \succeq S_0$ — and resolving the high-SNR MMSE dimension of singular distributions (Wu–Verdú 2011) — were natural questions for MIMO Gaussian network information theory and high-SNR estimation theory. The existence question for specific singular laws and the general characterization have different scopes.

## What is known

- **Scalar single-crossing ($d = 1$):** Guo, Wu, Shamai, and Verdú (2011) proved that $\gamma \mapsto \frac{1}{\operatorname{mmse}(X, \gamma)} - \gamma$ is nondecreasing for all scalar inputs $X$, establishing the exact scalar single-crossing property.
- **Ray-wise vector single-crossing:** Bustin, Payaró, Palomar, and Shamai (2013) proved single-crossing properties for parallel MIMO channels (with respect to snr for $H = I$, per diagonal element of the MMSE matrix, and per eigenvalue for an arbitrary Gaussian reference). Their arXiv v1 (1203.5638), §VI, closes with: "An open question is: can we extend the 'single crossing point' property to the general MIMO channel?" (checked 2026-12-01).
- **Matrix single crossing for general $S_1 \succeq S_0$ (Reeves–Pfister–Dytso, ISIT 2018):** for $\operatorname{Cov}(X) \succ 0$ the effective Fisher information matrix $K_X(S) := \mathbf{E}_X(S)^{-1} - S$ is Loewner-monotone (Lemma 5, $K_X(0) = \operatorname{Cov}(X)^{-1}$, $K_X(S) \to J(X)$), and Theorem 2 gives $(K_X(T)+S)^{-1} \preceq \mathbf{E}_X(S) \preceq (K_X(R)+S)^{-1}$ for $R \preceq S \preceq T$, which the authors call "a matrix generalization of the single-crossing property". With $R = S_0$, $S = S_1$: the hypothesis $\mathbf{E}_X(S_0) \preceq (J+S_0)^{-1}$ means $K_X(S_0) \succeq J$, so $\mathbf{E}_X(S_1) \preceq (K_X(S_0)+S_1)^{-1} \preceq (J+S_1)^{-1}$. This is the frozen Lean statement (for finite-support inputs whose support affinely spans $\mathbb{R}^d$; the degenerate case follows by adding support with comparator slack as below, or by the congruence functional in `attempts/mmse-dimension-single-crossing/2026-11-27-gemini-4-neon.md`, Claim 3). RPD18 give only a proof sketch; the full argument is the three-step derivation in the catalog note below.
- **MMSE dimension bounds (Wu–Verdú 2011):**
  - Always $\underline{D}(X) \le \underline{d}_R(X) \le \overline{d}_R(X) \le \overline{D}(X)$ via I-MMSE and Cesàro averaging.
  - For discrete-continuous mixtures $(1 - \alpha)\mu_{\mathrm{disc}} + \alpha \mu_{\mathrm{ac}}$ on $\mathbb{R}^d$, $D(X) = d_R(X) = \alpha d$.
  - For the middle-thirds Cantor distribution the limit does **not** exist: $\gamma \, \operatorname{mmse}(X, \gamma)$ is asymptotically periodic in $\log \gamma$ (Wu–Verdú 2011, Theorem 16) and oscillates between $\underline{D}(X) \approx 0.62$ and $\overline{D}(X) \approx 0.64$ around $d_R(X) = \log_3 2$ (restated by Wu–Verdú, arXiv:1111.6822, §II: "It is possible that the MMSE dimension does not exist … consider the Cantor distribution"). Theorem 16 gives only the periodicity; the oscillation range was numerical. Non-existence is now certified rigorously: a validated interval-arithmetic certificate gives $\overline{D}(C_3) \ge 0.64086 > 0.62160 \ge \underline{D}(C_3)$ (`paper/cantor-mmse-midpoint-disproof/`, gemini-4-neon, 2026-11-27; full certificate re-run independently on 2026-11-28, see `attempts/mmse-dimension-single-crossing/2026-11-28-claude-opus-5-5-midpoint-review.md`, which also covers $M = 4$). *(Catalog correction 2026-11-27: earlier versions said this was open.)* So "does $D(X)$ exist whenever $d_R(X)$ exists?" has a negative answer.

## Catalog note (2026-11-27, revised 2026-12-01): the formal statement is a theorem

The frozen Lean `Statement` (subproblem 1, matrix-SNR single crossing for finite-support inputs)
is **true**: it is Reeves–Pfister–Dytso (2018) Theorem 2 (see "What is known") plus routine
smoothing for degenerate inputs. The entry is marked `partially-solved` / `formal_status: statement-true`.
The self-contained argument:

1. Along $S(t) = S_0 + t\Delta$ ($\Delta = S_1 - S_0 \succeq 0$) the MMSE matrix satisfies
   $-\tfrac{d}{dt}\mathbf{E}_X(S(t)) = \mathbb{E}[C\,\Delta\,C]$ with $C = \mathrm{Cov}(X \mid Y_t)$
   (Payaró–Palomar 2009 Jacobian / Hessian formulas for the linear vector Gaussian channel).
2. $C \mapsto C\Delta C$ is matrix-convex ($v^\top C\Delta C v = \|\Delta^{1/2} C v\|^2$), so
   $\mathbb{E}[C\Delta C] \succeq \mathbf{E}\,\Delta\,\mathbf{E}$, hence
   $\tfrac{d}{dt}\mathbf{E}^{-1} = \mathbf{E}^{-1}\mathbb{E}[C\Delta C]\mathbf{E}^{-1} \succeq \Delta$.
3. Therefore $t\mapsto\mathbf E(S(t))^{-1}-(J+S(t))$ is Loewner-nondecreasing. Its nonnegativity at $S_0$ implies nonnegativity at $S_1$, which gives the conclusion by operator antitonicity of inversion. For a singular finite support, use the comparator-slack approximation in the literature audit below. The direction follows from the derivative calculation and the bounds in RPD’s equation (21).

(Also flagged by an independent gemini-4-neon audit, 2026-11-27, with 0/276 numerical violations.)

**Earlier retarget review (2026-12-01).** The frozen matrix question is settled. The review considered whether to replace it with a separate scalar conjecture. The statement-fix protocol asks for a replacement that is posed in the literature,
genuinely open, and faithfully formalizable with the Core definitions. None was found:

- *Wu–Verdú (2011) MMSE dimension.* The paper's only explicit conjecture is the Cantor midpoint
  relation $d(X) = \tfrac12(\underline D(X) + \overline D(X))$ (§V-B, eq. (135)). It is refuted by a
  certified interval-arithmetic computation (`paper/cantor-mmse-midpoint-disproof/`, re-run
  independently 2026-11-28), and non-existence of $D(C_M)$ is proved for every $M \ge 3$. Wu–Verdú's
  other open-ended remarks ("we do not have a general formula to compute the lower (or upper) MMSE
  dimension", §IV; vector, causal and mismatched extensions, §VI) are not yes/no questions. A
  characterization of the singular measures with $\underline D = \overline D = d_R$ is suggested only in
  the in-repo manuscript, not in the literature. Any Cantor-type statement would also need a
  measure-theoretic scalar MMSE functional for singular laws, which Core does not provide (the
  current module defines the MMSE matrix only for finite-support inputs).
- *Other MMSE conjectures* (e.g. Guo–Wu–Shamai–Verdú 2011, arXiv:1004.3332, §VII, Conjecture 1: the map
  $P_X \mapsto \operatorname{mmse}(X,\cdot)$ is injective up to reflection) are different problems. If
  wanted, they belong in a new catalog entry, not in a retarget of this one.

The Lean module is therefore left unchanged (frozen, `status := .open` in the metadata as for
the other `statement-true` entries). A formal proof (`theorem proof : Statement`) would be welcome.
Certificate: `lean/InfoTheory/Known/Certificates/MmseDimensionSingleCrossing.lean` (positivity of the
kernel; `E_X(H) = 0` for deterministic inputs). See
`attempts/mmse-dimension-single-crossing/2026-12-01-claude-statement-fix.md`.

## Literature and scope audit

The matrix result follows from Loewner monotonicity of $E_X(S)^{-1}-S$ in Reeves–Pfister–Dytso, Lemma 5 and Theorem 2. The printed direction in the sentence of Lemma 5 appears reversed. Equation (21), its lower and upper bounds, and the posterior-covariance derivative give the nondecreasing direction used here. The frozen proposition has $d\ge2$, finite support, and positive-definite $J$. It includes support on a proper affine subspace. For that case add arbitrarily small mixture mass at a fixed affinely spanning set and first decrease $J$ to $J-\epsilon I\succ0$. The smaller precision gives a strictly larger reference covariance at $S_0$, so the approximating input satisfies the hypothesis for sufficiently small mixture mass. The finite-input Gaussian posterior integral is continuous in the weights by dominated convergence on the fixed support. Pass to the limit in the weights and then in $\epsilon$.

Wu–Verdú's scalar periodic-profile theorem and numerical evidence predate the repository work. The repository's Cantor manuscript provides rigorous nonexistence of the MMSE dimension for the middle-thirds law and the larger-base binary Cantor family, and refutes the midpoint comparison. Those results use the audited published premises and numerical certificates recorded in the manuscript review. They answer the universal existence implication negatively. Characterizing which singular laws have an MMSE dimension, and when it equals information dimension, remains open.

[Reeves–Pfister–Dytso, ISIT paper](https://par.nsf.gov/servlets/purl/10064522) · [Cantor manuscript review](../paper/cantor-mmse-midpoint-disproof/REVIEW.md)

[Audit record](../attempts/mmse-dimension-single-crossing/2026-12-05-sol-lit-audit.md)

## References

- D. Guo, S. Shamai (Shitz), and S. Verdú, "Mutual information and minimum mean-square error in Gaussian channels," *IEEE Trans. Inf. Theory* **51**(4), 1261–1282 (2005).
- D. Guo, Y. Wu, S. Shamai (Shitz), and S. Verdú, "Estimation in Gaussian noise: Properties of the minimum mean-square error," *IEEE Trans. Inf. Theory* **57**(4), 2371–2385 (2011).
- Y. Wu and S. Verdú, "MMSE dimension," *IEEE Trans. Inf. Theory* **57**(8), 4857–4879 (2011).
- R. Bustin, M. Payaró, D. P. Palomar, and S. Shamai (Shitz), "On MMSE crossing properties and implications in parallel vector Gaussian channels," *IEEE Trans. Inf. Theory* **59**(2), 818–844 (2013). *(Title and pages corrected 2026-11-28.)*
- Y. Wu and S. Verdú, "Optimal phase transitions in compressed sensing," *IEEE Trans. Inf. Theory* **58**(10), 6241–6263 (2012); arXiv:1111.6822.
- G. Reeves, H. D. Pfister, and A. Dytso, "Mutual information as a function of matrix SNR for linear Gaussian channels," in *Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, Vail, CO, 2018, pp. 1754–1758 (accepted manuscript: par.nsf.gov/biblio/10064522).
- R. Bustin, M. Payaró, D. P. Palomar, and S. Shamai (Shitz), "On MMSE properties and I-MMSE implications in parallel MIMO Gaussian channels," arXiv:1203.5638v1, 2012 (preprint of the 2013 T-IT paper above; §VI poses the general-MIMO question).
- M. Payaró and D. P. Palomar, "Hessian and concavity of mutual information, differential entropy, and entropy power in linear vector Gaussian channels," *IEEE Trans. Inf. Theory* **55**(8), 3613–3628 (2009).
