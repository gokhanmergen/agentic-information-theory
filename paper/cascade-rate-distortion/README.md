# Strict Suboptimality of the Cuff–Su–El Gamal Single-Letter Outer Bound for Cascade Rate–Distortion with Side Information

**Plain-language summary:** In a three-node relay chain for lossy compression, a source is compressed to an intermediate relay that observes correlated side information, and the relay forwards a second description to a final decoder. Cuff, Su, and El Gamal (2009) derived a single-letter outer bound on achievable rate pairs; this paper proves that the outer bound is strictly loose—by an arbitrarily large second-hop rate gap even on finite alphabets—via a continuous quadratic-Gaussian exponential-family diffeomorphism converse and an explicit finite-alphabet quantization pullback, and also establishes an exact inner–outer separation for binary erasure side information. All proofs and outward-rounded bounds passed independent review; full-text verification against Tandon–Mohajer–Poor (ISIT 2011) and Cuff/Su theses is listed in `REVIEW.md` prior to journal submission.

## Overview

This directory contains a draft manuscript prepared for the *IEEE Transactions on Information Theory* settling negatively the tightness question for the single-letter outer bound of Cuff, Su, and El Gamal (ISIT 2009 / `arXiv:0905.1883`, Thm. 4.1) for three-node cascade lossy source coding with side information exclusively at the intermediate node.

## Main Results

- **Theorem 1 (Tensorization and Multi-Letter Operational Characterization):** Proves exact tensorization of $\mathcal{R}_{\mathrm{out}}$, establishes the Fenchel–Eggleston–Carathéodory cardinality bound $|\mathcal{U}| \le |\mathcal{X}||\mathcal{Y}||\hat{\mathcal{X}}|$ (hence compactness and unconditional inclusion $\mathcal{R}_{\mathrm{op}} \subseteq \mathcal{R}_{\mathrm{out}}$), and gives an exact multi-letter deterministic characterization of $\mathcal{R}_{\mathrm{op}}$, isolating *local randomness* ($H(\hat{X} \mid X, Y) > 0$) as the sole structural separation between $\mathcal{R}_{\mathrm{out}}$ and $\mathcal{R}_{\mathrm{op}}$.
- **Theorem 2 (Continuous Quadratic-Gaussian Operational Converse):** Viewing $P_{X^n \mid M_1 = m_1, Y^n = y}$ as a Gaussian-damped exponential family in $\theta = y / \sigma_N^2$, proves that the posterior-mean map $y \mapsto T^n(m_1, y) = \mathbb{E}[X^n \mid M_1 = m_1, Y^n = y]$ is a global $C^\infty$ diffeomorphism onto an open subset of $\mathbb{R}^n$ with Jacobian $\sigma_N^{-2}\operatorname{Cov}(X^n \mid M_1 = m_1, Y^n = y) \succ 0$. Change of variables for differential entropy forces
  $$R_2 \ge \frac{1}{2}\log_2 \frac{v_0^2}{\sigma_N^2 (D_G - v_0)} \to +\infty \quad \text{as } R_1 \downarrow R_{\mathrm{WZ}}(D_G)$$
  (sharpened via Shannon's EPI), whereas the continuous Gaussian outer-bound witness achieves a finite $R_2^*$.
- **Theorem 3 (Finite-Alphabet Pullback and Unbounded-Gap Disproof):** Pulls back operational codes for a uniformly quantized Gaussian source onto Theorem 2, proving an unbounded rate gap $\frac{1}{2}\log_2(1/\Delta) - O(1) \to +\infty$ as $\Delta \to 0$, and giving a purely analytical, zero-quadrature disproof at $\Delta = 5\times 10^{-3}$, $L = 9.0$ ($K = 3601$): $R_2^*(\delta) \le 1.29534$ bits versus $R_2 \ge 1.45337$ bits without EPI (gap $> 0.15803$ bits) and $R_2 \ge 1.74457$ bits with EPI (gap $> 0.44924$ bits). Supporting numerical Lloyd–Max quadrature indicates a positive gap down to $K = 96$ with EPI and $K = 200$ without EPI.
- **Theorem 4 (Binary Erasure Side Information — Inner–Outer Separation):** At the Wyner–Ziv corner $R_1 = \varepsilon(1 - h_2(D/\varepsilon))$ for $X \sim \mathrm{Bern}(1/2)$ and binary erasure side information $Y$, proves an exact decomposition identity and a universal closed-form positive margin separating the entire convexified Cuff–Su–El Gamal inner bound from $\mathcal{R}_{\mathrm{out}}$. Operational non-achievability for this three-symbol source remains open as Conjecture 1.

## Compilation

From `paper/cascade-rate-distortion/`:

```bash
/opt/homebrew/bin/tectonic -X compile main.tex
```

## Editorial Status

See `REVIEW.md` for the current editorial status (`major-update`), verification summary, and remaining pre-submission requirements.
