# On the Looseness of the Cuff–Su–El Gamal Single-Letter Outer Bound for Cascade Rate–Distortion with Side Information

**Plain-language summary:** In a three-node relay chain for lossy compression, a source is compressed to an intermediate relay that observes correlated side information, and the relay forwards a second description to a final decoder. Cuff, Su, and El Gamal (2009) derived a single-letter outer bound on the achievable rate pairs. This paper proves that the bound is not tight: for a finely quantized Gaussian source (3601 levels) the second-hop rate it allows is provably unachievable, and the gap grows without bound as the quantization is refined. The proof combines an exact Gaussian converse (the relay's estimate must be described almost losslessly when the first hop runs at the Wyner-Ziv limit) with a quantization pullback. The underlying "distortion accumulation" mechanism was identified earlier by Yang, Grover, and Kar (2017) for in-network computation of Gaussian sums; the finite-alphabet counterexample and the side-information converse appear to be new. A binary-erasure example separates the outer bound from the known inner bound but leaves operational achievability open. Status: major-update; several primary sources (Tandon-Mohajer-Poor ISIT 2011 full text, the Cuff and Su theses, Wang-Zaidi ISIT 2017) still need to be read.

## Overview

This directory contains a manuscript in *Transactions on Information Theory* format showing that the single-letter outer bound of Cuff, Su, and El Gamal (ISIT 2009 / `arXiv:0905.1883`, Thm. 4.1) is not tight for three-node cascade lossy source coding with side information exclusively at the intermediate node.

## Main Results

- **Theorem 1 (Tensorization and Multi-Letter Operational Characterization):** Proves exact tensorization of $\mathcal{R}_{\mathrm{out}}$, establishes the Fenchel–Eggleston–Carathéodory cardinality bound $|\mathcal{U}| \le |\mathcal{X}||\mathcal{Y}||\hat{\mathcal{X}}|$ (hence compactness and unconditional inclusion $\mathcal{R}_{\mathrm{op}} \subseteq \mathcal{R}_{\mathrm{out}}$), and gives an exact multi-letter deterministic characterization of $\mathcal{R}_{\mathrm{op}}$, isolating *local randomness* ($H(\hat{X} \mid X, Y) > 0$) as the sole structural separation between $\mathcal{R}_{\mathrm{out}}$ and $\mathcal{R}_{\mathrm{op}}$.
- **Theorem 2 (Continuous Quadratic-Gaussian Operational Converse):** Viewing $P_{X^n \mid M_1 = m_1, Y^n = y}$ as a Gaussian-damped exponential family in $\theta = y / \sigma_N^2$, proves that the posterior-mean map $y \mapsto T^n(m_1, y) = \mathbb{E}[X^n \mid M_1 = m_1, Y^n = y]$ is a global $C^\infty$ diffeomorphism onto an open subset of $\mathbb{R}^n$ with Jacobian $\sigma_N^{-2}\operatorname{Cov}(X^n \mid M_1 = m_1, Y^n = y) \succ 0$. Change of variables for differential entropy forces
  $$R_2 \ge \frac{1}{2}\log_2 \frac{v_0^2}{\sigma_N^2 (D_G - v_0)} \to +\infty \quad \text{as } R_1 \downarrow R_{\mathrm{WZ}}(D_G)$$
  (sharpened via Shannon's EPI), whereas the continuous Gaussian outer-bound witness achieves a finite $R_2^*$.
- **Theorem 3 (Finite-Alphabet Pullback and Unbounded-Gap Disproof):** Pulls back operational codes for a uniformly quantized Gaussian source onto Theorem 2, proving an unbounded rate gap $\frac{1}{2}\log_2(1/\Delta) - O(1) \to +\infty$ as $\Delta \to 0$, and giving a purely analytical, zero-quadrature disproof at $\Delta = 5\times 10^{-3}$, $L = 9.0$ ($K = 3601$): $R_2^*(\delta) \le 1.29534$ bits versus $R_2 \ge 1.45337$ bits without EPI (gap $> 0.15803$ bits) and $R_2 \ge 1.74457$ bits with EPI (gap $> 0.44924$ bits). Supporting floating-point computations with Lloyd-iteration quantizers (not fully converged Lloyd–Max) indicate a positive gap down to $K = 96$ with EPI and $K = 200$ without EPI.
- **Remark 2 (Common randomness):** the Gaussian converse (and the finite-alphabet pullback) survive common randomness shared by Nodes 1 and 2, by convexity of the bound in the distortion.
- **Theorem 4 (Binary Erasure Side Information — Inner–Outer Separation):** At the Wyner–Ziv corner $R_1 = \varepsilon(1 - h_2(D/\varepsilon))$ for $X \sim \mathrm{Bern}(1/2)$ and binary erasure side information $Y$, proves an exact decomposition identity and a universal closed-form positive margin separating the entire convexified Cuff–Su–El Gamal inner bound from $\mathcal{R}_{\mathrm{out}}$. Operational non-achievability for this three-symbol source remains open as Conjecture 1.

## Compilation

From `paper/cascade-rate-distortion/`:

```bash
/opt/homebrew/bin/tectonic -X compile main.tex
```

## Editorial Status

See `REVIEW.md` for the current editorial status (`major-update`), the literature audit with exact citations, verification summary, and remaining requirements. `python3 verification/certify_closed_form_bounds.py` verifies the finite comparisons in Theorem 3 and the roundings in Tables I and III with Arb ball arithmetic. Use `python-flint==0.8.0`.
