# Two-Sided Strong Data Processing Equality Does Not Imply Bonami–Beckner Hypercontractivity

**Plain-language summary:** For canonical sources such as the doubly symmetric binary source, both extreme slopes of the hypercontractivity ribbon equal the squared maximal correlation, and the whole ribbon is the Bonami–Beckner region. This paper shows that matching both slopes does not force the whole ribbon to be that region. The example is an explicit symmetric 4×4 circulant channel at uniform input that is embeddable in continuous time. For it, the KL strong data processing constants in both directions equal the chi-square value 1/16, which is proved with an elementary degree-5 Bernstein-polynomial certificate. Yet an exact integer witness violates hypercontractivity at (p,q) = (5/4,5). Third- and fourth-order perturbation formulas explain the mechanism; the third-order one gives a short proof of Gu and Polyanskiy's strict separation for q-ary symmetric channels. Every stated theorem, lemma and proposition has a machine-checked Lean 4 proof, the table of witness margins is certified by exact rational arithmetic, and the Potts-channel corollary is credited to Gu and Polyanskiy. The fourth-order results are presented as discrete-time SDPI and hypercontractivity counterparts of the classical continuous-time log-Sobolev perturbation method; status: t-it-ready (see `REVIEW.md`).

## Overview

This directory contains a Correspondence-length manuscript in *Transactions on Information Theory* format proving that two-sided global equality between Kullback–Leibler and $\chi^2$ strong data processing constants ($s_{\mathrm{KL}}(Q_X, W) = s_{\mathrm{KL}}(Q_Y, W^*) = s_{\chi^2}(Q_X, W) = \rho_m^2(X; Y)$) does not imply that the hypercontractivity ribbon coincides with the Bonami–Beckner hyperbola—even for strictly positive, symmetric, continuous-time-embeddable ($W = e^{-L}$) channels with uniform stationary distribution—and establishing general third- and fourth-order spectral mechanisms for the separation.

## Main Results

1. **Theorem 1 ($4\times 4$ Continuous-Time-Embeddable Circulant Counterexample at Uniform Stationary Law):** The strictly positive, symmetric, doubly stochastic circulant channel
   $$W = W^* = \mathrm{circ}\!\left(\frac{23}{56}, \frac{12}{56}, \frac{9}{56}, \frac{12}{56}\right) = e^{-L}$$
   at $Q_X = Q_Y = U_4$ has eigenvalues $(1, \frac{1}{4}, \frac{1}{4}, \frac{1}{7})$, satisfies two-sided global KL/$\chi^2$ SDPI equality $s_{\mathrm{KL}}(U_4, W) = s_{\mathrm{KL}}(U_4, W^*) = s_{\chi^2}(U_4, W) = \frac{1}{16}$ (proved analytically via a $\mathbb{Z}_4$ parity decomposition and a degree-5 positive Bernstein polynomial, despite lying in the non-concave regime $\eta_{\chi^2}(W) \ge \frac{7}{64} > \frac{1}{16}$), yet violates Nair's hypercontractivity ribbon inequality at the self-dual point $(p, q) = (\frac{5}{4}, 5)$ via an exact integer witness $f = (7^4, 5^4, 4^4, 5^4)$ and a four-line Gibbs argument. Independently formalized and machine-verified in Lean 4 + Mathlib (Remark 3).
2. **Theorem 2 & Corollary 1 (Third-Order Necessary Condition and $q$-ary Symmetric Channels):** Establishes the discrete-time SDPI counterpart of Rothaus's third-moment log-Sobolev remark ($\mathbb{E}_{Q_Y}[(Tu)^3] = \rho^2 \mathbb{E}_{Q_X}[u^3]$), giving a short alternative proof of the known result (Gu–Polyanskiy, CMP 2023) that every $q$-ary symmetric channel with $q \ge 3$ satisfies $s_{\mathrm{KL}}(U_q, W_\lambda) > (1 - \lambda)^2$ for every non-trivial noise level $\lambda \in (0, \frac{q}{q-1}] \setminus \{1\}$.
3. **Theorem 3 (Fourth-Order Orthogonality, Kurtosis Bound $\kappa \le 3$, and Local Self-Dual Quadratic Ribbon Law):** For finite reversible kernels, proves $\mathbb{E}_Q[u^2 v] = 0$ on $E_\rho \oplus E_{-\rho}$, the spectrum-independent kurtosis bound $\kappa := \mathbb{E}_Q[u^4] \le 3$, and the fourth-order local quadratic law $C_{\mathrm{HC}}^*(s) = \rho^2 C_{\mathrm{KL}}^* s^2 + B s + C_{\mathrm{KL}}^*$ along $p - 1 = \rho^2(q - 1)$ ($s = q - 1 > 0$), characterizing the interior hypercontractivity bulge centered geometrically at the self-dual point $(p, q) = (1 + \rho, 1 + 1/\rho)$.

## Compilation

From `paper/sdpi-hypercontractivity-separation/`:

```bash
/opt/homebrew/bin/tectonic -X compile main.tex
```

## Editorial Status

See `REVIEW.md` for the current editorial status (`t-it-ready`), the paper-to-Lean table, and the referee log.

## Reproducing the witness table

From this directory, run `python3 certify_witness_table.py`. The checker
uses only the Python standard library and certifies the downward rounding
of all four printed bounds with exact rational logarithm enclosures.
