# Multilinear Support-Rank Bounds and Fourier Linear Programming for Trifferent Codes

**Plain-language summary:** We prove an unconditional, affine-dimension-free multilinear rank bound over $\mathbb{F}_3$ on repeated differences of trifferent codes and pair it with a finite Fourier linear-programming inequality to break both the half-dimension barrier ($k \le 0.52 n$) and the exponential affine-density barrier ($\rho \ge e^{-n/6}$) strictly below Elias's 1988 rate $\log_2(3/2) \approx 0.58496$ bits per coordinate.

## Main Results

1. **Unconditional multilinear support-rank and signed incidence bounds with sharpness (Theorem 1):** For every trifferent code $C \subseteq \mathbb{F}_3^n$ and every nonzero $u$ of weight $w$, $|C \cap (C - u)| \le 2^w$ ($w$ even) and $|C \cap (C - u)| \le \frac{3}{2}\cdot 2^w$ (all $u \neq 0$), matched up to $\Theta(w^{-1/2})$ by an explicit deterministic construction achieving $3\binom{w}{\lfloor(w-1)/2\rfloor}$; the signed incidence matrix of every exact-support pair graph satisfies $\operatorname{rank}_{\mathbb{F}_3}(M_S) \le 2^{|S|}$.
2. **Finite Fourier first-LP inequality and spectral Hamming-ball witness (Theorem 2 & Lemma 1):** Bounds $|C|$ in terms of short-difference overlaps via a nonnegative adjacency eigenvector supported on a ternary Hamming ball, with prefactor-free volume $|B_r| \le 3^{n H_3(b)}$ and explicit Rayleigh profile $\beta(b) = b + 2\sqrt{2b(1-b)}$.
3. **Certified bit-rate upper bounds breaking $k = n/2$ and $\rho = e^{-n/6}$ (Theorems 3 & 4):** Unconditionally for the upper limiting bit rate $\overline{R}_2 = \limsup n^{-1}\log_2|C_n|$, proves $\overline{R}_2 \le 0.348222$ (subexponential inverse affine density), $\overline{R}_2 < 0.5713$ ($\dim V_n \le n/2$), $\overline{R}_2 < 0.5846 < \log_2(3/2)$ ($\dim V_n \le 13n/25$), $\overline{R}_2 < 0.58495 < \log_2(3/2)$ ($\rho_n \ge e^{-n/6}$), and $\overline{R}_2 < 0.4638$ ($\rho_n \ge e^{-n/20}$).
4. **Exact coset Ruzsa localization identity (Proposition 1):** Decomposes $2 d[X; U_H]$ exactly into nonnegative coset size-loss and density-defect terms.

## Verification

- **Lean 4 formalization:** `InfoTheory.PaperProofs.TrifferentFourierLP` (12 modules, 142 public theorems checked by the standard-axiom guard, kernel-replayed with `leanchecker`).
- **Build:** `tectonic -X compile main.tex`
