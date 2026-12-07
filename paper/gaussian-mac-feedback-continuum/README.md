# An Exact All-SNR Linear-Feedback Boundary Continuum for the Three-User Gaussian Multiple Access Channel

**Plain-language summary:** We prove that for the symmetric three-user Gaussian multiple access channel at every positive signal-to-noise ratio, linear feedback achieves the exact unrestricted feedback capacity boundary along a full continuum of non-symmetric rate directions $(1, \lambda, \lambda)$ from the single-user face $\lambda = 0$ up to an explicit rational threshold $\lambda_U(P/N)$ close to $1$.

## Main Results

1. **Closed-form algebraic four-mode structure (Proposition 1):** Solving the four-mode complex linear-feedback scheme $(\pm\sqrt{B}, \pm i\sqrt{G})$ in closed rational form certifies five tight cut-set constraints, two explicit nonnegative KKT extreme rays with $0 < \lambda_L(B, G) < \lambda_U(B, G)$ on all of $(1, \infty)^2$, and a global power-map bijection $(1, \infty)^2 \to (0, \infty)^2$.
2. **Operational genie-aided cut-set converse (Theorem 1):** Establishes the supporting hyperplane upper bound over the closure of the unrestricted feedback capacity region $\overline{\mathcal{C}}_{\mathrm{FB}}(3, P, N)$ for both the unsplit corner (on $[\lambda_L, \lambda_U]$) and every rate-split point (at slope $\lambda_L(B_q, G_q)$).
3. **All-SNR linear-feedback boundary continuum (Theorems 2 & 3):** Realizes the unsplit corner via paired-use linear feedback for all blocklengths and sweeps continuously down to $\lambda = 0$ via derandomized Gaussian overlay rate-splitting, additive Gaussian LLR decoding, and exact message-count truncation, proving exact linear-feedback optimality for every $P, N > 0$ and every $\lambda \in [0, \lambda_U(P/N)]$.

## Verification

- **Lean 4 formalization:** `InfoTheory.PaperProofs.GaussianMacFeedbackCorner` (9 modules, 38 guarded declarations, standard axioms only, kernel-replayed with `leanchecker`).
- **Build:** `tectonic -X compile main.tex`
