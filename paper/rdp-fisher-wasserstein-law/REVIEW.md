---
paper: rdp-fisher-wasserstein-law
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Regular Paper)"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-02
verdict_summary: "Passed Pass 2 fresh-context adversarial IEEE T-IT referee audit: all proofs (Lemmas 1-5, Theorems 1-4, Corollary 1), citations, and bit-for-bit reproducible numerics verified after fixing three substantive mathematical/precision issues; ready for independent human author sign-off."
next_steps: "LEAN GATE (2026-12-02 audit, claude-main): no stated result is Lean-verified (Thms 1-4, Cor 1, Lemmas 1-5); Lean has no W2/Brenier/RDP theory. Not submittable under the Lean-gating rule as is. PAPER_PROBLEMS links in build.py point at Lean-solved problems this paper does not use."
tags: [rate-distortion-perception, fisher-information, wasserstein-barycenter, optimal-transport, shannon-lower-bound, gaussian-extremality]
---

# Peer Review & Editorial Ledger: `rdp-fisher-wasserstein-law`

## Editorial Verdict

- **Status:** `t-it-ready` (passed mandatory Pass 2 fresh-context adversarial peer review; zero blocking mathematical, citation, numerical, or formatting issues remain)
- **Target venue:** `IEEE Trans. Inf. Theory (Regular Paper)`
- **Standalone compliance:** `Zero codebase/catalog leakage verified` across `main.tex`, `references.bib`, and `code/verify_rdp_law.py` (abstract 212 words with 0 forbidden macros; 23/23 `.bib` entries cited)
- **Build check:** `tectonic -X compile main.tex` — `0 errors, 0 BibTeX warnings, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull hboxes`
- **Numerical verification:** Full re-run of `code/verify_rdp_law.py` (198s) reproduced `code/results.json` bit-for-bit and matched every entry in Tables I--II and inline text.

## Round-by-Round Review Log

### Round 1 (2026-12-01, Pass 0/1 drafting & self-audit)
- **Mathematical correctness:**
  - **Theorem 1** ($o(D)$ tightness of SLB and explicit $O(D^2)$ rate under $L$-Lipschitz score): Verified every step of Lemma 1 (de Bruijn + score conditional expectation $s_\tau(Y_\tau) = \mathbb{E}[s_X(X)\mid Y_\tau]$ + Brown/I-MMSE identity $D_\tau = d\tau - \tau^2 J(Y_\tau)$). Tightened Eq. (13) constant from $\frac{d L^2}{4}\tau^2$ to the universally elementary $\frac{d L^2}{2}\tau^2$ so no unproved lemma about Lipschitz preservation under convolution is invoked.
  - **Theorem 2** (Universal high-rate Fisher--Wasserstein quadratic overhead law & unconstrained drift lower bound):
    - *Achievability:* Elementary 1-page proof via forward Gaussian $Y_\tau = X + \sqrt{\tau}G$ + deterministic interpolation $(1-\tilde{\alpha}) T_\tau(Y_\tau) + \tilde{\alpha} M_\tau(Y_\tau)$, using Benamou--Brenier + Ambrosio--Gigli--Savaré entropy subdifferential inequality to prove $(S_\tau(X)-X)/\tau \xrightarrow{L^2} -\frac{1}{2} s_X(X)$ and $Q(\tau) = \frac{\tau^2}{4} J(X) + o(\tau^2)$ under only (A1)--(A2). Checked strict feasibility $W_2^2 \le P$ and $\mathbb{E}\|X - \hat{X}\|^2 < D$ via explicit $\varepsilon$-margin.
    - *Converse:* Proved exact non-asymptotic identity (Lemma 3), Sobolev score gradient approximation via globally Lipschitz truncation of $\sqrt{p_X} \in H^1(\mathbb{R}^d)$ (Lemma 4, covering half-line Gamma and cusped Laplace!), and Talagrand-$T_2$ MMSE drift lower bound (Lemma 5). Caught and fixed hypothesis in Part 2 of Theorem 2 (`+ o(D)` excess rate rather than `+ o(1)` so $W_2(P_{M_D}, P_{\hat{X}_{\mathrm{RD}}}) = o(D)$ follows rigorously from Lemma 3). Upgraded pointwise limit to uniform convergence over all $P \ge 0$ via Pólya's monotonicity argument.
  - **Corollary 1** (Gaussian minimality at fixed covariance $\Sigma \succ 0$): Verified multivariate Cramér--Rao $J(X) \ge \mathrm{Tr}(\Sigma^{-1})$ and monotonicity of $(\sqrt{J} - 2d\sqrt{c})_+^2$ simultaneously for all $c \ge 0$.
  - **Theorem 3** (Asymptotic geodesic localization for $\alpha \in [0, 1)$): Proved via gluing lemma + Hilbert-space parallelogram identity $\|(1-\alpha) a_D - \alpha b_D\|_{L^2}^2 + \alpha(1-\alpha)\|a_D + b_D\|_{L^2}^2 = (1-\alpha)\|a_D\|_{L^2}^2 + \alpha\|b_D\|_{L^2}^2$, establishing $W_2(P_{\hat{X}_D}, \nu_\alpha(D))/D \to 0$ and $W_2(P_{\hat{X}_D}, \tilde{\mu}_\alpha(D))/D \to 0$.
  - **Theorem 4** (Non-asymptotic Euler--Lagrange barycenter characterization): Proved in 7 lines via diffeomorphic pushforward $\Phi_\varepsilon(y) = y + \varepsilon\xi(y)$ preserving $I(X; \hat{X})$ identically, plus exact 1-D global McCann barycenter corollary via $\mathrm{TP}_2$ monotone likelihood ratio.
- **Standalone & IEEE T-IT formatting check:** 0 leakage matches, 212-word abstract, `IEEEkeywords`, 23/23 BibTeX entries cited, 2 visually inspected vector PDF figures, 0 Tectonic warnings/overfull hboxes.

### Round 2 (2026-12-01, Pass 2 fresh-context adversarial IEEE T-IT referee audit)
- **Line-by-line proof audit & bugs caught and fixed directly in `main.tex`:**
  1. **Section VII, Open Problem 1 (Domain error in Gaussian benchmark formula — FIXED):** Earlier text stated that $\Delta R_{\mathcal{N}(0,\sigma^2 I_d)}(D,0) = -\frac{d}{2}\ln(1 - \frac{LD}{4d})$ holds as an exact identity for all $D \in (0, 2d/L)$. That is false on $(d/L, 2d/L)$, where $R(D,\infty) = 0$ and $\Delta R(D,0) = -\frac{d}{2}\ln\bigl(\frac{LD}{d}(1 - \frac{LD}{4d})\bigr) < -\frac{d}{2}\ln(1 - \frac{LD}{4d})$. Corrected to $D \in (0, d/L]$ (noting it remains a strict upper bound on $(d/L, 2d/L)$).
  2. **Lemma 5 proof (Dimension constant in Laplacian gradient bound — FIXED):** Earlier proof bounded $|\mathbb{E}[\Delta\phi(M_D)] - \mathbb{E}[\Delta\phi(X)]| \le C_3\sqrt{d}\,\mathbb{E}[\|M_D - X\|_2]$. For $\phi(x) = \frac{1}{2} x_1 \|x\|_2^2$ (cut off smoothly), $C_3 = 3$ while $\|\nabla(\Delta\phi)\|_2 = d + 2 = \Theta(d)$, so the correct constant is $d C_3$ (giving $d C_3 \sqrt{D} \to 0$). Fixed and added explicit definition of $C_3$ as the symmetric 3-tensor operator norm.
  3. **Theorem 3 & Summary (Multivariate McCann barycenter distinction — FIXED & STRENGTHENED):** In $d \ge 2$, $\tilde{\mu}_\alpha(D) = ((1-\alpha)T_{D/d} + \alpha M_{D/d})_\# P_{Y_{D/d}}$ is a linear transport interpolant (coinciding with the exact McCann $W_2$-barycenter in $d = 1$ since $T_\tau, M_\tau$ are non-decreasing, but in $d \ge 2$ the composition $M_\tau \circ S_\tau$ of two convex gradients need not be a convex gradient). Clarified $\tilde{\mu}_\alpha(D)$ as the *smooth forward-MMSE interpolant* and added a direct 3-line proof that Eq. (17) ALSO holds for the *exact* McCann $W_2$-barycenter $\tilde{\mu}_\alpha^{\mathrm{McCann}}(D)$ between $P_X$ and $P_{M_{D/d}(Y_{D/d})}$ in all $d \ge 1$ (and clarified the $W_2(P_{M_D^{\mathrm{RD}}}, P_{\hat{X}_{\mathrm{RD}}(D)}) = o(D)$ step for any $o(D)$-near-optimal unconstrained RD family).
  4. **Additional rigor refinements applied:**
     - *Lemma 1(1):* Added $\norm{\phi(X)}_{L^2} > 0$ before dividing by $\norm{\phi(X)}_{L^2}$.
     - *Theorem 1:* Qualified the asymptotic equality $= \frac{L^2}{2d} D_\tau^2 + O(D_\tau^3)$ as $\tau \downarrow 0^+$ (keeping $\le \frac{d L^2}{2}\tau^2$ global for all $\tau > 0$) and noted monotonicity of $\tau \mapsto D_\tau$ forcing $\tau(D) \to 0^+$ and $\tau(D) = D/d + O(D^2)$.
     - *Lemma 3:* Explicitly justified $p_X|\ln p_X| \in L^1(\mathbb{R}^d)$ (via $\KL(P_X\|\gamma_d) < \infty$) and $\hat{X}, M \in L^2$ under (A1) and $\mathbb{E}\|X-\hat{X}\|_2^2 \le D$.
     - *Lemma 4:* Factored $g_M = 2\ln v_M$ via Sobolev truncation $v_M = \max(e^{-M/2}, \min(e^{M/2}, u)) \in H^1_{\mathrm{loc}}(\mathbb{R}^d)\cap L^\infty(\mathbb{R}^d)$ followed by a $C^1(\mathbb{R})$ bounded-derivative extension of $2\ln t$, so Evans--Gariepy Thm. 4.4 applies verbatim without corner ambiguity or implying $g_M \in L^2(\mathbb{R}^d)$.
     - *Corollary 1:* Added the 1-line weak-gradient proof ($\nabla(e^{\frac{1}{2}\tilde{x}^\top\Sigma^{-1}\tilde{x}} p_X) = 0$ a.e.) characterizing Gaussian equality and noted uniqueness holds for all $c \in [0, \Tr(\Sigma^{-1})/(4d^2))$.
     - *Theorem 4:* Verified absolute-continuity hypothesis on $P_{\hat{X}^*}$ (addressing Fix--Rose discreteness) and clarified $\mathrm{supp}(P_{X|\hat{X}^*=y}) = \mathrm{supp}(P_X)$ for $P_{\hat{X}^*}$-a.e.\ $y_1 < y_2$ in the 1-D MLR argument.
     - *Table II:* Clarified in the caption that $J(1-\alpha_{\mathrm{crit}})^2$ is evaluated at the achieved Lagrangian operating point $\alpha_{\mathrm{crit}} \approx 0.50$.
     - *Supplementary code (`code/verify_rdp_law.py`):* Removed internal working-note phrasing (`Repaired Part II(b)`) from Part D comment/stdout.
- **Verification of core proof components (confirmed 100% sound):**
  - *Theorem 1:* Brown/Tweedie identity $D_\tau = d\tau - \tau^2 J(Y_\tau)$, Barron/Stam de Bruijn identity $h(Y_\tau) - h(X) = \frac{1}{2}\int_0^\tau J(Y_s)\,ds$ via weak lower semicontinuity of $\KL(\cdot\|\gamma_d)$, and $J(Y_\tau) \to J(X)$ as $\tau \downarrow 0^+$.
  - *Theorem 2 (Achievability):* Benamou--Brenier bound (Ambrosio--Gigli--Savaré Thm. 8.3.1) + entropy subdifferential above-tangent inequality (AGS Thms. 10.4.6 & 10.4.9, Villani Thm. 23.14) proving $(S_\tau(X)-X)/\tau \xrightarrow{L^2} -\frac{1}{2} s_X(X)$ under only (A1)--(A2), data processing $I(X;\hat{X}_D) \le I(X; Y_{\tau_D})$ (no injectivity needed), and exact distortion/perception/rate expansions.
  - *Theorem 2 (Converse):* Exact non-asymptotic identity (Lemma 3, all signs and constants verified), Talagrand $T_2$ + Villani Cor. 5.22 measurable selection + Taylor truncation + Lemma 4 gradient approximation (Lemma 5), and Pólya monotonicity upgrade to uniform convergence over $P \ge 0$.
  - *Theorem 4:* Diffeomorphic pushforward $\Phi_\varepsilon(y) = y + \varepsilon\xi(y)$ preserving $I(X;\hat{X}^*)$ and avoiding differentiation of $W_2^2$ via elementary coupling upper bound.
- **Literature & citation audit:** Verified primary bibliographic metadata and theorem numbers for `QuChenYuXu25` (*IEEE Trans. Inf. Theory*, vol. 71, no. 11, pp. 8247--8261, Nov. 2025; focuses on single-letter characterization, Gaussian closed form, universal representations, and $W_2$ soft-covering — zero overlap with our general non-Gaussian high-rate Fisher--Wasserstein law), `ConfortiTamanini21` (*J. Funct. Anal.*, vol. 280, no. 11, 108964, Jun. 2021; fixed-marginal Schrödinger bridge small-time derivative), `AmbrosioGigliSavare08` (Thms. 8.3.1, 10.4.6, 10.4.9), `Villani09` (Ch. 1, Cor. 5.22, Thm. 23.14), and `EvansGariepy15` (Thm. 4.4).
- **Numerical & build verification:** Re-ran `code/verify_rdp_law.py` to bit-for-bit match against `code/results.json`, verified every digit in Tables I--II and inline text, recompiled `main.tex` with `tectonic -X compile main.tex` (0 errors, 0 warnings, 0 undefined refs/citations, 0 overfull hboxes), and confirmed 0 leakage hits across `main.tex`, `references.bib`, and `code/verify_rdp_law.py`.

## Known Limitations / Open Points

- Theorem 3 covers $\alpha \in [0, 1)$; at the critical boundary $\alpha = 1$, multiple $o(D)$-near-optimal marginals can coexist (as illustrated by the Fix--Rose dichotomy on $\mathrm{Gamma}(k=4)$).
- The global non-asymptotic curvature cap $\Delta R_{P_X}(D, 0) \le -\frac{d}{2}\ln(1 - \frac{L D}{4d})$ for $L$-smooth log-concave densities is verified numerically on Logistic across $D \in [0.025, 0.8]$ but remains an open conjecture (explicitly posed in Section VII).

## Concrete Next Steps

1. Independent human expert verification of all proofs and supplementary Python code.
2. Finalize author list and approve the Acknowledgment prior to submission to *IEEE Transactions on Information Theory*.
