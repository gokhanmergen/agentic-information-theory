# Disproof of the Wu–Verdú Midpoint Conjecture for Cantor MMSE Dimensions and a Singularity-Free Matrix-SNR Single-Crossing Proof

**Plain-language summary:** When a random quantity is observed through Gaussian noise, the best achievable estimation error, scaled by the signal-to-noise ratio, can keep oscillating forever as the noise vanishes; for fractal inputs such as Cantor distributions, Wu and Verdú (2011) suggested that the information dimension always sits exactly at the midpoint of this oscillation. This paper shows the midpoint guess is false: by pen-and-paper proofs for Cantor distributions built from large bases (base 22 and up, or 19 and up using one numerically evaluated constant), and, for the classical middle-thirds Cantor set, by a computer-assisted proof using rigorous interval arithmetic, where the certified gap is tiny (at least 0.00001). The manuscript is unrefereed and AI-generated; an independent AI review (REVIEW.md) re-ran the interval-arithmetic certificate and found the main results sound, but noted that its matrix single-crossing theorem is a new proof of a known result rather than a new theorem, and no part is Lean-checked.

This directory contains a self-contained IEEE Transactions on Information Theory–formatted manuscript (`main.tex`, `references.bib`, compiled `main.pdf`) and its validated interval-arithmetic certification script (`certify_c3_midpoint.py`).

## Main Results

1. **Purely Analytical Disproof of Wu & Verdú's (2011) Midpoint Conjecture (Theorem 1):**
   - Establishes uniform log-periodic convergence $(M^{2k}\gamma_0)\operatorname{mmse}(C_M, M^{2k}\gamma_0) \to \Phi_M(\gamma_0)$ with explicit super-exponential upper-cluster and fine-tail truncation bounds (Proposition 1).
   - Proves $\operatorname{mmse}(\mathrm{Rad}, s) = e^{-s/2}\mathbb{E}[\operatorname{sech}(\sqrt{s}Z)] \ge e^{-s/2}/\sqrt{1+s}$, yielding $c_* \ge \frac{\sqrt{2}\,e^{-1/\sqrt{2}}}{\sqrt{1+\sqrt{2}}} \approx 0.448781$.
   - Proves $c_* \le \overline{D}(C_M) \le c_* + O((\ln M)^3/M^2)$ and $\underline{D}(C_M) = O((\ln M)/M^2) \to 0$, giving purely analytical strict oscillation for all $M \ge 5$ and purely analytical refutation $\frac{1}{2}(\underline{D}(C_M) + \overline{D}(C_M)) > d_R(C_M)$ for all $M \ge 22$ (closed-form) and $M \ge 19$ (exact $c_* \approx 0.479516$), with asymptotic limit $+\frac{1}{2}c_* \approx +0.239758$.

2. **Singularity-Free Matrix-SNR Single-Crossing Theorem (Theorem 2):**
   - Extends Reeves, Pfister, and Dytso (ISIT 2018) from full-rank inputs to arbitrary $X \in L^2(\mathbb{R}^d)$ (including rank-deficient and deterministic $X$) and singular $S_0 \succeq 0$ via the smooth canonical sufficient statistic $U_t$ and the congruence Riccati functional $R(t) = (J+S(t)) - (J+S(t))\mathbf{E}_X(S(t))(J+S(t))$ satisfying $R'(t) \succeq 0$ unconditionally.

3. **Validated Interval-Arithmetic Refutation at $M = 3$ (Theorem 3):**
   - Uses `mpmath.iv` with exact $C^2$ posterior-cumulant midpoint enclosures and Corollary 1 (scalar single-crossing interval monotonicity) over a gap-free dyadic-rational partition of $[1, 9]$ into $736$ subintervals to certify:
     - $\overline{D}(C_3) \ge 0.640861973342$,
     - $\underline{D}(C_3) \in [0.621017740525,\, 0.621592728650]$,
     - $\frac{1}{2}(\underline{D}(C_3) + \overline{D}(C_3)) - \frac{\ln 2}{\ln 3} \ge +1.010336 \times 10^{-5} > 0$.

## Reproducibility

```bash
# Compile manuscript
cd paper/cantor-mmse-midpoint-disproof
/opt/homebrew/bin/tectonic main.tex

# Re-run interval-arithmetic certification for M = 3 and M = 3..25 table
.venv/bin/python3 paper/cantor-mmse-midpoint-disproof/certify_c3_midpoint.py
```
