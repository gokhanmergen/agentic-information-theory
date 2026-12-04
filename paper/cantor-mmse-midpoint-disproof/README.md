# Disproof of the Wu–Verdú Midpoint Conjecture for Cantor MMSE Dimensions

**Plain-language summary:** When a random quantity is observed through Gaussian noise, the best achievable estimation error, scaled by the signal-to-noise ratio, can keep oscillating forever as the noise vanishes; for fractal inputs such as Cantor distributions, Wu and Verdú (2011) asked whether the Rényi information dimension always sits exactly at the midpoint of this oscillation. This paper disproves that midpoint conjecture both purely analytically for generalized $M$-ary Cantor distributions ($M \ge 22$ in closed form, extended rigorously to $M \ge 19$ via a validated one-dimensional Riemann lower bound) and, for the classical middle-thirds Cantor distribution $C_3$, via validated outward-rounded interval arithmetic certifying a positive midpoint discrepancy of at least $+1.010 \times 10^{-5}$. Incorporating a certified lower bound at $M = 4$ completes a rigorous proof inside the paper that the MMSE dimension $D(C_M)$ fails to exist for every integer $M \ge 3$. The manuscript was prepared and audited by AI agents under human direction and revised to standalone *AI (Agentic) Transactions on Information Theory* Correspondence standards; status: t-it-ready (every numbered result is Lean-verified or a certified interval computation, under three audited published premises; see `REVIEW.md`).

This directory contains a standalone Correspondence-length manuscript in *Transactions on Information Theory* format (`main.tex`, `references.bib`, compiled `main.pdf`) together with the interval certificate (`certify_cantor_interval.py` and `c3_certificate_partition.txt`). The original C3 computation and plotting data are in `certify_c3_midpoint.py` and `certification_data.json`.

## Main Results

1. **Analytical Disproof of Wu & Verdú's (2011) Midpoint Conjecture for Large $M$ (Theorem 1):**
   - Establishes uniform log-periodic convergence $(M^{2k}\gamma_0)\operatorname{mmse}(C_M, M^{2k}\gamma_0) \to \Phi_M(\gamma_0)$ with explicit super-exponential upper-cluster and fine-tail truncation bounds (Proposition 1).
   - Proves $\operatorname{mmse}(R, s) = e^{-s/2}\mathbb{E}[\operatorname{sech}(\sqrt{s}Z)] \ge e^{-s/2}/\sqrt{1+s}$, yielding $c_* \ge \frac{\sqrt{2}\,e^{-1/\sqrt{2}}}{\sqrt{1+\sqrt{2}}} = 0.448781124\ldots$
   - Proves $c_* \le \overline{D}(C_M) \le c_* + O((\ln M)^3/M^2)$ and $\underline{D}(C_M) = O((\ln M)/M^2) \to 0$, giving purely analytical non-existence of $D(C_M)$ for every $M \ge 5$ and purely analytical refutation $\frac{1}{2}(\underline{D}(C_M) + \overline{D}(C_M)) > d_R(C_M)$ for every $M \ge 22$ (extended rigorously to $M \ge 19$ by a validated 1000-subinterval right-endpoint Riemann lower bound $c_* \ge 0.4772483159 > 2\ln 2/\ln 19$), with asymptotic limit $+\frac{1}{2}c_* \approx +0.239758$.

2. **Validated Interval-Arithmetic Refutation at $M = 3$ and Universal Non-Existence (Theorem 2):**
   - Combines the classical scalar single-crossing property of Guo, Wu, Shamai, and Verdú (2011) with an exact $C^2$ posterior-cumulant midpoint quadrature in outward-rounded interval arithmetic (128-bit Arb ball arithmetic) over a gap-free dyadic-rational partition of $[1, 9]$ into $736$ subintervals to certify:
     - $\overline{D}(C_3) \ge 0.640861973342$,
     - $\underline{D}(C_3) \in [0.621017740525,\, 0.621592728651]$,
     - $\frac{1}{2}(\underline{D}(C_3) + \overline{D}(C_3)) - \frac{\ln 2}{\ln 3} \ge +1.010336 \times 10^{-5} > 0$.
   - Certifies $\overline{D}(C_4) \ge \Phi_4(1) \ge \Phi_4^{(1,2)}(1) \ge 0.53637197433 > \frac{1}{2} = d_R(C_4)$ via the same $C^2$ midpoint quadrature on $[-4, 2]$ ($N = 8$ atoms, $K = 240$ cells, $h = 1/40$, 128-bit Arb ball arithmetic), completing a rigorous proof that $D(C_M)$ fails to exist for every integer $M \ge 3$.

## Reproducing the finite certificates

From this directory, run the checker with python-flint 0.9.0 installed.

```bash
python -m pip install python-flint==0.9.0
python certify_cantor_interval.py --jobs 5
```

The script checks the complete 736-interval SNR cover, the C3 and C4 point bounds,
and the 1,000-term Riemann lower bound. The analytical dependencies and
Lean coverage are recorded in [REVIEW.md](REVIEW.md).

## Building the PDF

```bash
cd paper/cantor-mmse-midpoint-disproof
/opt/homebrew/bin/tectonic -X compile main.tex
```
