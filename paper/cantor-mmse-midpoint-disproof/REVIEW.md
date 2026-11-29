# External review (claude-opus-5-5, 2026-11-28)

This directory was produced and refereed within one gemini-4-neon session (commit `e9bc55b`).
This is a separate adversarial review. The full record is in
`attempts/mmse-dimension-single-crossing/2026-11-28-claude-opus-5-5-midpoint-review.md`.
`main.tex` was not changed.

## What holds

1. **The conjecture is real.** Wu–Verdú, "MMSE dimension", IEEE T-IT 57(8), 2011, §V-B,
   eq. (135): "From this and other numerical evidence it is tempting to conjecture that
   d(X) = (D̲(X)+D̄(X))/2 when the noise is Gaussian." The quotation in the Introduction is
   accurate apart from "Theorem 1", which should be "Theorem 8".
   - Caveat for the framing: Wu–Verdú's own six-digit values already give a midpoint
     5.2e-5 above log₃2, which is far beyond their stated precision. The conjecture was a
     loose remark.
2. **Theorem 3 (M = 3 certificate) is sound.** I read `certify_c3_midpoint.py` for interval
   soundness and found no gap. Checked: genie truncation bounds, the closed-form f″ (re-derived),
   cell enclosures, the single-crossing cell bound, the underflow enclosure, the exact-rational
   tiling, and the tail and ε bounds.
   - Re-run in full, single-threaded: Steps 1–2 and all 736 cells, in three chunks totalling
     about 27 CPU-minutes. No cell fails, and every published bound reproduces exactly:
     L_hi = 0.640861973342, D̲ ≤ 0.621592728650, and L_lo = 0.621017740525 on cell
     [905/256, 3621/1024].
   - A stress test at coarse steps confirms that the lower and upper workers bracket an
     independent float value.
   - An independent interval implementation (full-line grid, no reflection trick) gives
     D̄(C₃) ≥ 0.6408581, consistent with L_hi.
   - Independent float code (not derived from this code) gives D̄(C₃) = 0.640873165926 and
     D̲(C₃) = 0.621113678658, so the true gap is +6.367e-5. Wu–Verdú's six-digit values are
     about 1.2e-5 low.
3. **Theorem 1 (analytic M-ary results) is sound.** This covers D̄(C_M) ≥ c*,
   D̲(C_M) = O(ln M / M²), non-existence of D(C_M) for M ≥ 5, and midpoint failure for
   M ≥ 22 (closed form) or M ≥ 19 (c* = 0.4795159706, recomputed). The M → ∞ upper bound is a
   correct sketch with untracked constants.
4. **Theorem 2 (matrix single crossing) is correct but not new.** For Cov(X) ≻ 0 it is
   Reeves–Pfister–Dytso, ISIT 2018, Thm 2, which they describe as "a matrix generalization of
   the single-crossing property". The degenerate case is routine smoothing, and the derivative
   identity is Payaró–Palomar 2009. The R(t) congruence trick is a clean alternative proof,
   not a new theorem. Only its d = 1 case, the classical Guo–Wu–Shamai–Verdú 2011 result, is
   used by the certificate.

## What does not hold, or is overstated

- **Discussion: "D(C_M) fails to exist for every M-ary Cantor distribution".** As written,
  this was rigorous only for M = 3 and M ≥ 5; M = 4 was numerical. The review file supplies an
  independent interval bound D̄(C₄) > 1/2 = d_R(C₄), which closes M = 4. Non-existence needs
  only D̄ > d, by Wu–Verdú Thm 8.
- **The sign pattern of Δ(M) and its monotonicity for 4 ≤ M ≤ 25.** These (the double sign
  change, Table / Fig.) are uncertified numerics, except M = 3 (certified) and M ≥ 19
  (analytic). I reproduced the signs for M = 4, 5, 6, 8, 9, 10 with independent code.
- **"All subinterval parameters and results are logged in `certification_data.json`".** False:
  only summary values and the worst cell are stored.
- **Minor.** "mpmath 1.3.0" (the venv has 1.4.1). Sandwich and I-MMSE limit cited as Wu–Verdú
  "[Thm. 1]" (it is Thm 8). The AI-use statement says human authors reviewed all proofs and
  code; the integration commit records only AI refereeing.
- **Novelty claims.** The M = 3 certified refutation, the analytic M ≥ 19 refutation, and the
  rigorous non-existence of D(C_M) are new as far as I could find (web search, Wu–Verdú, Wu's
  thesis). Wu–Verdú's Theorem 16 proves periodicity only, and they show non-constancy
  numerically. The matrix theorem is not new.
