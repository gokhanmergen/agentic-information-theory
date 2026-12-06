# Code for `2026-12-06-claude-opus-5-5-corner-all-snr.md`

Three-user Gaussian MAC with feedback, noise N = 1, rates in bits per real channel use.
B = beta^2, G = gamma^2 for the 4-mode code (beta, -beta | i gamma | -i gamma) of
`../k3-kramer-vs-db/` (attempt `2026-11-30-claude-opus-5-5-k3-kramer-vs-db.md`).

## Environment

A venv outside the repository with `sympy` (tested 1.14.0) and `mpmath` (tested 1.3.0):

    python3 -m venv /tmp/venv-corner && /tmp/venv-corner/bin/pip install sympy mpmath

## Files

| file | what it does |
|---|---|
| `exact_corner.py` | Steps 1-5: exact sympy identities and sign arguments (closed-form steady-state covariance, five exact tight cut-set constraints, KKT rays, positivity on all of B, G > 1, lam_L < lam_U, monotonicity of the power map, split family). Step 6: floating-point tables (corner points, lam-intervals, switching SNR, split lam(q)) for comparison with the 2026-11-30 attempt |
| `data/exact_corner.txt` | recorded output (31 `[OK]` lines, `ALL CHECKS PASSED`) |

Sign arguments use one sufficient test, `nonneg_shift`: after substituting B = 1+s, G = 1+t,
the numerator and denominator of a rational function are nonzero polynomials in (s, t) with
nonnegative coefficients, hence the function is > 0 for all B, G > 1. All of it is exact
rational arithmetic.

## Reproduce

    cd attempts/gaussian-mac-feedback-linear-optimality/code/k3-corner-allsnr
    /tmp/venv-corner/bin/python exact_corner.py > data/exact_corner.txt    # ~4 s
