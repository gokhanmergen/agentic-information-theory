---
problem: gaussian-erasure-channel-dispersion
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an independent Monte Carlo and closed-form cross-check of the codex disproof
(`2026-12-02-codex-solve-wave2.md`, `2026-12-03-codex-attack-gaussian-erasure.md`). The claim is
that the Gaussian-erasure dispersion under the block power constraint is
$V_{\rm cat}(P)+P^2/[8(1+P)^2]$, not the frozen $V_{\rm cat}$.

1. **Closed form.** Polyanskiy–Verdú's coherent-fading dispersion (ISIT 2011, eq. (27)) is
   $V={\rm Var}[C(H^2P)]+\tfrac12(1-\mathbb E^2[1/(1+H^2P)])$ in nats. With
   $H\sim{\rm Bern}(1/2)$ and $u=1/(1+P)$, it exceeds
   $V_{\rm cat}=C(P)^2/4+\tfrac12V_{\rm AWGN}(P)$ by
   $$\tfrac12\Big[\tfrac{3-2u-u^2}{4}-\tfrac{2-2u^2}{4}\Big]=\tfrac{(1-u)^2}{8}=\frac{P^2}{8(1+P)^2}.$$
   This matches the codex correction exactly.
2. **Monte Carlo.** For shell codewords (uniform on $\|x\|^2=nP$), $n=4000$ and 20,000 samples,
   ${\rm Var}(i)/n$ of the information density against the $N(0,1+P)$ reference matches the
   corrected value, and rejects $V_{\rm cat}$ by 9–16 standard errors at each tested $P$:

   | $P$ | MC | corrected | $V_{\rm cat}$ |
   |---|---|---|---|
   | 0.5 | 0.1643(16) | 0.1631 | 0.1492 |
   | 1 | 0.2477(25) | 0.2488 | 0.2175 |
   | 3 | 0.4187(42) | 0.4248 | 0.3545 |
   | 10 | 0.7206(72) | 0.7106 | 0.6073 |

   The excess comes from the fluctuation of the symbol energies $x_i^2$ inside a shell
   codeword, sampled by the erasures.

## Claims

1. **[proved]** The algebraic identity in item 1.
2. **[numerical]** (`code/shell_density_variance_mc.py`, `.log`, seed 2.) The table in item 2.
   This checks the variance of the shell-codeword information density, the quantity entering
   the achievability side. It does not by itself prove the converse.

## Dead ends

None.

## Verification

Monte Carlo standard errors use ${\rm se}={\rm Var}\cdot\sqrt{2/(S-1)}$. The mean density per
symbol matches $C(P)=\frac14\ln(1+P)$ to $10^{-4}$.

## References

- Y. Polyanskiy, S. Verdú, "Scalar coherent fading channel: dispersion analysis," ISIT 2011.
- Checked: `2026-12-02-codex-solve-wave2.md`, `2026-12-03-codex-attack-gaussian-erasure.md`.
