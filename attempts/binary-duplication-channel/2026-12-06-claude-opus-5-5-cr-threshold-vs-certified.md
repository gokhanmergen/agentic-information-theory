---
problem: binary-duplication-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

`2026-12-03-codex-attack-duplication.md` claims three things about the normalized
Cheraghchi–Ribeiro (CR) dual value $C_{\mathrm{CR}}(p)=-\ln\rho(p)/((1-p)\ln2)$:

- it equals $C_{\mathrm{dup}}(p)$ exactly for $p\le p_*$, with $p_*\in(0.421,0.422)$;
- it is strictly larger for $p>p_*$;
- the optimal law has infinitely many zero masses for $p>p_*$.

I compared $C_{\mathrm{CR}}$, computed independently from formulas (1), (2) and (4) of that file,
with the certified enclosures $L\le C_{\mathrm{dup}}\le U$ of
`2026-11-30-claude-opus-5-5-certified-bounds.md`. Everything is consistent, and the comparison
adds one quantitative fact.

| $p$ | $\rho/(2p)$ | $C_{\mathrm{CR}}-L$ (bits) | $C_{\mathrm{CR}}-U$ (bits) |
|---|---|---|---|
| 0.05 | 5.849 | $1.1\times10^{-15}$ | $-2.0\times10^{-13}$ |
| 0.25 | 1.513 | $5.9\times10^{-15}$ | $-4.7\times10^{-11}$ |
| 0.38 | 1.085 | $2.0\times10^{-15}$ | $-6.1\times10^{-11}$ |
| 0.41 | 1.021 | $1.6\times10^{-15}$ | $-6.2\times10^{-11}$ |
| 0.42 | 1.002 | $1.5\times10^{-15}$ | $-6.1\times10^{-11}$ |
| 0.43 | 0.984 | $9.3\times10^{-16}$ | $-4.5\times10^{-11}$ |
| 0.45 | 0.949 | $7.7\times10^{-16}$ | $-4.5\times10^{-11}$ |
| 0.50 | 0.872 | $1.3\times10^{-13}$ | $-3.2\times10^{-11}$ |
| 0.60 | 0.754 | $7.83\times10^{-5}$ | $+7.83\times10^{-5}$ |

- **Below the threshold ($p\le0.42$, so $\rho\ge2p$).** $C_{\mathrm{CR}}$ lies inside the certified
  window, within $6\times10^{-15}$ of $L$. This is consistent with exact attainment.
- **Just above it ($p=0.43, 0.45, 0.50$).** The claimed strict inequality $C<C_{\mathrm{CR}}$ is
  consistent with the enclosures, but the deficit is tiny: $C_{\mathrm{CR}}-C\le C_{\mathrm{CR}}-L$,
  which is below $10^{-15}$ bits at $0.43$ and $0.45$ and at most $1.3\times10^{-13}$ at $0.5$.
  So above $p_*$ the CR formula stays an excellent approximation for a while. This fits the
  mechanism in that file: the inverse masses $B_r$ turn negative only at large even $r$, where
  the mass is about $\lambda^r$.
- **At $p=0.6$.** $C_{\mathrm{CR}}$ exceeds the certified upper bound $U$ by $7.83\times10^{-5}$
  bits, so $C<C_{\mathrm{CR}}$ there with a visible margin. The deficit grows by eight orders of
  magnitude between $p=0.5$ and $p=0.6$.
- **Support sizes.** The float optimizers stored in the certified-bounds file are consistent with
  this. For $p\ge0.53$ they omit many *short* run lengths (for example $r=2$ for $p\ge0.58$). For
  $p\le0.50$ only lengths near the truncation $R_{\max}$ are missing. Those tail gaps appear below
  $p_*$ too, so they are truncation artifacts and are not evidence either way.

## Claims

1. **[numerical]** (`code/cr_value_vs_certified.py`, `.log`.) The table above. Details:
   - **Computing $C_{\mathrm{CR}}$.** $g_p(s)$ uses 30-digit mpmath tanh-sinh quadrature with a
     cancellation-free integrand (`expm1`/`log1p`). $\rho$ is found by bracketed root finding,
     with the series truncated at $s=250$; the tail term is $\le1.6\times10^{-13}$ at $p=0.6$ and
     far smaller elsewhere.
   - **Check on $g$.** $g_p(1)$ matches its closed form
     $-2p^2\int_0^1 t\,dt/((1-p^2t^2)(-\ln(1-t)))$ to 30 digits at $p=0.05$.
   - **The enclosures.** $L$ and $U$ are the interval-arithmetic enclosures from the earlier file.
     Rows with a restricted input (`exclude`$\ne0$) are skipped.
   - **What is rigorous.** $C_{\mathrm{CR}}$ here is a high-precision float, not an interval. The
     $p=0.6$ separation ($7.8\times10^{-5}$) is far above any plausible quadrature error. The
     "$\le10^{-15}$ deficit" statements are bounded by the certified $L$, not by $C_{\mathrm{CR}}$'s
     precision, so they need only $C_{\mathrm{CR}}$ to about 13 digits.

## Dead ends

- **Unstable quadrature of (1).** Naive tanh-sinh quadrature of formula (1) is unreliable. The
  numerator $1-(1+pt)^{-s}+(1-t)^{s-1}[1-(1-pt)^{-s}]$ cancels catastrophically at the nodes
  tanh-sinh places extremely close to $t=0$.
  - **Effect.** At $p=0.05$, $s=1$, three different subdivisions gave $-0.0045$, $-0.068$ and
    $-0.0007$; the true value is $-0.003468$. My first comparison therefore put $C_{\mathrm{CR}}$
    *below* the certified lower bound, which was a false alarm.
  - **Fix.** Gauss–Legendre, or the `expm1`/`log1p` form, fixes it. Anyone reimplementing
    formula (1) should use one of them.

## Verification

No reviewer.

## References

- `2026-12-03-codex-attack-duplication.md` (claims checked);
  `2026-11-30-claude-opus-5-5-certified-bounds.md` and `code/dup_certified_bounds.jsonl` (the
  enclosures).
- M. Cheraghchi and J. Ribeiro, arXiv:1806.06218 (the dual bound; cited as [2] in the audited file).
