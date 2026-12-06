---
problem: bsc-reliability-function
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed `2026-12-03-codex-attack-bsc.md`. It proves that the frozen conjecture
$E(\mathrm{BSC}(p),R)=\max(E_r,E_{\rm ex})$ for all $p$ and $R$ is **equivalent** to
asymptotic Gilbert–Varshamov tightness $\delta(R)=h^{-1}(1-R)$ for binary codes, with the same
liminf/limsup convention. I re-derived the three ingredients and found no gap.

1. **Straight-line bound (1).** The length is split as $n=h+m$, with a prefix list of size
   $L=2^{ms}$. The posterior-mixture argument gives
   $P^*(n,M,1)\ge P^*(h,M,L)\,P^*(m,L+1,1)$. The prefix list exponent is at most
   $D(\delta_{\rm GV}(t)\|p)$, by conditioning on $\lfloor qh\rfloor$ flips and a
   success-fraction count. The liminf version takes the subsequence along which the suffix
   exponent converges.
2. **Distance sandwich.** $b\delta-R\le E\le b\delta$, where $b=-\log_2z$: union bound for
   the lower side, expurgation plus a two-word test for the upper side.
3. **Junction.** At $q_x=z/(1+z)$, $b\,q_x=1-\log_2(1+z)-R_x$, so the chord from $R_x$ to
   $R_c$ lies on the random-coding line once the distance excess at $R_x$ is subtracted. As
   $p\to0$, $R_x(p)\to1$ and $b\to\infty$, so the reliability identity at small crossovers
   pins $\delta(R)=\delta_{\rm GV}(R)$.

The junction identity and $R_x\le R_c$ were checked at 40 digits for six crossovers.

So the problem is exactly as hard as binary GV tightness, which is
`gilbert-varshamov-binary` in this catalog. Any progress on either transfers.

## Claims

1. **[proved, review]** Claims 1–3 of the audited file are correct.
2. **[numerical]** (`code/check_rx_identity.py`, `.log`.) The identity at $R_x$ holds to
   $10^{-40}$, and $R_x<R_c$, for $p\in\{0.001,0.01,0.05,0.11,0.25,0.4\}$.

## Verification

Review only. The classical exactness above $R_c$ (sphere packing) and at $R=0$
(Berlekamp/SGB) were taken as cited. A review note was added to the audited file.

## Dead ends

None.

## References

- C. E. Shannon, R. G. Gallager, E. R. Berlekamp, "Lower bounds to error probability for
  coding on discrete memoryless channels I/II," Inform. Control 10, 1967.
- Audited: `2026-12-03-codex-attack-bsc.md`.
