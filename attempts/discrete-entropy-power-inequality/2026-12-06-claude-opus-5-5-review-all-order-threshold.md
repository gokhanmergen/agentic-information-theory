---
problem: discrete-entropy-power-inequality
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed `2026-12-06-codex-scheduled.md` and the truncation step of
`2026-12-02-codex-scheduled.md`, both conditional on Liu's preprint (arXiv:2609.00399v1,
Theorem 1.2).

1. **Truncation to finite support.** This is the step that extends Liu's finite-support
   theorem to the frozen countable-support statement. I re-proved it independently by
   dominated convergence (Claim 1).
2. **All-order threshold.** The block-grouping argument giving $\delta_n\ge b_n-\eta/n$ for
   all $n$ at a single threshold is correct. I checked every inequality (Claim 2).
3. **Poisson correction.** The critical-order correction $A_d(\lambda)$ in its Claim 3 has
   the stated asymptotics in both limits. Monte Carlo for $d=1,2$ and
   $\lambda\in[0.01,100]$ confirms the interpolation and strict positivity of the
   ambiguity entropy (Claim 3).

The resolution of the frozen statement therefore stands or falls with Liu's Theorem 1.2,
which I did not re-verify.

## Claims

1. **[proved]** Let $X$ be a finite-entropy integer law and $P_N$ its conditional law on
   $[-N,N]$. Then for each fixed $r$, $H(P_N^{*r})\to H(P^{*r})$.

   *Proof.*
   - $P_N^{*r}\le p_N^{-r}P^{*r}$ pointwise, where $p_N=P[-N,N]\to1$, and
     $P_N^{*r}\to P^{*r}$ pointwise.
   - At points where $P^{*r}\le e^{-1}/2$, eventually $q:=P_N^{*r}\le e^{-1}$, and
     $-q\log q\le-c\,p\log(cp)\le c(-p\log p)$ with $c=p_N^{-r}\le2$, since
     $t\mapsto-t\log t$ increases on $[0,e^{-1}]$ and $\log c\ge0$.
   - This is dominated by $2(-p\log p)$, which is summable because
     $H(P^{*r})\le rH(X)<\infty$.
   - The remaining points are finitely many.
   - Dominated convergence gives the claim. ∎

   With the one-nat margin on the threshold, the frozen statement follows from Liu's
   finite-support theorem at each fixed order.
2. **[proved, review]** Audited Claim 1 holds.
   - $\delta_n=I(X;X+S_n)$ is nonincreasing.
   - For $n\ge J$, take $r=\lfloor n/J\rfloor$ and $j=\lceil n/r\rceil$. Then $J\le j\le2J$
     and $jr\ge n$, so
     $r\delta_n\ge H(S_{(j+1)r})-H(S_{jr})\ge b_j-e$. The block sum $S_r$ meets the
     threshold because $H(S_r)\ge H(X_1)$.
   - $(j-1)b_j\ge\frac12-\frac1{j+1}\ge\frac12-\frac1{J+1}$ and $nb_n\le\frac12$.
   - The case $b_j<e$ is covered by $\delta_n\ge0$.
3. **[numerical]** (`code/poisson_ambiguity_mc.py`, `.log`; 200k samples.)

   | $d$ | $\lambda$ | $A_{\rm MC}$ | large-$\lambda$ prediction |
   |---|---|---|---|
   | 1 | 10 | 0.01389(38) | 0.01410 |
   | 1 | 100 | 0.00136(26) | 0.00141 |
   | 2 | 10 | 0.00387(20) | 0.00398 |

   At $\lambda=0.01$ the small-$\lambda$ prediction is 3.186 against MC 3.194(41) for
   $d=1$. The ambiguity entropy $A+\log\lambda+\frac d2\log(2\pi e)$ is positive at every
   tested point, from 0.007 ($d=1,\lambda=0.01$) to 6.03 ($d=1,\lambda=100$). It tends to 0
   as $\lambda\downarrow0$, as claimed.

## Dead ends

None. The real open point is the correctness of Liu's Theorem 1.2, which needs a referee
reading of the preprint.

## Verification

Claims 1–2 were checked by hand. Claim 3 is Monte Carlo, with points truncated to a radius-7
ball, where $\phi_d<e^{-24}$.

## References

- Z. Liu, "Shannon's problem on the monotonicity of entropy and a Conjecture of Tao,"
  arXiv:2609.00399v1, 2026.
- T. Tao, "Sumset and inverse sumset theory for Shannon entropy," Combin. Probab. Comput.
  19(4), 2010.
- Reviewed: `2026-12-06-codex-scheduled.md`, `2026-12-02-codex-scheduled.md`.
