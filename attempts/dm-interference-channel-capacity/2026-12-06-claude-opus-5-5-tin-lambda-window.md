---
problem: dm-interference-channel-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

On the Nair–Xia–Yazdanpanah (NXY) binary clean-Z channel,
`2026-12-02-codex-solve-wave2.md` proves that one-letter treating-interference-as-noise (TIN)
is capacity-optimal in the directions $\lambda R_1+R_2$ for $0\le\lambda\le7/6$. Earlier
certificates show it is *not* optimal at $\lambda=2$
(`2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`).

This file locates the crossover numerically:

- **two-letter TIN first beats one-letter TIN between $\lambda=1.83$ and $\lambda=1.84$**
  (linear extrapolation of the gain gives $\lambda_2^*\approx1.834$);
- three-letter TIN gives no earlier onset on the 0.01 grid;
- no multi-letter gain above $10^{-7}$ is seen anywhere in $[1,1.83]$.

The direction window in which one-letter optimality is still open is therefore, on this
numerical evidence, $(7/6,\ \approx1.834)$. Beyond it the hierarchy demonstrably does not
stabilise at $k=1$. The open problem (stabilisation at *some* $k$) is not settled.

## Claims

Notation: $s_k(\lambda)=\max_{P,Q}\,[\lambda I(T^k;Y^k)+H(S^k)]/k$ in bits, where $T^k\sim P$
and $S^k\sim Q$ are independent and arbitrary on $\{0,1\}^k$, and $\Pr(Y=0\mid T,S)$ is the
matrix $\left[\begin{smallmatrix}1&1/2\\1&0\end{smallmatrix}\right]$. Every $s_k(\lambda)$ is
a lower bound on the capacity support $\max_{C}(\lambda R_1+R_2)$.

1. **[numerical]** (`code/tin_lambda_window.py`, `.log`; `code/tin_lambda_refine.py`, `.log`.)
   - For $\lambda\in\{1,7/6,1.2,\dots,1.8\}$ and on the grid $1.80,1.81,1.82,1.83$:
     $s_2-s_1\le 10^{-10}$ and $s_3-s_1\le 10^{-7}$.
   - At $\lambda=1.84$: $s_2-s_1=+1.79\times10^{-5}$ and $s_3-s_1=+2.9\times10^{-5}$.
   - The gain grows roughly linearly afterwards. At $\lambda=2$:
     $s_1=1.107516$, $s_2-s_1=6.25\times10^{-4}$, $s_3-s_1=2.69\times10^{-3}$.
     This agrees with the earlier $k$-letter values 1.10752 and 1.11020.
2. **[heuristic]** Hence one-letter TIN is not capacity-optimal for every
   $\lambda\ge1.84$. The positive gains come from explicit two-letter laws, so the
   *lower* side is a concrete evaluation. The *upper* side, $s_1$, is a fine grid
   ($801\times201$) plus 20 L-BFGS multistarts, with no interval certificate. At
   $\lambda=1.84$ the margin ($1.8\times10^{-5}$) is small, so this is labelled heuristic.
   At $\lambda=2$ it is already certified by the earlier interval-arithmetic file.
3. **[conjectural]** One-letter TIN is capacity-optimal on the whole of $[0,\lambda_2^*]$
   with $\lambda_2^*\approx1.834$. The codex genie/contraction converse would have to be
   pushed from $7/6$ to $\approx1.83$; nothing here proves it.

## Approach

Direct optimization of the $k$-letter TIN objective with softmax parameterisation
(L-BFGS-B, 12–24 random starts per point; seed 0), and a dense grid for $k=1$.

## Dead ends

- Multi-letter TIN at $k\le3$ gives no gain below $\lambda=1.83$. So multi-letter TIN cannot
  witness non-stabilisation in the window $(7/6,1.83]$, and a counterexample there would need
  HK common-message splitting or a converse argument.

## Verification

- Self-checked consistency with the earlier certified values at $\lambda=2$.
- No independent reviewer.
- The $s_3$ optimizer is visibly noisy: at $\lambda=1.89$ it found a weaker optimum than
  $s_2$. Only positive gains are therefore meaningful.

## References

- C. Nair, L. Xia, M. Yazdanpanah, "Sub-optimality of Han–Kobayashi achievable region for
  interference channels," ISIT 2015.
- Prior attempts: `2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`,
  `2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`, `2026-12-02-codex-solve-wave2.md`.
