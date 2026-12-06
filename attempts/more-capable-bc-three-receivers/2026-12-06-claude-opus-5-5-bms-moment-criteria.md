---
problem: more-capable-bc-three-receivers
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a review of Claims 2–3 of `2026-12-03-codex-attack-more-capable.md` (binary-input
symmetric (BMS) receivers), plus an exact criterion that sharpens its sufficient test.

Write a BMS channel as a tagged BSC mixture and let $\mu$ be the law of the reliability
square $u=(1-2d)^2\in[0,1]$. Erasures sit at $u=0$, and a noiseless component sits at
$u=1$. With $s=1-2p$,
$$J(s)=\sum_{k\ge1}\frac{m_k}{2k(2k-1)\ln2}\,(1-s^{2k}),\qquad m_k=\int u^k\,d\mu .$$
From this:

- **Less noisy, exactly.**
  $Y_i\succeq_{\rm ln}Y_j\iff\int\frac{u}{1-ux}\,d(\mu_i-\mu_j)(u)\ge0$ for all $x\in[0,1)$.
- **More capable.** $Y_i\succeq_{\rm mc}Y_j\iff\sum_k(m^i_k-m^j_k)(1-s^{2k})/k(2k-1)\ge0$ for
  all $s$.
- **Codex Claim 2 as a corollary.** Its "$\Leftrightarrow C_i\ge C_j$" and
  "$\Leftrightarrow\mathbb ED_i^2\ge\mathbb ED_j^2$" statements under the ratio test (2)
  follow in two lines. They are the single-sign-change cases of these series.

Codex Claim 3's rational example was re-verified with these exact criteria. It is a
more-capable chain, $Y_2\succeq_{\rm ln}Y_3$, $Y_1$ is less noisy than neither, and both
composite curves are convex.

## Claims

1. **[proved]** (Series.) Expand
   $h(\frac{1-x}2)=1-\sum_{k\ge1}x^{2k}/(2k(2k-1)\ln2)$ for each BSC($d$) at
   $x=(1-2d)s$ and $x=1-2d$, then mix. See also Claim 1 of my
   `../less-noisy-bc-four-receivers/2026-12-06-claude-opus-5-5-bms-certificate-limits.md`.
2. **[proved]** (Exact less-noisy criterion.)
   - **Concavity in $p$.** Less noisy is equivalent to concavity of $J_i-J_j$ in $p$
     (van Dijk), hence in $s$, since $s$ is affine in $p$.
   - **Second derivative.**
     $\partial_s^2(1-s^{2k})/(2k(2k-1))=-s^{2k-2}$, so
     $\partial_s^2(J_i-J_j)=-\frac1{\ln2}\sum_k\Delta m_k s^{2k-2}=-\frac1{\ln2}\int\frac{u}{1-us^2}\,d(\mu_i-\mu_j)$.
     For $|s|<1$ the series converges.
   - **Conclusion.** Concavity on $(-1,1)$ is equivalent to nonnegativity of the integral
     for $x=s^2\in[0,1)$, and it extends to the closed interval by continuity of $J$.
   - **Consequences.** An atom of $\mu_j$ at $u=1$ (noiseless or BEC component) not matched
     by $\mu_i$ makes the integral $\to-\infty$ as $x\to1$. So a channel without a
     noiseless component is never less noisy than one with it, generalizing "BSC is never
     less noisy than a BEC".
3. **[proved]** (Codex Claim 2, re-derived.) Suppose $r_k=m^j_k/m^i_k$ is nonincreasing in $k$.
   - **Less noisy.** If $r_1\le1$, then all $\Delta m_k\ge0$ and the integral above is
     $\ge0$. Conversely, $x=0$ forces $m^i_1\ge m^j_1$. So less noisy $\iff$
     $\mathbb ED_i^2\ge\mathbb ED_j^2$.
   - **More capable.** $\Delta m_k$ changes sign at most once, from $-$ to $+$. The weights
     $(1-s^{2k})$ are nondecreasing in $k$ for fixed $s$ and equal 1 at $s=0$. The standard
     single-crossing (Chebyshev) inequality then gives
     $\sum\Delta m_k(1-s^{2k})/c_k\ge(1-s^{2k_0})\sum\Delta m_k/c_k=(1-s^{2k_0})(C_i-C_j)$.
     So more capable $\iff C_i\ge C_j$.
   - I did **not** re-derive the convexity part of Claim 2, that (2) implies
     $F_j\circ F_i^{-1}$ is convex. It is checked numerically for the example below.
4. **[numerical]** (`code/check_claim3_moments.py`, `.log`.) Codex Claim 3 example. Exact
   profiles were evaluated on 4000 $s$-points and the criterion of Claim 2 on 4001
   $x$-points.

   | pair | $\min_s(J_i-J_j)$ | $\min_xG$ |
   |---|---|---|
   | $Y_1,Y_2$ | $+0.0016$ (mc) | $-0.075$ (not ln) |
   | $Y_2,Y_3$ | $+0.0003$ (mc) | $+0.070$ (ln) |
   | $Y_1,Y_3$ | $+0.0019$ (mc) | $-0.0055$ (not ln) |

   $F_2\circ F_1^{-1}$ and $F_3\circ F_2^{-1}$ are convex on the grid, with all slope
   increments $\ge0$. So the example is a genuine instance of the codex capacity formula (1)
   outside the less-noisy class.

## Dead ends

None.

## Verification

Review of Claims 2–3 only. Claim 1's converse and Claim 4 were not re-checked. A review note
was added to the codex file.

## References

- M. van Dijk, IEEE Trans. IT 43(2), 1997.
- Audited: `2026-12-03-codex-attack-more-capable.md`.
