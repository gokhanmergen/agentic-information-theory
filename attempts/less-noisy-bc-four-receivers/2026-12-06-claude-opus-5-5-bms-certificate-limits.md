---
problem: less-noisy-bc-four-receivers
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

**Correction (2026-12-08):** The "only open shape" BEC($e_1$) ⪰ BSC($p_2$) ⪰ BSC($p_3$) ⪰ BSC($p_4$) is **not open**. Its middle pair BSC($p_2$)/BSC($p_3$) is degraded, so the chain is Wang–Nair interleavable ($V_1=Y_2$, $V_2=V_3=Y_3$; case (a) of `2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md`). Hence every BEC/BSC less-noisy 4-chain is solved. Claims 1, 3 and 4 below remain correct. See `2026-12-08-claude-opus-5-5-open-bms-instance.md`, which gives explicit certified BMS chains outside all known sufficient classes.

`2026-12-03-codex-attack-less-noisy-four.md` proves superposition optimal when an end pair has
proportional profiles. In particular it solves BEC/BEC/BSC/BSC. I re-checked its weighted
converse and found no gap. This file determines exactly how far its zero-oscillation
certificate (Claim 1) reaches for **binary-input symmetric (BMS)** receivers, and which
BEC/BSC chains remain open.

1. In any less-noisy chain drawn from BECs and BSCs, all BECs precede all BSCs, because a BSC
   is never less noisy than a non-trivial BEC. After the codex result and the degraded
   cases, the only open shape is **BEC($e_1$) ⪰ BSC($p_2$) ⪰ BSC($p_3$) ⪰ BSC($p_4$) with
   $2p_2<e_1\le4p_2(1-p_2)$**.
2. **Exact characterization.** For BMS end pairs, Claim 1 gives an exact certificate in
   direction $\lambda$ if and only if a measure-domination inequality holds between the two
   channels' "BSC-mixture" measures. For the open shape this fails at **both** ends in every
   direction with $\lambda_1,\lambda_2>0$ (top) or $\lambda_3,\lambda_4>0$ (bottom). So the
   proportional-profile method cannot settle this family. A new converse ingredient is
   needed.
3. Claim 1 still bounds the gap quantitatively. An LP gives bounds such as
   $h_{\mathcal C}-h_{\mathcal S}\le0.039$ at $\lambda=(1,1,1,1)$ for BEC(0.3), BSC(0.1),
   BSC(0.12), BSC(0.15).

## Claims

Notation: $h$ is binary entropy in bits, $s=1-2p$ for input law $(1-p,p)$, and
$g_d(p)=h(p\star d)-h(d)$ is the profile of BSC($d$), with $g_0=h$.

1. **[proved]** $g_d(p)=\sum_{k\ge1}\frac{(1-2d)^{2k}}{2k(2k-1)\ln2}\,(1-s^{2k})$.
   *Proof.* Use $h(\tfrac{1-x}2)=1-\sum_{k\ge1}\frac{x^{2k}}{2k(2k-1)\ln2}$ for $|x|\le1$
   with $x=(1-2d)s$ and $x=1-2d$, and subtract. ∎

   Consequently, for a BMS channel with BSC-mixture law $w$ on $d\in[0,\tfrac12]$, put
   $u=(1-2d)^2$ and let $\nu=u\,(w\circ u^{-1})$ on $(0,1]$. The profile is
   $\sum_k\frac{m_{k-1}(\nu)}{2k(2k-1)\ln2}(1-s^{2k})$, where $m_j(\nu)=\int u^jd\nu$.
   The functions $1-s^{2k}$ are linearly independent, and the Hausdorff moment problem on
   $[0,1]$ is determinate. So **the profile determines $\nu$, and $J\mapsto\nu$ is linear.**
2. **[proved]** A BSC($p$) with $0<p<\tfrac12$ is never less noisy than a BEC($e$) with $e<1$.
   *Proof.* Less noisy is equivalent to concavity of $g_p-(1-e)h$ in $p$ (van Dijk). Near
   $p\to0$, $h''\to-\infty$ while $g_p''$ stays bounded, so $-(1-e)h''\to+\infty$. ∎

   Hence BEC/BSC less-noisy chains have the form $\mathrm{BEC}^a\mathrm{BSC}^b$:
   - $a=0$ or $b=0$: degraded, already known.
   - $a\ge2$: the top pair is BEC/BEC, which is proportional. Solved by codex Claim 2,
     including BEC,BEC,BEC,BSC.
   - $a=1$, $b=3$: the BEC/BSC link is degraded iff $e_1\le2p_2$, in which case the whole
     chain is degraded. So the open shape is as stated in the Summary.
3. **[proved]** Let the end pair be BMS, and let $\lambda_1,\lambda_2\ge0$. There exist $c\ge0$
   and a finite channel $D$ with $\lambda_1J_1-\lambda_2J_2=cJ_D$, which is the
   zero-oscillation case of codex Claim 1, **iff** $\lambda_1\nu_1-\lambda_2\nu_2\ge0$ as a
   measure. The bottom pair is analogous.
   *Proof.*
   - The left side is symmetric under $p\mapsto1-p$. So $cJ_D$ can be replaced by the
     profile of the flagged half-half mixture of $D$ and its input-relabeled copy, which is a
     BMS channel. Profiles are invariant under that relabeling up to $p\mapsto1-p$.
   - By Claim 1 that profile corresponds to $c\nu_D\ge0$, and by linearity
     $c\nu_D=\lambda_1\nu_1-\lambda_2\nu_2$.
   - Conversely, a nonnegative measure is realized by a BSC mixture, normalized by $c$. ∎
4. **[proved]** For the open shape, $\nu_{\rm BEC(e_1)}=(1-e_1)\delta_1$ and
   $\nu_{\mathrm{BSC}(p)}=\theta\delta_\theta$ with $\theta=(1-2p)^2<1$. So
   $\lambda_1\nu_1-\lambda_2\nu_2\ge0$ forces $\lambda_2=0$. At the bottom,
   $\lambda_4\theta_4\delta_{\theta_4}-\lambda_3\theta_3\delta_{\theta_3}\ge0$ with
   $\theta_3\ne\theta_4$ forces $\lambda_3=0$. So Claim 1 of the codex file certifies
   superposition only in directions that degenerate to three-receiver problems.
   *Corollary.* Proportionality of BMS profiles is exactly equality of the $\nu$'s up to
   scale. Domination $\nu_2\le\kappa\nu_1$ gives certified directions
   $\lambda_1\ge\kappa\lambda_2$. Outside those cases the method gives only the inexact
   bound.
5. **[numerical]** (`code/osc_gap_lp.py`, `.log`.) The chain is BEC(0.3), BSC(0.1),
   BSC(0.12), BSC(0.15), with single-user capacities 0.700, 0.531, 0.471 and 0.390. The
   minimal oscillation over BSC-mixture $cJ_D$, computed as an LP on a 401-point grid with a
   121-atom dictionary, bounds the support gap by:

   | $\lambda$ | gap bound |
   |---|---|
   | (1,1,1,1) | 0.0388 |
   | (1,2,2,2) | 0.161 |
   | (1,1,1,2) | $1.5\times10^{-4}$ |
   | (1,3,1,1) | 0.080 |

   These are grid optima, so the continuum minimum may be slightly larger. The earlier NNLS
   sweep in `code/profile_cone.py` reports spurious small cone ranges at the bottom. That
   is a tolerance artifact: Claim 4 shows the exact range is $\{0\}$.

## Verification

- **Re-check of the codex converse.** History swap (1) by conditional less-noisiness
  coordinate-by-coordinate; identity (3) from $(A,B)-X_i-D_i$; the oscillation step
  $\mathbb E[f(p_A)-f(p_T)]\le\operatorname{osc}(f-cJ_D)$, using
  $\mathbb E[J_D(p_A)-J_D(p_T)]=I(T;D_i|B)-I(A;D_i|B)\le0$; and the weight-modification
  telescoping. I found no gap.
- Claims 1–4 above are self-contained. No independent reviewer.

## Dead ends

- **Certifying BEC/BSC/BSC/BSC by Claim 1.** Impossible, by Claim 4. Settling it needs a
  converse that does not rely on a single receiver's history, or a counterexample to
  superposition optimality. The two-letter test in
  `2026-12-01-claude-opus-5-5-reductions-and-two-letter-test.md` is the natural next probe on
  this shape.

## References

- C. Nair, Z. V. Wang, "On the inner and outer bounds for 2-receiver discrete memoryless
  broadcast channels" / three-receiver less-noisy capacity, ITA 2008; arXiv:0804.3825.
- M. van Dijk, "On a special class of broadcast channels with confidential messages," IEEE
  Trans. IT 43(2), 1997 (less noisy ⇔ concavity of the information difference).
- T. Richardson, R. Urbanke, *Modern Coding Theory*, Ch. 4 (BMS channels as BSC mixtures).
- Extended: `2026-12-03-codex-attack-less-noisy-four.md`.
