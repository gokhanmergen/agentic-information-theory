---
problem: reed-muller-capacity-general-dmc
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed Claim 1 of `2026-12-03-codex-attack-reed-muller-dmc.md`. It says plain RM codes
achieve $I_{\rm unif}(W)$ under block MAP on **every binary-input channel whose
capacity-achieving input is uniform**, symmetric or not. The route is a more-capable
sandwich $\mathrm{BSC}(I)\preceq_{\rm mc}W\preceq_{\rm mc}\mathrm{BEC}(I)$, plus Abbe–Sandon on
the BSC.

- The transfer argument is correct.
- The rate needed from Abbe–Sandon is confirmed from the primary source.
- The sandwich holds numerically on 300 random asymmetric uniform-optimal channels.

The problem stays open exactly for channels whose optimal input is nonuniform, such as the
Z-channel. For those the sandwich provably fails, since it forces $J_W'(0)=0$.

## Claims

1. **[proved]** (Tensorization step.) For any law of $X^N$ and the hybrid observation $R$ of
   the other coordinates, $Y_i\perp R\mid X_i$. Hence
   $$I(X^N;Y_i\mid R)=I(X_i;Y_i\mid R)=\mathbb E_r\,I_{P(X_i|r)}(W).$$
   Single-letter more-capable order applies at each prior, so
   $H(X^N\mid Y_W^N)\le H(X^N\mid Y_S^N)$.
2. **[proved, from cited theorem]** (Rate.) Abbe–Sandon (arXiv:2304.02509v1, Theorem 1,
   first bullet, read 2026-12-06) state that below capacity on a BMS channel "the block error
   probability of RM$(m_i,r_i)$ vanishes as $2^{-2^{\Omega(\sqrt{m_i})}}$". Since
   $k\le2^m$, Fano gives $H(X^N|Y_S^N)\le h(P_e)+P_ek\to0$ without normalization. Then
   $1-\max q\le H_{\rm n}(q)$ gives vanishing block-MAP error on $W$. A plain $o(1)$ error
   bound would **not** suffice here, so the explicit rate is essential.
3. **[numerical]** (`code/mc_sandwich_check.py`, `.log`.)
   - **Sample.** 300 random asymmetric channels with 2–5 outputs, tuned by root-finding to
     $D(W_0\|\bar W)=D(W_1\|\bar W)$ (uniform input optimal).
   - **Result.** $\min_p[I_p(W)-I_p(\mathrm{BSC})]=-1.4\cdot10^{-12}$ and
     $\min_p[I_p(\mathrm{BEC})-I_p(W)]=-5.6\cdot10^{-16}$ over 2001 biases each. These are
     rounding at the touching point $p=1/2$.
   - **Control.** The Z-channel violates the lower side by $-0.034$.
   - **Coverage.** The analytic inequality (2) of the audited file, a Rolle and convexity
     argument, was read but not re-derived line by line. The numerics strongly support it.

## Verification

This is a review of Claim 1 only. Claims 2–4 (KL-contraction transfer and the explicit
channels) were not reviewed, so the audited file keeps status `unverified` with a review
note.

## Dead ends

- **Sandwich for nonuniform-optimal channels.** This is impossible:
  $S\preceq_{\rm mc}W$ forces $J'_W(0)=0$. The Z-channel needs a different comparison, such
  as Claim 2's KL-contraction route or a genuinely asymmetric polarization argument.

## References

- E. Abbe, C. Sandon, "A proof that Reed–Muller codes achieve Shannon capacity on symmetric
  channels," arXiv:2304.02509v1 (FOCS 2023), Theorem 1.
- A. El Gamal, "The capacity of a class of broadcast channels," IEEE Trans. IT 25(2), 1979
  (tensorization of more-capable order).
- Audited: `2026-12-03-codex-attack-reed-muller-dmc.md`.
