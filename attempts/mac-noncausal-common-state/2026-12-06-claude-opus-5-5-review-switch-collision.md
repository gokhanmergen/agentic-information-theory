---
problem: mac-noncausal-common-state
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed the unrestricted switch-MAC converse (Claim 4) of
`2026-12-03-codex-attack-mac-state.md`, which is based on switch-sequence collisions, and
found no gap. It gives fair binary switch sum-capacity $\le0.847702202\ldots$. This
supersedes the $<0.92$ bound of `2026-12-03-codex-wave-mac-state.md`, which was written the
same day. Neither bound is recorded in the problem file.

The current window for the fair binary switch is
$$\log_2\varphi=0.694242\ \le\ C_{\rm sum}\ \le\ 0.847702.$$

I also solved the exact implicit form of the converse, keeping the positive part. At the
fair binary point it coincides with the closed form, because the positive part is inactive
at the maximizer. So the $0.8477$ value cannot be improved by sharper algebra within this
argument. Improvements need a different collision count.

## Claims

1. **[proved]** (Step check of codex-attack Claim 4.)
   - **Per-sender count.** Fix a typical $s$, a competitor $s'$ and the other messages.
     Collision plus correct decoding under $s$ forces sender $i$'s word on its
     $nd_i$ positions that $s'$ reassigns. Successful values of $M_i$ give distinct outputs
     differing only on $A_i(s)$. So the count is $\le M^{n(p_i+\epsilon-d_i)}$.
   - **Averaging.** The exponent average over senders is $(Lt-D)/k-\epsilon L$, using
     $\sum p_i=1$.
   - **Ball count.** $\binom nd(k-1)^d\le2^{nv_k(d/n)}$.
   - **Fano identity.** $H(Y^n|M)=nH-H(S^n|M,Y^n)$, since the output is deterministic
     given $(M,S)$ and $S\perp M$.
   - **Jensen step.** $H(S|M,Y)$ on the success event is valid.
   - **Integer certificate.** Rechecked: $(1+2\log_2(1+1/\sqrt2))/3=0.847702202109$.
2. **[numerical]** (`code/collision_bound_exact.py`, `.log`, mpmath at 40 digits, bisection
   on the least admissible gap $D^*$.) Exact implicit bound against the closed form:

   | switch | implicit bound | closed form |
   |---|---|---|
   | fair binary | 0.847702 | 0.847702 |
   | $P=(1/4,3/4)$ binary | 0.973517 | 0.973517 |
   | $P=(0.1,0.9)$ | trivial ($=L=1$) | 1.2017 (vacuous) |
   | $M=4$ fair | 1.723308 | 1.723308 |
   | $k=3$, $M=3$ uniform | 1.337514 | 1.337514 |

## Dead ends

- **Tightening via the positive part.** It gives no gain at the fair binary point (Claim 2).

## Verification

Review of `2026-12-03-codex-attack-mac-state.md` Claim 4 only; Claims 1–3 (affine decoders)
were not re-checked. A review note was added to that file.

## References

- Audited: `2026-12-03-codex-attack-mac-state.md`; compared:
  `2026-12-03-codex-wave-mac-state.md`.
