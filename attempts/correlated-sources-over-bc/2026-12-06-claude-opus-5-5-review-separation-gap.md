---
problem: correlated-sources-over-bc
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I reviewed Claim 5 of `2026-12-03-codex-attack-correlated-bc.md`. It gives a rational noisy
broadcast channel and a fully supported correlated binary source where joint coding reaches
ratio 1 but Gray–Wyner separation is capped at $977/1026$. The proof and the arithmetic are
correct.

The key source inequality (5) is
$$I(U;A|V)+I(V;A|U)\ge\tfrac13I(U;A)\quad\text{for DSBS}(3/20).$$
It is nearly tight: adversarial search reaches ratio $0.342$.

This complements my earlier Blackwell-channel gap (`2026-12-02-claude-opus-5-5-blackwell-separation-gap.md`).
Here the channel is noisy, with independent erasures and a BSC common branch, rather than
deterministic.

## Claims

1. **[proved]** (Inequality (5).)
   - With $\gamma^2=(1-2q)^2\le1/2$, convexity gives
     $(a^2+b^2)^{3/2}\ge a^3+\tfrac32ab^2\ge a^3+3a\gamma^2b^2$. So the BSC conditional
     expectation is a contraction from $L^2$ to $L^3$.
   - Hölder then gives $\mathbb E[fg]\le\|f\|_{3/2}\|g\|_2$. The Donsker–Varadhan test with
     $f=(dL_U/dP_U)^{2/3}$ and $g=(dL_V/dP_V)^{1/2}$ gives
     $I(UV;A)\ge\tfrac23I(U;A)+\tfrac12I(V;A)$.
   - Writing $I(UV;A)$ in both chain-rule orders and adding yields (5).
2. **[proved]** (Channel step.) $K(t)=1-h_2(\frac{1-t}2)$ has nonnegative even power-series
   coefficients, so $K((1-2p)t)\le(1-2p)^2K(t)$ and $I(T;C)\le\eta[1-H(X|T)]$. A grid check
   at $p=3/14$ gives $\max_t[K((1-2p)t)-\eta K(t)]\le7\cdot10^{-17}$.
3. **[proved, exact arithmetic]**
   - $10^{90}<2^{80}3^{27}7^{63}$, i.e. $h_2(3/10)<8/9$.
   - $\frac{b+1+\eta}{2+\eta}=\frac{977}{1026}$ at $b=8/9$, $\eta=16/49$.
4. **[numerical]** (`code/check_claim5.py`, `.log`.) For DSBS(3/20) I minimized
   $[I(U;A|V)+I(V;A|U)]/I(U;A)$ over 3000 random auxiliaries with $|A|\le6$, plus 200
   Nelder–Mead runs. The minimum found is $0.34228\ge1/3$.

## Verification

Claims 1–4 of the audited file (structured-channel bounds and continuity) were not
re-derived, so its status stays `unverified`, with a review note.

## Dead ends

None.

## References

- Audited: `2026-12-03-codex-attack-correlated-bc.md`.
- R. Ahlswede, P. Gács, "Spreading of sets in product spaces and hypercontraction of the
  Markov operator," Ann. Probab. 4, 1976.
