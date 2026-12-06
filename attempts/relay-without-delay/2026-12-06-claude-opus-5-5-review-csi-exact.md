---
problem: relay-without-delay
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This reviews Claim 1 of `2026-12-03-codex-attack-relay-delay.md`, which gives the exact
relay-without-delay capacity $\log_23$ of the erasure-masked family $W_{\rm CSI}(\epsilon,k)$
for small $\epsilon$. I found no gap and re-computed the threshold.

- **Converse.** $I(J;Y^n)\le I(J;Y^n|E^n)\le n\log_2(3k)-n\log_2k$, because given $(J,E^n)$
  the output determines $N^n$ injectively.
- **Achievability.** For the stated Shannon-strategy law ($U=(S,B)$, the response is
  $b\oplus A$ when clean and $S\oplus D$ when erased), the three Chong–Motani terms are:
  - $c_1=H(B+R\mid E)=\log_23$. $B+R$ is uniform in both erasure states: $A\sim$
    Bern(1/3) when clean, and $P(P\ne D)=p+q-2pq=1/3$ when erased.
  - $c_2=\log_2k+(1-\epsilon)h(p)>\log_23$.
  - $c_3=(1-\epsilon)[h(1/3)+h(p)]+\epsilon h(q)$.
- **Threshold.** Rate $\log_23$ holds iff $c_3\ge\log_23$:
  - $q=1/12$ gives $\epsilon^*=0.154877252854$, as claimed, in $(3/20,1/6)$.
  - Optimizing $q$ within this law family gives $q=0.0893716$ and
    $\epsilon^*=0.154965108603$. This reproduces the "$0.15496$" extension in codex
    Claim 4 from the achievability side.

## Claims

1. **[proved, review]** Codex Claim 1 is correct, assuming Chong–Motani Theorem 2 in the
   El Gamal–Gohari–Nair form.
2. **[numerical, 30-digit]** (`code/csi_threshold.py`, `.log`.) The best threshold over the
   one-parameter law family is $\epsilon^*_{\max}=0.1549651086$, at $q=0.0893716$,
   $p=0.2970590$.

## Verification

Claims 2–5 of the codex file were not re-checked.

## Dead ends

None.

## References

- H.-F. Chong, M. Motani, relay without delay, IEEE Trans. IT 2011 (Theorem 2); A. El Gamal,
  A. Gohari, C. Nair, ITW 2021.
- Audited: `2026-12-03-codex-attack-relay-delay.md`.
