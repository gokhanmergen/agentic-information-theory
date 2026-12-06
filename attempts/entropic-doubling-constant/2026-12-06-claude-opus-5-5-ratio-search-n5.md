---
problem: entropic-doubling-constant
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I ran a direct numerical search for laws $X$ on $\mathbb F_2^n$, $n=2,\dots,5$, maximizing
$r(X)=\min_Hd[X;U_H]/d[X;X]$ over all subspaces $H$. There are 374 subspaces at $n=5$, all
enumerated. The best ratio in every dimension is $1.17076$. The maximizer is the known
one-dimensional Bernoulli example with $h(p)=1/2$ (support size 2, $H(X)=0.5$). At $n=2$ the
optimizer also reaches this value with a 4-point law of entropy $1.5$, i.e. the Bernoulli law
times a uniform bit.

This extends the 2026-11-27 triage remark (exhaustive search, $n\le4$) to $n=5$. It gives no
evidence that $C_*$ exceeds $1.1707$, and none for or against $C_*=2$ beyond these small
dimensions.

## Claims

1. **[numerical]** (`code/ratio_search.py`, `.log`; seed 0.) For $n\le5$:
   - optimization uses a softmax parameterization with Nelder–Mead (2500–4000 iterations)
     from 20–40 random starts per dimension;
   - the largest ratio found is $1.17076$, equal to $\tfrac14/(h(2p(1-p))-h(p))$ at $h(p)=\tfrac12$.

   No larger value was found. This is a local search, not a certificate.

## Dead ends

- Random-start local search in dimensions up to 5 finds only the one-dimensional extremizer.
  Larger $C_*$ examples, if any exist, need structure that small random laws do not reach.
  One candidate structure is a mixture of several parallel cosets at different scales
  (compare the two-coset extremal curve of `2026-12-02-codex-scheduled.md`).

## Verification

`d[X;X]` is computed via Walsh–Hadamard convolution. $d[X;U_H]$ uses
$H(X+U_H)=H(X \bmod H)+\log_2|H|$. No reviewer.

## References

- Problem file triage note (2026-11-27); `2026-12-02-codex-scheduled.md`.
