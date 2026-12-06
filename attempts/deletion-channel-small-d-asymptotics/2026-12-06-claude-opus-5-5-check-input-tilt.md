---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This independently checks Claim 1 of `2026-12-02-codex-cat-sync.md`. The finite-block
capacity-achieving input of the $n$-bit deletion channel has first derivative
$$P_n'(0)(x)=2^{-n}\ln2\,\bigl(a_n(x)-\bar a_n\bigr),\qquad a_n(x)=\sum_{\rm runs}\ell\log_2\ell,$$
and $R_n'(0)=-1+\bar a_n/n$.

- **Derivative formula.** Exact channel matrices with Blahut–Arimoto (converged to
  $10^{-17}$) at $d=10^{-3},2\cdot10^{-3}$, plus first-order Richardson extrapolation,
  reproduce the formula to relative error $\le3\times10^{-5}$ for $n=3,\dots,8$. The
  residual scales as $d^2$.
- **$R_n'(0)$.** I re-derived it by a short argument (Claim 2). The finite-$n$ values
  approach $c_1=0.2885$ slowly: $-0.270$ at $n=3$, $+0.071$ at $n=8$. This is the $O(1/n)$
  boundary penalty the audited file discusses.

## Claims

1. **[numerical]** (`code/check_input_tilt.py`, `.log`.)

   | $n$ | relative error |
   |---|---|
   | 3 | $1.7\times10^{-6}$ |
   | 8 | $3.0\times10^{-5}$ |

   For $n=5$ the one-sided quotient $(P(d)-U)/d$ has error $0.0254,0.0025,0.00025$ at
   $d=10^{-2},10^{-3},10^{-4}$: linear in $d$, as analyticity of $P_n$ at $0$ predicts.
2. **[proved]** $R_n'(0)=-1+\bar a_n/n$.
   *Proof.*
   - The output length reveals $K$, which is independent of $X$. So
     $J_n=\sum_kP(K=k)\,I(X;Y_k)$, where $Y_k$ is the result of $k$ uniform deletions.
   - At $d=0$ the maximizer is uniform and unique, so by the envelope theorem
     $R_n'(0)=n^{-1}\partial_dF_n(U,0)-0$.
   - To first order: $I(X;Y_0)=n$. Under $U$, $Y_1$ is uniform on $\{0,1\}^{n-1}$, and
     $H(Y_1|X)=\mathbb E\sum_{\rm runs}(\ell/n)\log_2(n/\ell)$.
   - Hence $\partial_dJ_n=-n-n\,\mathbb E H(Y_1|X)$, and adding
     $\partial_d\mathbb E\log_2\binom nK=n\log_2n$ gives $\partial_dF_n=-n+\bar a_n$.
   - As $n\to\infty$, $\bar a_n/n\to\sum_\ell2^{-\ell-1}\ell\log_2\ell=1+c_1$, because runs
     are geometric with mean 2. ∎

## Dead ends

- My first extrapolation used $(4D(d)-D(2d))/3$, which cancels a $d^2$ error rather than the
  $O(d)$ error of a forward difference. It left a spurious $10^{-3}$ residual. Corrected to
  $2D(d)-D(2d)$.

## Verification

Exact transition probabilities (subsequence-embedding counts), double-precision
Blahut–Arimoto. A numerical check of a proved claim, not a proof.

## References

- Y. Kanoria, A. Montanari, "Optimal coding for the binary deletion channel with small
  deletion probability," IEEE Trans. IT 59(10), 2013.
- Checked: `2026-12-02-codex-cat-sync.md`, Claim 1.
