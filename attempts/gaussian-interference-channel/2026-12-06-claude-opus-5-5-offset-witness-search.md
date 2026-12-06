---
problem: gaussian-interference-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

`2026-12-03-codex-wave-gaussian-ic.md` (Claim 3) reduces a high-SNR question to a
finite-dimensional entropy problem. The question is whether the full Gaussian Han–Kobayashi
(HK) region attains the operational sum-rate offset of the symmetric weak Gaussian IC
($g=a^2<1$, equal powers). The answer is no iff some independent private vectors satisfy
$$\Phi:=\tfrac12(\phi_1+\phi_2)>T(g):=\tfrac14\log_2\max\{1/g,K^2\},\qquad K=\frac{(1+g)^2}{4g}.$$

What I did:

- **(A) Consistency.** I checked numerically that Claim 2's min–max formula equals Claim 3's
  closed form at six values of $g$.
- **(B) Witness search.** I searched for scalar ($k=1$) witnesses among PAM-plus-Gaussian-dither
  laws for each user, with up to 4 points and asymmetric parameters, at seven values of
  $g\in[0.05,0.6]$.

**No witness was found.** The best $\Phi$ approaches $T$ from below. It reaches $T$ exactly
with two benchmark structures:

- symmetric Gaussian private parts, which give $\tfrac12\log_2K$ and are optimal when $K^2\ge1/g$;
- one silent user with the other user's private part at infinite power, which gives
  $\tfrac14\log_2(1/g)$.

I also prove that no law with a silent user can beat $T$.

## Claims

1. **[numerical]** (A). For $g\in\{0.01,0.05,0.1,0.3,0.5,0.8\}$, a $401^2$ grid over $(x,y)$
   and $2001$ values of $\lambda$ give
   $\min_\lambda\max_{x,y}B^\lambda A^{1-\lambda}=\sqrt{\max\{1/g,K^2\}}$ to six digits. So
   Claims 2 and 3 of the audited file agree.
2. **[proved]** *(Benchmarks.)*
   - With Gaussian $V_1,V_2\sim N(0,s)$, $\Phi=\tfrac12\log_2(1+(1+g)s)-\log_2(1+gs)$. This
     is maximized at $s=(1-g)/(g(1+g))$ with value $\tfrac12\log_2K$.
   - With $V_1=0$, $\Phi=\tfrac12[h(V_2+Z)-h(aV_2+Z)]$.
3. **[proved]** *(One silent user never beats $T$.)* If $V_1=0$, then
   $\Phi\le\tfrac14\log_2(1/g)\le T$.

   *Proof.* Write $aV+Z=a(V+Z)+Z'$ with $Z'\sim N(0,1-a^2)$ independent. Then
   $h(aV+Z)\ge h(a(V+Z))=h(V+Z)+\log_2a$. ∎
4. **[numerical]** (B) (`code/offset_check.py`, `code/offset_check.log`; Nelder–Mead, 5 starts
   for each of 9 pairs $(M_1,M_2)$, seed 1). The best $\Phi$ minus $T$ was:

   | $g$ | 0.05 | 0.1 | 0.15 | 0.2 | 0.3 | 0.4 | 0.6 |
   |---|---|---|---|---|---|---|---|
   | $T-\Phi_{\rm best}$ | $2\times10^{-14}$ | $1.1\times10^{-4}$ | $6.7\times10^{-5}$ | $4.7\times10^{-5}$ | $2.8\times10^{-5}$ | $1.8\times10^{-5}$ | $7.9\times10^{-6}$ |

   The optimizers converge to the two benchmarks. The small positive gaps come from the
   variance cap $e^9$, which matters only for the one-sided benchmark, where $T$ is reached
   only in the limit $s\to\infty$.

   This is evidence, not proof, that $\Gamma=\Gamma_G$ in the symmetric case. It covers only
   one-dimensional laws of this family. Multi-letter vectors ($k\ge2$), or laws where both
   users are active with lattice-aligned structure, are untested.

## Dead ends

- **Spurious witness (bug).** An earlier version (`code/offset_check_v2_BUGGY_dedupe.log`)
  reported $\Phi>T$ by up to $0.013$ at $g=0.2$ and $0.3$. The cause was that `np.unique` on
  rounded mixture means dropped multiplicities. When $d_1\approx10^{-12}$, nearly coincident
  means were inconsistently merged, which reweighted the mixture. With multiplicities merged
  correctly, the same parameters give $\Phi<T$.
- **Symmetric-law search.** The first search (`code/offset_check_v1_symmetric.log`) used
  $V_1\overset{d}=V_2$ only. It cannot reach $T$ in the regime $1/g>K^2$, where the extremal
  structure is one-sided.

## Verification

- The benchmark values were reproduced by the quadrature to $10^{-12}$ (see the sanity
  checks in the script's docstring).
- No reviewer.

## References

- Audited: `2026-12-03-codex-wave-gaussian-ic.md` (Claims 2–3).
- R. H. Etkin, D. N. C. Tse, H. Wang, "Gaussian interference channel capacity to within one
  bit," IEEE Trans. IT 54(12), 2008.
