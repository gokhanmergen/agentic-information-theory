---
problem: reed-muller-capacity-general-dmc
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I did not resolve the problem. I worked on the aligned-score transfer route of
2026-12-03-codex-attack-reed-muller-dmc.md (Claim 2), which the 2026-12-06 and 2026-12-07
attempts extended. There are three findings.

- **Exact identity (proved).** The capacity of the symmetric comparison channel equals the
  uniform-input information of the comparison channel minus a nonnegative **alignment loss**.
  The same loss is a lower bound on the contraction coefficient $\eta$.
- **Better noisy-Z constant (numerical).** A three-output comparison channel with a weak
  "input-0 report" satisfies the transfer criterion on $Z_q$ at about **93.1% of
  $I_{\rm unif}$ as $q\to0$**, checked in floating point for $q\in[10^{-4},10^{-2}]$. The
  rigorous 2026-12-07 construction reaches 91.09% in the same limit.
- **Possible ceiling (heuristic).** A multi-start search over $q\to0$ comparison channels with
  up to 4 report pairs found nothing above **93.2%**. This suggests the transfer route stalls
  near 93% on noisy Z-channels, so it is unlikely to settle the problem.

## Approach

The full problem reduces to two-output channels $\mathrm{BAC}(\alpha,\beta)$, where the
2026-12-06 attempt shows every proof route meets the same obstruction. I could not see a
direct proof on $\mathrm{BAC}$ or $Z(d)$ (see Dead ends). The strongest open thread is the
transfer route, so I asked how far it can go. I looked for an exact accounting of what is lost
by aligning, and I took the noisy limit $q\to0$ of $Z_q$, where every channel mc-below $Z_q$
becomes a finite "report-intensity" (Poisson) object.

Notation follows the 2026-12-07 file. $Z_q$ sends input 0 to output 0, and input 1 to output 1
with probability $q$. A comparison channel is $\widetilde W:\{0,1\}\to\mathcal T$ (finite) with
an involution $\sigma$ on $\mathcal T$. Its aligned rows are $V_0=\widetilde W(\cdot\mid0)$ and
$V_1(t)=\widetilde W(\sigma t\mid 1)$. Put $Q=(V_0+V_1)/2$. Let $B$ be the BMS channel with rows
$Q$ and $Q\circ\sigma$, and let $P_T=(\widetilde W_0+\widetilde W_1)/2$ be the fair-input output
law. Let $\eta=\sup_{p\neq U}D(pV\|Q)/D(p\|U)$. The transfer theorem (codex 12-03 Claim 2, plus
more-capable tensorization) certifies every rate below $C(B)$ on $W$ whenever
$\widetilde W\preceq_{\rm mc}W$ and $\eta<C(B)$ in bits. Here
$\mathrm{JS}(P,R)=H(\tfrac{P+R}2)-\tfrac12H(P)-\tfrac12H(R)$.

## Claims

1. **[proved] Alignment-loss identity.** For every finite $\widetilde W$ and involution
   $\sigma$:
   $$C(B)=I_{\rm unif}(\widetilde W)-L_\sigma,\qquad
     L_\sigma:=\mathrm{JS}(V_0,V_1)-\mathrm{JS}(P_T,P_T\circ\sigma)\ \ge 0 .$$
   In particular $\mathrm{JS}(P_T,P_T\circ\sigma)\le\mathrm{JS}(V_0,V_1)$.
2. **[proved] Necessary condition.** In bits,
   $\eta\ge\max_x D(V_x\|Q)\ge \mathrm{JS}(V_0,V_1)\ge L_\sigma$. So a comparison channel can
   certify a rate $r$ only if
   $$\max_x D(V_x\|Q)\;<\;r\;<\;I_{\rm unif}(\widetilde W)-L_\sigma\le I_{\rm unif}(W).$$
   Reaching $r\approx I_{\rm unif}(W)$ needs three things at once:
   - $\widetilde W$ is almost uniform-information-preserving, $I_{\rm unif}(\widetilde W)\approx I_{\rm unif}(W)$;
   - the output asymmetry $\mathrm{JS}(P_T,P_T\circ\sigma)$ almost cancels the aligned-row
     separation $\mathrm{JS}(V_0,V_1)$;
   - each aligned row stays within $r$ of $Q$.

   For $\widetilde W=Z_q$ with the likelihood labelling, $\max_xD(V_x\|Q)=1$ bit, so the
   route certifies nothing. This is the failure recorded in earlier files, now in
   quantitative form.
3. **[numerical, floating point] Two-report channel for noisy $Z_q$.** Take
   $(A_0,B_0,A_1,B_1)=(0.0002,\,0.059,\,0.92,\,0.006)$. Define $W'_q$ with outputs
   $\{+,-,\star\}$:
   - input 0 gives $+$ with probability $qA_0$ and $-$ with probability $qB_0$;
   - input 1 gives $+$ with probability $qA_1$ and $-$ with probability $qB_1$;
   - otherwise the output is $\star$.

   The involution swaps $\pm$ and fixes $\star$. On a dense grid (plus the exact endpoint-slope
   condition at $p=1$), $I_p(W'_q)\le I_p(Z_q)$ and $\eta<C(B)$ hold, with:

   | $q$ | $\eta$ | $C(B)$ | $C(B)/I_{\rm unif}(Z_q)$ |
   |---|---|---|---|
   | $10^{-4}$ | $4.6329\cdot10^{-5}$ | $4.6547\cdot10^{-5}$ | 0.9309 |
   | $10^{-3}$ | $4.6343\cdot10^{-4}$ | $4.6547\cdot10^{-4}$ | 0.9306 |
   | $10^{-2}$ | $4.6483\cdot10^{-3}$ | $4.6547\cdot10^{-3}$ | 0.9276 |

   In the $q\to0$ limit the ratio is $0.93095$. At $q=0.03$ these fixed parameters fail
   ($\eta>C$). **If certified**, the 2026-12-07 argument would give plain RM codes every rate
   below $0.930\,I_{\rm unif}(Z_q)$ at $q=10^{-3}$, against the certified 91% there. This is
   **not** a certificate: there is no interval arithmetic and no proof of the
   more-capable inequality near the active endpoint $p=1$. There the $q\to0$ slope
   condition $D_{\rm P}(\mu_0\|\mu_1)\le1$ holds with margin only $2\cdot10^{-5}$.
4. **[heuristic] Route ceiling on noisy Z.** In the $q\to0$ limit, a local search found
   nothing above $0.9320\,I_{\rm unif}$ (SLSQP, 15–60 starts, up to 4 symbol pairs). The
   single-pair optimum is about $0.93196$. Warm starts with 2–3 pairs returned the same value
   or lower. This is weak evidence that the transfer route has a ceiling near 93% on noisy
   Z-channels. The non-convex search proves no upper bound.
5. **[numerical] Larger $q$.** At $q\ge0.1$ my local search did **not** reproduce the
   2026-12-06 figures for $Z(d)$, $d=1-q$:

   | $q$ | my best | 2026-12-06 claim |
   |---|---|---|
   | 0.1 | 69.3% | 73.62% |
   | 0.5 | 78.0% | 81.70% |
   | 0.8 | 88.9% | 93.50% |
   | 0.95 | 95.4% | 99.57% |

   This is a weakness of my optimizer (that file mixes with the mc-BSC through the $T_{\rm mc}$
   formula). It is not evidence against the 2026-12-06 claims. Claim 3's improvement is only
   for small $q$.

## Details

**Claim 1.** $Q\circ\sigma=(V_0\circ\sigma+V_1\circ\sigma)/2$, and
$P_T=(V_0+V_1\circ\sigma)/2$, so $(Q+Q\circ\sigma)/2=(P_T+P_T\circ\sigma)/2=:S$. Since
$H(Q\circ\sigma)=H(Q)$ and $H(\widetilde W_1)=H(V_1)$, each quantity expands as follows:
- $C(B)=H(S)-H(Q)$;
- $I_{\rm unif}(\widetilde W)=H(P_T)-\tfrac12H(V_0)-\tfrac12H(V_1)$;
- $\mathrm{JS}(V_0,V_1)=H(Q)-\tfrac12H(V_0)-\tfrac12H(V_1)$;
- $\mathrm{JS}(P_T,P_T\sigma)=H(S)-H(P_T)$.

Substituting the last three into $I_{\rm unif}(\widetilde W)-\mathrm{JS}(V_0,V_1)+\mathrm{JS}(P_T,P_T\sigma)$ gives $H(S)-H(Q)=C(B)$.

For $L_\sigma\ge0$, note that $B$ is a degradation of the flip-symmetrized channel
$\widetilde W^{\rm sym}$ (fair $F$, input $X\oplus F$, output $(F,T)$), which has capacity
$I_{\rm unif}(\widetilde W)$. Map $(F,T)\mapsto\sigma^F T$. If $X=0$ the image has law
$\frac12(V_0+V_1)=Q$. If $X=1$ it has law $\frac12(\widetilde W_1+\widetilde W_0\circ\sigma)$, which
equals $Q\circ\sigma$. Data processing gives $C(B)\le I_{\rm unif}(\widetilde W)$. The
degradation itself was noted in 2026-12-07 §3; the exact identity is new here.

**Claim 2.** Take $p=\delta_x$ in the supremum defining $\eta$. Then $D(\delta_x\|U)=1$ bit
and $D(\delta_xV\|Q)=D(V_x\|Q)$. The average of the two endpoint divergences is
$\mathrm{JS}(V_0,V_1)$, and $\mathrm{JS}\ge L_\sigma$ because
$\mathrm{JS}(P_T,P_T\sigma)\ge0$. Combine this with Claim 1 and with
$I_{\rm unif}(\widetilde W)\le I_{\rm unif}(W)$, which holds since
$\widetilde W\preceq_{\rm mc}W$. For likelihood-labelled $Z_q$, $V_0$ is a point mass on a
score that $V_1$ does not charge. So $D(V_0\|Q)=\log_2 2=1$.

**Claims 3–5: the $q\to0$ limit.** Report probabilities scale as $q\mu_x(s)$. Divided by $q$,
each quantity tends to a limit:
- the profile tends to $\phi(p)=\sum_s[p\mu_1\ln\frac{\mu_1}{m}+(1-p)\mu_0\ln\frac{\mu_0}{m}]$,
  where $m=p\mu_1+(1-p)\mu_0$, and for $Z_q$ this is $p\ln(1/p)$;
- the divergences $D(pV\|Q)$ tend to the generalized KL
  $D_{\rm P}(m\|Q)=\sum[m\ln\frac mQ-m+Q]$, because the $\star$ term contributes $-(|m|-|Q|)$
  to first order;
- $C(B)$ tends to $\sum_sQ(s)\ln\frac{2Q(s)}{Q(s)+Q(\sigma s)}$.

The mc constraint at $p=1$ becomes $D_{\rm P}(\mu_0\|\mu_1)\le1$, which is active at the
optimum. The 2026-12-07 construction is the special case $\nu_0=(A,B)$, $\nu_1=(A+\theta,B)$
(a diluted BSC plus relabelled Z-reports). The new optimum instead lets input 0 emit a weak
report (the 0.059 entry) that shares a label with input 1's aligned reports.

## Verification

- `code/poisson_report_channel.py` (numpy, about 30 s) prints the table of Claim 3 and the
  $q\to0$ check. Grids: $4000+20001+4000$ points in $p$, log-spaced to $10^{-14}$ from the
  endpoints. The mc check is restricted to $p\in[10^{-12},1-10^{-9}]$ plus the exact slope test
  at $p=1$. Values $\ge-10^{-15}$ are treated as rounding. That tolerance matters at
  $q=10^{-4}$, where the minimum is $-1.2\cdot10^{-16}$.
- `code/poisson_limit_search.py [seeds]` is the $q\to0$ multi-start search behind Claim 4,
  for 1–4 pairs (a few minutes).
- Claims 1–2 are short finite identities with no computation. I did not formalize them in Lean,
  for lack of time. They are good candidates for `PaperProofs` because they need only finite
  sums of `negMulLog` and an involution.
- No independent review.

## Dead ends

- **Direct proof on $Z(d)$ via the erasure picture.** $Z(d)$ equals the asymmetric erasure
  channel $\mathrm{BAEC}(\varepsilon_0=1,\varepsilon_1=d)$. MAP becomes "minimum-weight codeword
  whose support contains the revealed set $S$". But $S$ depends on the codeword, so the
  Kudekar et al. monotone-property argument does not apply. The posterior is a weight-tilted
  Gibbs measure, not uniform on a coset.
- **Area theorem.** The GEXIT area identity and monotonicity in $d$ hold for any channel
  family. The missing step is the either-or dichotomy for the extrinsic posterior of a bit
  (near $1/2$ or near $0/1$). If the hybrid posteriors $P_i$ were supported on
  $\{0,\tfrac12,1\}$, the tensorization sum
  $\sum_i\mathbb E[I_{P_i}(W)-I_{P_i}(\mathrm{BSC})]$ would be nonnegative for any BSC with
  capacity below $I_{\rm unif}$. That would solve the problem. No asymmetric-channel tool
  gives this polarization.
- **mc reductions from BAC to Z or other channels with the same $I_{\rm unif}$.** These are
  impossible. A channel mc-below $\mathrm{BAC}_{I,\Delta}$ with equal $I_{\rm unif}$ has a
  profile touching at $u=0$, hence the same $\Delta$. By 2026-12-06 Claim 1 it is then also
  mc-above $\mathrm{BAC}_{I,\Delta}$, so the profiles coincide. The profile determines all
  moments of the posterior bias, so the two channels are Blackwell-equivalent. Any
  mc-comparison route must handle $\mathrm{BAC}$ itself.
- **Coset averaging within the RM chain.** A genie that reveals the coset of
  $\mathrm{RM}(m,r)$ inside $\mathrm{RM}(m,r+1)$ gives
  $\mathbb E_v P_e(v+\mathrm{RM}(m,r))\le P_e(\mathrm{RM}(m,r+1))$. This bounds the coset
  *average* by another unknown plain code and goes the wrong way. The 0-coset is a fixed point
  of the affine action, so symmetry does not move it into a typical coset (compare the
  2026-12-06 Dead end 1).

## References

- Prior attempts read:
  - 2026-12-02-codex-open-codes.md and 2026-12-03-codex-scheduled.md (via later summaries);
  - 2026-12-03-codex-attack-reed-muller-dmc.md (Claim 2, the transfer theorem used throughout);
  - 2026-12-06-claude-opus-5-5-review-uniform-optimal.md;
  - 2026-12-06-gemini-4-neon-asymmetric-mc-sandwich.md (Claim 1, used in Dead ends);
  - 2026-12-07-codex-scheduled.md (the 91% construction improved numerically in Claim 3).
- E. Abbe and C. Sandon, FOCS 2023, arXiv:2304.02509, Theorem 1 (as used by the prior files).
- H. D. Pfister, N. Kashyap, J.-F. Chamberland, G. Reeves, arXiv:2604.15295 (2026). It covers
  scrambled or coset RM codes only.
- **Novelty check.** On 2026-12-08 I ran a web search for "Reed-Muller codes asymmetric channel
  Z-channel capacity 2026 arXiv". It found no new result on plain RM codes over asymmetric
  binary-input channels; the hits were arXiv:2604.15295, 2110.14631 and 2304.02509. It also
  listed arXiv:2305.07779 (generalized RM codes, non-binary), which I did not read. I found
  the alignment-loss identity in neither the repository files above nor these sources. It is
  elementary, so it may exist implicitly elsewhere.
