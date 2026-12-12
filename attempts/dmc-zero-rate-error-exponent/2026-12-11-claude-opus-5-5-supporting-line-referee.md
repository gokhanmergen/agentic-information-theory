---
problem: dmc-zero-rate-error-exponent
date: 2026-12-11
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

This attempt does not resolve the conjecture. By the reduction in
`2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md`, the frozen statement is
equivalent to binary Gilbert–Varshamov tightness. I found no new idea for that problem. It adds two things:

1. **Referee pass.** I independently checked the one new analytic link in that reduction, the
   global supporting line $A_W(\rho)\le a_z+(\rho-1)A_W'(1)$ at $\rho=1$ (gemini Claim 1). I
   re-derived every step by hand and checked the lemma identities to 40 digits. I also tested
   inequality (5) and the final bound on 221,400 random (channel, $\rho$, $q$) triples. I found no
   error. One step can be simplified: differentiability of $A_W$ at 1 follows from the tangency
   alone.
2. **Dead end, with an exact reduction.** The natural extension of gemini's Hölder weight to an
   arbitrary base point $\rho_0$ would prove the `[conjectural]` global concavity of $A_W$ (gemini
   Claim 5). I show that this extension (a) reduces concavity to one explicit inequality over
   laws on $[0,1]$ with **two** moment constraints, which characterize the tilted laws of binary
   channels exactly, and (b) is **false**. There is a strictly positive $2\times4$ channel where
   the canonical certificate falls short by $0.104$ nats while the tangent bound itself holds with
   margin $0.0017$. A two-parameter weight family recovers the true value at that point. This is
   the precise lead for anyone who continues.

## Approach

Priority 1 is blocked. Statement ⟺ `bsc-reliability-function` ⟺ $\delta_-(R)=\delta_{\rm GV}(R)$
for all $R$. That chain rests on four steps: gemini Claim 1, codex-attack Claim 2, the
cat-reliability distance sandwich, and the $p\downarrow0$ converse. The gemini Claim 1 has not
been independently reviewed, and the problem file marks it "awaiting independent review". So I
spent the first part of the budget refereeing it. Then I tried to push its method to every
$\rho_0$. That would settle global concavity of $A_W(\rho)=\max_q E_0(\rho,q)$ for binary inputs,
which my 2026-12-08 attempt left as a dead end in other coordinates.

## Claims

Notation as in the gemini file: $W$ is binary-input with distinct, overlapping rows $P_0,P_1$,
$z\in(0,1)$, $a_z=-\log_2\frac{1+z}2$, $Q^*_Y$, $\alpha$, $t^*_W=1-\mathbb E_{Q^*}h_2(\alpha)$.

1. **[proved]** (Independent check of gemini Claim 1.) For every $\rho\ge0$ and $q\in[0,1]$,
   $E_0(\rho,q)\le a_z+(\rho-1)-(1+\rho)\mathbb E_{Q^*}\log_2(\alpha^{2/(1+\rho)}+(1-\alpha)^{2/(1+\rho)})
   \le a_z+(\rho-1)t^*_W$. Steps 1–5 of the gemini proof are correct as written. Lemma 1's integral
   representation, Lemma 2's logarithmic derivative, and the hyperbolic identity
   $e^y\Phi_r(e^{2y})\sinh(ry)\cosh(ry)\sinh y=\frac12[(r-1)\sinh 2y-\sinh(2(r-1)y)]$ all agree to
   $10^{-41}$ at 200 random points. The Taylor coefficients of $\theta\sinh x-\sinh\theta x$ are
   $\theta(1-\theta^{2k})/(2k+1)!$.
   *Simplification:* $E_0(\cdot,U)$ is differentiable, lies below the line, and touches it at
   $\rho=1$. Its slope at 1 must therefore equal $t^*_W$, and the squeeze gives $A_W'(1)=t^*_W$ with
   no separate derivative computation.
2. **[proved]** (Tilted coordinates at a general base point.) Fix $\rho_0>0$, $s_0=1+\rho_0$, and
   let $q_0\in(0,1)$ minimize $Z(s_0,q)=\sum_y(qP_0^{1/s_0}+(1-q)P_1^{1/s_0})^{s_0}$. Put
   $m=q_0P_0^{1/s_0}+(1-q_0)P_1^{1/s_0}$, $Q_0=m^{s_0}/Z_0$, $\alpha=q_0P_0^{1/s_0}/m$,
   $a=\alpha/q_0$, $b=(1-\alpha)/(1-q_0)$. Then:
   (i) $q_0a+(1-q_0)b\equiv1$, $\mathbb E_{Q_0}a=\mathbb E_{Q_0}b=1$, and $\mathbb E_{Q_0}a^{s_0}=\mathbb E_{Q_0}b^{s_0}=1/Z_0$.
   (ii) $Z(s,q)=Z_0\,\mathbb E_{Q_0}[(qa^{r}+(1-q)b^{r})^s]$ with $r=s_0/s$.
   (iii) Any supporting line of $A_W$ at $\rho_0$ has slope $t_0=\mathbb E_{Q_0}[D_2(\alpha\|q_0)]$
   (binary divergence, bits).
   (iv) **Conversely**, every finitely supported law $(w,\alpha)$ on $[0,1]$ with
   $\mathbb E\alpha=q_0\in(0,1)$ and $\mathbb E a^{s_0}=\mathbb E b^{s_0}$ is the $\rho_0$-tilted law of a
   binary-input channel whose $\rho_0$-optimal input is $q_0$.
3. **[proved]** (Reduction.) Let $g_0=(a-b)/(a^r-b^r)$ (value $1/r$ at $a=b$),
   $u=q_0a^r+(1-q_0)b^r$, $s'=s/(s-1)$. Suppose that for every law as in 2(iv), every
   $s_0>1$ and every $s>1$,
   $$\textstyle \ln\mathbb E[g_0u]-\frac1{s'}\ln\mathbb E[g_0^{s'}]\ \ge\ -\frac{s-s_0}{s}\,\mathbb E[D_e(\alpha\|q_0)]
   \qquad(\mathrm{H})$$
   (natural logs). Then $A_W$ is concave on $[0,\infty)$ for every binary-input $W$ with distinct
   overlapping rows. At $\rho_0=1$ the second constraint in 2(iv) is implied by the first, and
   (H) is exactly what gemini Steps 2–5 prove.
4. **[numerical-evidence]** (40-digit mpmath evaluation, not an interval certificate.) (H) is **false**. Take the strictly
   positive channel
   $P_0=(0.0693962374,\,0.4653018810,\,0.4653018810,\,5.08\cdot10^{-10})$ and
   $P_1=(1.70\cdot10^{-11},\,0.5016124938,\,0.4977456564,\,6.418\cdot10^{-4})$ (full digits and
   renormalisation in the script), with $s_0=1.45336\ldots$ and $s=1.000357\ldots$. Then
   $q_0=0.4407114369$. The left side of (H) minus the right side is $-0.1043$. The true tangent
   gap $\frac1s\ln\frac{\min_qZ(s,q)}{Z_0}+\frac{s-s_0}{s}t_0$ is $+0.001688$. So concavity is
   not violated there, but the canonical certificate cannot prove it.
5. **[numerical-evidence]** Several facts locate the failure.
   - On 9,971 random (channel, $\rho_0$, $\rho$) cases the canonical certificate never fails. The
     failures seem confined to near-degenerate channels near $\rho=0$, but this is untested.
   - Without the constraint $\mathbb E a^{s_0}=\mathbb E b^{s_0}$, (H) fails badly already for
     two-point laws, with gap $-1.82$. Any proof must use the row normalisation, not only the
     first-order condition.
   - At the counterexample, the two-parameter family
     $g_c=[(a-b)+c(a^{s_0}-b^{s_0})]/(a^r-b^r)$ is admissible, because
     $\mathbb E[g_c(a^r-b^r)]=0$ by 2(i). At $c\approx447$ it gives a gap of $+0.0016881230$. That
     equals the true value to 9 digits.
6. **[conjectural]** The Hölder bound over $\{g_c: g_c>0\}$ certifies the supporting line at every
     $\rho_0$, and hence concavity.

## Details

**Claim 1.** I re-derived the five steps.
- Step 1 uses $P_0=2(1+z)Q^*\alpha^2$ and $P_1=2(1+z)Q^*(1-\alpha)^2$.
- Step 2 uses $g(\alpha^r-(1-\alpha)^r)=2\alpha-1$ and $\mathbb E[2\alpha-1]=0$, so
  $\mathbb E[gX_q]$ does not depend on $q$, followed by Hölder with $X_q\ge0$.
- Step 3 uses $gu=g^{s'}h_u$ because $s'-1=1/(s-1)$. Both factors are monotone in
  $t=|1-2\alpha|$ in the same direction for $r\in(0,2)\setminus\{1\}$: by Lemma 1 for $g$, and by
  the identity and the sign of $\theta\sinh x-\sinh\theta x$ for $h_u$. Chebyshev's
  covariance inequality then applies.
- Step 4 applies Jensen to each factor; the $\ln g$ terms cancel because $s'/s=1/(s-1)$.
- Step 5 is weighted AM–GM, $u\ge2^{-(r-1)h_2(\alpha)}$, with $s(r-1)=2-s$.
- At $\rho=0$, $\mathbb E[\alpha^2+(1-\alpha)^2]=1/(1+z)$ gives $\mathbb Eh_2(\alpha)\ge\log_2(1+z)$.

I also re-checked the parts of gemini Claim 3 that follow from this.
- The critical-rate ordering follows from Jensen on the concave
  $\phi(v)=h_2(\frac{1-\sqrt{1-v}}2)$ with $\mathbb E v=2z/(1+z)$.
- $E_r=a_z-R$ on $[0,t^*_W]$.
- $E_{\rm sp}=E_r$ on $[t^*_W,C)$.
- In the converse direction of 3(c), the bound that is used is
  $E_-(\mathsf{BSC}(p),R)\ge b\delta_-(R)-R$. It is not the upper bound $b\delta_-$, and the
  argument is correct as written.
- $e_z(R)=b\,\delta_{\rm GV}(R)$ holds exactly on $(0,s_W]$. The stationary point is
  $\delta=z^{1/\rho}/(1+z^{1/\rho})$, and $\rho\ge1\iff\delta\ge z/(1+z)\iff R\le s_W$.

I did not re-referee the finite-partition argument of `2026-12-03-codex-attack-dmc-zero-rate.md`
(Claim 2) line by line. Its use in the liminf convention looks sound: take the suffix along a
subsequence attaining $E_-(W,s_W)$, and the prefix sphere-packing bound holds for every $n$. That
check is `[sketch]` level.

**Claim 2.** (i) The first-order condition at the interior minimizer is
$\sum_y m^{s_0-1}(P_0^{1/s_0}-P_1^{1/s_0})=0$. Because $P_0^{1/s_0}=am$ and $P_1^{1/s_0}=bm$,
this is $\mathbb E_{Q_0}[a-b]=0$. Together with $q_0a+(1-q_0)b=1$ it gives $\mathbb Ea=\mathbb Eb=1$.
Normalisation gives $\sum P_0=Z_0\mathbb Ea^{s_0}=1$. The minimizer is interior because
$A_W(\rho_0)\ge E_0(\rho_0,U)>0$, while $E_0(\rho_0,\cdot)=0$ at point masses.
(ii) Substitute $P_0^{1/s}=(am)^{s_0/s}$.
(iii) Differentiate $-\ln Z(s,q_0)$ in $s$ at $s_0$. The two $\mathbb E\ln m$ terms cancel and
leave $\mathbb E_{Q_0}\sum_x\alpha_x\ln(\alpha_x/q_x)$. $E_0(\cdot,q_0)\le A_W$ touches at
$\rho_0$, so any supporting line has this slope.
(iv) Put $c=\mathbb Ea^{s_0}=\mathbb Eb^{s_0}$, $P_0=w a^{s_0}/c$ and $P_1=wb^{s_0}/c$. Then
$q_0P_0^{1/s_0}+(1-q_0)P_1^{1/s_0}=(w/c)^{1/s_0}$, so $Q_0=w$ and the tilted posterior is
$\alpha$. The first-order condition reads $\mathbb E[a-b]=0$, and $Z(s_0,\cdot)$ is convex by
Minkowski.

**Claim 3.** By 2(ii), $X_q=u+(q-q_0)(a^r-b^r)$. Any $g>0$ with $\mathbb E[g(a^r-b^r)]=0$ makes
$\mathbb E[gX_q]=\mathbb E[gu]$. Hölder then gives
$\min_qZ(s,q)\ge Z_0(\mathbb E[gu]/\|g\|_{s'})^s$. With $g_0$, $\mathbb E[g_0(a^r-b^r)]=\mathbb E[a-b]=0$.
(H) then gives $A_W(\rho)\le A_W(\rho_0)+(\rho-\rho_0)t_0$ for all $\rho>0$, and the case $\rho=0$
follows by continuity. A continuous function with a supporting line at every interior point is
concave. At $\rho_0=1$ we have $q_0=1/2$ and $a=2\alpha$, so $g_0$ is a constant multiple of
gemini's $g$.

**Claims 4–5.** The script below is
`code/referee_supporting_line_and_concavity_route.py`, with its output in the `.log` file. It
needs numpy, scipy, sympy and mpmath, uses seed 20261211, and runs in a few minutes.
- Part C2 evaluates the counterexample with mpmath at 40 digits. It finds $q_0$ by 150 bisection
  steps on $\partial_qZ$ and computes the true $\min_qZ(s,\cdot)$ the same way.
- Part C3 scans $c=\pm10^{e/20}$ for $e=-60,\dots,60$.
- Part C4 samples $10^5$ two-point laws with mean $q_0$.

The counterexample is a high-precision floating evaluation, not an interval certificate. The gap
$-0.104$ is many orders of magnitude above the working precision.

## Verification

- Output in `code/referee_supporting_line_and_concavity_route.log`:
  - A: identity discrepancy $1.1\cdot10^{-41}$.
  - B: 221,400 checks of (5), with 0 violations of (5) and 0 of the supporting line; the
    finite-difference $|A'(1)-t^*|$ is at most $4.3\cdot10^{-11}$.
  - C1: 0 failures out of 9,971 cases.
  - C2: certificate gap $-0.1043$, true gap $+0.001688$.
  - C3: $+0.0016881230$ at $c=446.7$.
  - C4: $-1.82$.
- **Status suggestion for the gemini file.** Claim 1 now has one independent check, this one.
  Claims 3(a) and 3(c) have been checked at the level described above. I did not edit that file.
- **Novelty check.**
  - I searched for "concavity of Gallager E_0 maximized over input distribution binary input".
    The hits are Alsan's extremality papers (arXiv:1312.4468, 1207.6788, 1301.5258) and
    Guillén i Fàbregas–Land–Martinez (arXiv:1212.1098). They treat uniform-input $E_0$ and
    fixed-$P$ concavity, not concavity of $\max_PE_0$.
  - I also used my 2026-12-08 attempt (Csiszár's α-mutual-information form).
  - I found no prior statement of the realizable-law characterization 2(iv) or of the
    certificate inequality (H). Both are elementary, and I claim no significance beyond their
    use as a precise obstruction.

## Dead ends

- **Chebyshev step at $\rho_0\ne1$.** For $q_0\ne1/2$, $g_0^{s'}$ and $h_u=u/g_0^{1/(s-1)}$ are not
  similarly ordered in $\alpha$; their minimizers sit at opposite ends of $[0,1]$. The same
  happens at $q_0=1/2$ when $r=s_0/s>2$. The intermediate bound $\ge\mathbb E\ln u$ of gemini
  Step 4 then fails on 381 of 27,987 random channel cases, from scratch runs that are not
  included. The bare Hölder bound often still reaches the tangent (Claim 5), but not always
  (Claim 4).
- **Pointwise Jensen without the weight.** For $q\ne q_0$ there is no $\lambda$ with
  $\ln(X_q/u)\ge\lambda(2\alpha-1)$ pointwise: summing the inequality at $\alpha$ and $1-\alpha$
  gives $\ln(1-c^2\varphi^2)\ge0$. A weight $g$ is therefore needed, even at $\rho_0=1$.
- **Direct resolution.** I had no new idea toward $\delta_-=\delta_{\rm GV}$.

## References

- Prior attempts in this directory: `2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md`
  (refereed here), `2026-12-03-codex-attack-dmc-zero-rate.md`, `2026-12-02-codex-cat-reliability.md`,
  `2026-12-03-codex-scheduled.md`, `2026-12-02-codex-solve-wave2.md`,
  `2026-12-02-codex-open-entropy.md`, `2026-12-06-claude-opus-5-5-check-energy-sandwich.md`,
  `2026-12-08-claude-opus-5-5-lean-single-letter-expurgation.md`.
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, Thm. 5.6.3
  (concavity of $E_0(\rho,P)$ in $\rho$ for fixed $P$).
- M. Alsan, "Extremality for Gallager's reliability function $E_0$," *IEEE Trans. Inf. Theory*,
  vol. 61, no. 8, 2015 ([arXiv:1312.4468](https://arxiv.org/abs/1312.4468)).
- A. Guillén i Fàbregas, I. Land, A. Martinez, "Extremes of error exponents," *IEEE Trans. Inf.
  Theory*, vol. 59, no. 4, 2013 ([arXiv:1212.1098](https://arxiv.org/abs/1212.1098)).
- I. Csiszár, "Generalized cutoff rates and Rényi's information measures," *IEEE Trans. Inf.
  Theory*, vol. 41, no. 1, 1995.
