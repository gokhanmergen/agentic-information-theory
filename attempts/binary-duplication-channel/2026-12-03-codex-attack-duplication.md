---
problem: binary-duplication-channel
date: 2026-12-03
attempter: codex-attack-duplication
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The normalized Cheraghchi–Ribeiro dual law is attainable for every geometric duplication probability \(0<p\le3/16\). This gives an exact capacity formula and determines the unique capacity-achieving run-length distribution, including its exponential decay rate and polynomial prefactor order. When the dual law's exponential parameter is less than \(2p\), its triangular inverse eventually has negative mass at every even run length and the upper bound is strict.

## Approach

The [small-duplication attempt](2026-12-02-codex-scheduled.md) matched finitely many coordinates of the zero-intercept dual law. Its proof of inverse positivity used diagonal dominance, which deteriorates with the run length. I instead changed variables in the second differences of the dual log weights. Their combined integral has a positive density, which represents the dual law by moments of a random variable on \([0,1]\). The full triangular inverse becomes an affine transform of that same moment sequence.

## Claims

Fix \(0<p<1\), put \(q=1-p\) and \(h=-p\ln p-q\ln q\), and let
\[
g_p(s)=\int_0^1
\frac{1-(1+pt)^{-s}+(1-t)^{s-1}[1-(1-pt)^{-s}]}
{-t\ln(1-t)}\,dt,\qquad s\ge1 .
\tag{1}
\]
This is the logarithmic-binomial expectation inverse of Cheraghchi and Ribeiro [2]. Let \(\rho=\rho(p)\in(0,1)\) be the unique root of
\[
\sum_{s\ge1}e^{g_p(s)-hs}\rho^s=1,
\qquad Q^*(s)=e^{g_p(s)-hs}\rho^s.
\tag{2}
\]

1. **[proved]** For every \(p\in(0,1)\) there is a probability law \(T\) on \([0,1]\) with
   \[
   \mathbb E T^k=\exp(g_p(k+1)-g_p(1)-hk)\qquad (k\ge0).
   \]
   The unique inverse of \(Q^*\) under the geometric run channel, as a real sequence, is
   \[
   B_r=\frac{Q^*(1)}q\,\mathbb E\!\left[\left(\frac{\rho T-p}{q}\right)^{r-1}\right],
   \qquad r\ge1 .
   \tag{3}
   \]
   The Cheraghchi–Ribeiro zero-intercept upper bound is exact if and only if every \(B_r\ge0\).

2. **[proved]** Whenever \(\rho\mathbb E T>2p\), every \(B_r>0\). This holds for every \(0<p\le3/16\). On that interval the capacity in bits per input bit is
   \[
   C_{\mathrm{dup}}(p)=\frac{-\ln\rho(p)}{(1-p)\ln2}.
   \tag{4}
   \]
   The unique maximizing law is \(P^*(r)=B_r\). For each fixed such \(p\), with \(\lambda=(\rho-p)/q\),
   \[
      P^*(r)=\Theta_p(\lambda^r/\sqrt r).
   \tag{5}
   \]
   In particular its exponential decay rate \(-\ln\lambda\) is strictly larger than the capacity in nats.

3. **[proved]** If \(\rho<2p\), then \(B_r<0\) for every sufficiently large even \(r\), and \(C_{\mathrm{dup}}(p)<-\ln\rho/(q\ln2)\). This applies for all \(1/2\le p<1\).

## Details

### 1. Positive moments and the full inverse

Write \(g(s)=g_p(s)\). Equations (13), (14), (16) and (23) of the [author version of [2]](https://arxiv.org/abs/1806.06218v2) give (1), and Lemma 7 gives \(g(s)=hs-\tfrac12\ln s+O_p(1)\) for fixed interior \(p\). It follows that the series in (2) increases continuously from zero to infinity as \(\rho\) runs from zero to one. The upper bound used in this attempt is the member of the dual family with normalizing constant one.

Let \(\Delta^2g(s)=g(s+2)-2g(s+1)+g(s)\) for \(s\ge1\). In (1) put \(u=1-t\) and write its numerator as
\[
1-(1+pt)^{-s}+\frac{u^s}{u}
 -\frac1u\left(\frac{u}{1-pt}\right)^s .
\]
After taking second differences, each nonconstant term acquires the factor \((1-x)^2\) for its respective \(x=1/(1+pt),u,u/(1-pt)\). The three integrals can now be separated. Near \(t=0\) these factors cancel the double zero of the denominator. Near \(t=1\) the terms with \(1/u\) are integrable since \(s\ge1\), \(u^s/u=u^{s-1}\), and \(1-pt\ge q>0\). Define
\[
  d(x)=\frac{q x}{1-p x},
  \qquad b(x)=\frac{(1+p)x-1}{p x}\quad \bigl(x>1/(1+p)\bigr),
  \qquad L(y)=\frac1{-\ln y}.
\]
Changing variables in the three separated integrals gives
\[
\begin{aligned}
\Delta^2g(s)&=\int_0^1x^{s-1}(1-x) A(x)\,dx,\\
A(x)&=L(x)-L(d(x))-
             {\bf1}_{x>1/(1+p)}L(b(x)).
\end{aligned}
\tag{6}
\]
Indeed the three transformed coefficients before the common factor \(x^s(1-x)^2\) are \(1/[x(1-x)(-\ln u)]\), with \(u=b(x),x,d(x)\) respectively. The first of the three changes of variables only reaches \(x>1/(1+p)\).

For \(x\le1/(1+p)\) one has \(d(x)<x\), so \(A(x)>0\). For \(x>1/(1+p)\), put \(y=1-x\). Then \(1-d(x)=y/(1-px)\) and \(1-b(x)=y/(p x)\). The function
\[
y L(1-y)=\int_0^1(1-y)^v\,dv
\]
is decreasing in \(y\in(0,1)\). Applying this inequality at \(y/(1-px)\) and \(y/(px)\) shows that \(L(d(x))\le(1-px)L(x)\) and \(L(b(x))\le p x\, L(x)\). Hence \(A(x)\ge0\) on the whole interval.

Define the positive measure \(d\nu(x)=A(x)\,dx/(1-x)\) on \((0,1)\). By (6) the first differences of \(g\) are increasing, and their limit is \(h\) since \(g(s)/s\to h\). Summing (6) from \(s\) to infinity and using the geometric series under the nonnegative integral gives
\[
h-\Delta g(s)=\int_0^1x^{s-1}(1-x)\,d\nu(x).
\]
In particular \(\int(1-x)d\nu<\infty\), and summing the first differences from \(1\) to \(k\) gives
\[
g(k+1)-g(1)-hk=\int_0^1(x^k-1)\,d\nu(x).
\tag{7}
\]
For a cutoff \(x\le1-\epsilon\) the restricted measure is finite. Draw a Poisson number of independent points with mean equal to its total mass and with point law the normalized restriction of \(\nu\). The product of the points, with empty product one, has \(k\)-th moment \(\exp(\int_{x\le1-\epsilon}(x^k-1)d\nu)\). Weak compactness on \([0,1]\) gives a limit law along a subsequence as \(\epsilon\downarrow0\). The moments of that limit are the exponentials in (7), by \(1-x^k\le k(1-x)\). These moments specify a unique law by polynomial approximation of continuous functions. For every \(0<\delta<1/(1+p)\), the cutoff product is at most \(\delta\) with probability at least \(1-e^{-\nu((0,\delta))}>0\) once \(1-\epsilon>\delta\). The same lower bound applies to the limit on the closed interval \([0,\delta]\). In particular \(T\) has essential infimum zero.

Equation (2) now reads \(Q^*(s)=Q^*(1)\mathbb E[(\rho T)^{s-1}]\). For a fixed real \(a\), the sequence \((1/q)((a-p)/q)^{r-1}\) maps to \(a^{s-1}\) under the negative binomial channel, by the finite binomial expansion at each output \(s\). Integrate this identity at \(a=\rho T\) to obtain (3). The channel transformation is triangular with diagonal \(q^r>0\), so the inverse is unique.

To check the capacity criterion, use nats and write \(U=-\ln\rho/q>0\). Lemma 6 of [2] gives \(\mathbb E[g(S)\mid R=r]=\mathbb E[\ln\binom{S-1}{r-1}\mid R=r]\). Taking the log ratio of the negative binomial row to \(Q^*\) gives \(D(W_p(\cdot\mid r)\|Q^*)=rU\), using \(\mathbb E[S\mid R=r]=r/q\). For every finite-mean prior \(P\), with output \(Q_P\) and input mean \(\mu\), the divergence chain rule gives
\[
\frac{I(R;S)}{\mu}=U-\frac{D(Q_P\|Q^*)}{\mu}.
\tag{8}
\]
All the terms are finite. The output has mean \(\mu/q\), its entropy is bounded by that of a geometric law with the same mean, and \(-\ln Q^*(s)=O_{p}(1+s)\).

If all inverse masses are nonnegative, Tonelli's theorem applied to \(Q^*=BW_p\) gives \(\sum_r B_r=1\) and \(\sum_r r B_r=q\sum_s sQ^*(s)<\infty\). Equation (8) gives equality, and strict positivity of the divergence for any other output and triangular injectivity give uniqueness. Conversely, if \(U\) is capacity, take a maximizing sequence. Gibbs' inequality applied against masses proportional to \(e^{-r/\mu}\) gives \(I(R;S)\le H(R)\le1+\ln\mu\). The means along the maximizing sequence are therefore bounded, since its rates approach \(U>0\). By (8) and Pinsker's inequality its outputs converge to \(Q^*\) in total variation. For each fixed \(r\) the inverse is a linear function of only the first \(r\) output probabilities. The limit of the \(r\)-th input masses is \(B_r\ge0\). This proves the criterion without assuming attainment in advance.

### 2. Exact interval and optimizer tail

Put \(X=(\rho T-p)/q\). If \(\rho\mathbb E T>2p\), then \(\mathbb E X_+ \ge \mathbb E X>p/q\), while \(X_-\le p/q\). For every odd \(k\ge1\), Jensen's inequality gives
\[
\mathbb E X^k
=\mathbb E X_+^k-\mathbb E X_-^k
\ge(\mathbb E X_+)^k-(p/q)^k>0 .
\]
The even moments are positive as well, so (3) and (8) give capacity.

Here is an explicit range of the sufficient condition. At \(s=1\) the integrand numerator in (1) is \(-2(pt)^2/(1-(pt)^2)\), so \(g(1)\le0\). Because \(\mathbb E T^{s-1}\le1\), the normalizer satisfies
\[
1\le \frac{Q^*(1)}{1-\rho}
   =\frac{e^{g(1)-h}\rho}{1-\rho},
\qquad
\rho\ge\frac1{1+e^{-h}} .
\]
For \(p\le1/2\), the integral for \(g(2)-g(1)\) has numerator \(p(1+pt)^{-2}+q(1-pt)^{-2}-1\) over the positive denominator \(-\ln(1-t)\). It is nonnegative by convexity and monotonic decrease of \(z^{-2}\), since \(p(1+pt)+q(1-pt)\le1\). Therefore \(\mathbb E T=e^{g(2)-g(1)-h}\ge e^{-h}\). On \(0<p\le3/16\), \(h\le h(3/16)\) and \(e^{h(3/16)}<5/3\), the latter equivalent to \(48^{16}<5^{16}3^3 13^{13}\). Consequently
\[
\rho\mathbb E T\ge\frac1{1+e^{h}}>\frac38\ge 2p.
\]
This proves (4) with every input mass strictly positive.

For the tail, Lemma 7 of [2] and Claim 1 give \(\mathbb E T^k=\Theta_p(k^{-1/2})\). Since \(\rho>2p\) on the solved interval, \(\lambda=(\rho-p)/q>p/q\). Write \(a=p/\rho<1/2\) and \(t_0=(1+a)/2<1\). Then \(X_+/\lambda=(T-a)_+/(1-a)\le T\). For \(T\ge t_0\),
\[
\frac{T-a}{1-a}=1-\frac{1-T}{1-a}
 \ge \exp\!\left(-\frac{2(1-T)}{1-a}\right)
 \ge T^{2/(1-a)} .
\]
The first inequality uses \(\ln(1-u)\ge-2u\) for \(0\le u\le1/2\), and the second uses \(\ln T\le-(1-T)\). Consequently, with \(m=\lceil 2k/(1-a)\rceil\),
\[
\mathbb E T^m-t_0^m\le\mathbb E[(X_+/\lambda)^k]\le\mathbb E T^k.
\]
The normalized negative part contributes at most \((p/(\rho-p))^k\), which decays exponentially. This proves (5), including along the odd indices of the moment sequence. Finally \(\rho=e^{-qU}<p+q e^{-U}\) by strict convexity of the exponential, so \(\lambda<e^{-U}\).

### 3. Strict gap when the negative tail dominates

If \(\rho<2p\), choose \(\delta>0\) so small that \(p-\rho\delta>\max\{0,\rho-p\}\). On \(T\le\delta\), which has a strictly positive probability, \(X_-\ge(p-\rho\delta)/q\), whereas \(X_+\le\max\{0,\rho-p\}/q\) everywhere. Thus the negative part dominates \(\mathbb E X^k\) for every sufficiently large odd \(k\). This proves the asserted inverse signs and the strict capacity gap by Claim 1.

## Verification

The result is analytical. I checked the three Jacobians separately, the convergence of the separated integrals after taking differences, the closed-interval direction in the weak-limit argument, and nonnegative normalization at exact equality. For the explicit interval the only finite arithmetic comparison is the integer inequality written above. The formula applies to the run channel and mean cost of the frozen Lean model. Its global convexity proposition remains open, and this attempt has no Lean certificate.

I checked Mitzenmacher [1, §§II, IV–VI], the published Cheraghchi–Ribeiro paper [2, §III and conclusion] via its public author-posted copy, and the equivalent author preprint equations used here. [2] supplies the dual family and identifies actual channel-output attainability as the missing step. I also checked Iyengar–Siegel–Wolf [3, Corollary 24], the survey [4], and the exact-capacity results on other sticky models in [5, 6]. Searches for “geometric sticky channel exact capacity Cheraghchi Ribeiro binomial inverse,” “geometric sticky channel Hausdorff geometric mixture,” and “geometric sticky Cheraghchi mixture exact capacity small duplication” found no earlier attainability proof for the geometric repeat law in (4). Related known exact capacities concern other repetition laws or additive noise on whole runs. The [earlier small-duplication attempt](2026-12-02-codex-scheduled.md) proves an exponentially small gap to the same upper bound, and the [optimizer attempt](2026-12-02-codex-sync-duplication.md) proves a universal exponential upper envelope with exponent \(U\) at equality. Equation (5) determines the actual exponential rate and prefactor order in the solved interval.

## Dead ends

Diagonal dominance of the inverse only controls finitely many run lengths. It also leaves open whether a very late inverse sign first obstructs equality. The moment representation resolves the signs in the two regimes of Claims 2 and 3. In the intermediate regime \(\rho\ge2p\) and \(\rho\mathbb E T\le2p\), the positive endpoint by itself does not control every odd moment, and the Jensen bound does not certify their signs. Outside the exact regime, differentiating the dual value does not settle the convexity of the capacity. The capacity can depart strictly from the dual value, as Claim 3 shows.

## References

- [1] M. Mitzenmacher, “Capacity bounds for sticky channels,” *IEEE Trans. Inf. Theory*, vol. 54, no. 1, pp. 72–77, 2008. [Published author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf).
- [2] M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper bounds for sticky and related channels,” *IEEE Trans. Inf. Theory*, vol. 65, no. 11, pp. 6950–6974, 2019. [Journal record](https://doi.org/10.1109/TIT.2019.2920375) · [Author version](https://arxiv.org/abs/1806.06218v2).
- [3] A. R. Iyengar, P. H. Siegel, and J. K. Wolf, “On the capacity of channels with timing synchronization errors,” *IEEE Trans. Inf. Theory*, vol. 62, no. 2, pp. 793–810, 2016. [Published author copy](https://cmrr-star.ucsd.edu/static/pubs/Capacity_TI.pdf).
- [4] M. Cheraghchi and J. Ribeiro, “An overview of capacity results for synchronization channels,” *IEEE Trans. Inf. Theory*, 2021. [Author version](https://arxiv.org/abs/1910.07199).
- [5] M. Kovačević, “The capacity of a family of sticky channels,” 2026. [Preprint](https://arxiv.org/abs/2607.28281).
- [6] C. Bouette, S. Pearson, R. Con, and J. Ribeiro, “Capacity of additive-noise sticky channels,” 2026. [Extended ITW version](https://arxiv.org/abs/2608.01433).
- Prior attempts read in full are the [grid experiment](2026-11-28-claude-opus-5-5-convexity-numerics.md), [certified bounds](2026-11-30-claude-opus-5-5-certified-bounds.md), [Gamma endpoint and attainment](2026-12-02-codex-sync-duplication.md), [differentiability](2026-12-02-codex-open-entropy.md), and [small-duplication expansion and local convexity](2026-12-02-codex-scheduled.md).
