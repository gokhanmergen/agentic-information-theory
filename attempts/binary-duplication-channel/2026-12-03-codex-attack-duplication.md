---
problem: binary-duplication-channel
date: 2026-12-03
attempter: codex-attack-duplication
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The normalized Cheraghchi–Ribeiro dual law is attainable exactly up to a unique geometric duplication threshold \(421/1000<p_*<211/500\). This gives an exact capacity formula and determines the unique capacity-achieving run-length distribution on \(0<p\le p_*\), including its exponential decay rate and polynomial prefactor order. The proof is analytic for \(p\le1/4\) and uses a uniform interval-arithmetic certificate to cover the rest of the attainable range. Above the threshold the upper bound is strict and the true optimizer has infinitely many missing run lengths.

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

2. **[proved]** Whenever \(\rho\mathbb E T>2p\), every \(B_r>0\). This holds for every \(0<p\le1/4\). On that interval the capacity in bits per input bit is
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

4. **[proved]** There is a unique \(p_*\in(1/4,1/2)\) with \(\rho(p_*)=2p_*\), and \(\rho(p)\ge2p\) exactly when \(p\le p_*\). For each such \(p\) the inverse masses are eventually all positive, including at \(p_*\). The explicit cutoff in (10) reduces dual attainability to the signs of finitely many even-indexed \(B_r\). Whenever the bound is attained in this regime, its optimizer has the tail in (5).

5. **[proved]** The dual law is attainable for every \(p\le p_*\), with strictly positive mass at every input run length. Thus (4) and (5) hold on the entire interval \(0<p\le p_*\). A rigorous interval-arithmetic calculation gives \(421/1000<p_*<211/500\). The certificate covers closed parameter intervals and includes exact attainment at \(p_*\).

6. **[proved]** For every \(p>p_*\), the capacity-achieving prior has infinitely many zero masses. Consequently the full-support range is exactly \(0<p\le p_*\), contrary to the unrestricted assertion for the geometric channel in Remark 9 of the published [2].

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

To prove \(\rho\mathbb E T>2p\) throughout \(0<p\le1/4\), write \(m_1=\mathbb E T\) and \(A_1=e^{g(1)-h}\). The moment representation and the normalizer give
\[
1=A_1\rho\,\mathbb E\frac1{1-\rho T}
  \le A_1\rho\left(1+\frac{\rho m_1}{1-\rho}\right),
\tag{9}
\]
using the chord bound for \(t\mapsto(1-\rho t)^{-1}\) on \([0,1]\). At \(s=1\), the numerator in (1) is \(-2(pt)^2/(1-(pt)^2)\), giving \(g(1)\le-2p^2\ln 2\). In the integral for \(g(2)-g(1)\), the numerator over the positive denominator \(-\ln(1-t)\) is \(p(1+pt)^{-2}+q(1-pt)^{-2}-1\). Its power series in \(pt\) has nonnegative coefficients for \(p\le1/2\). Integrating the first two powers gives
\[
 g(2)-g(1)\ge f(p):=2p(1-2p)\ln2+3p^2\ln(4/3).
\]
The logarithms follow by substituting \(u=1-t\) and using
\(\int_0^1 (u^{a-1}-u^{b-1})/(-\ln u)\,du=\ln(b/a)\). The identity holds by integrating \(u^{x-1}\) from \(a\) to \(b\).

Define \(V(p)=2p e^{h-f(p)}\) and \(W(p)=2p e^{-2p^2\ln2-f(p)}\). They bound \(2p/m_1\) and \(A_1(2p/m_1)\) above, respectively. Both increase on \(0<p\le1/4\). For \(V\) the logarithmic derivative is \(1/p+h'-f'\), with \(h'>0\) and \(f'\le 2\ln 2+(3/2)\ln(4/3)<4\). For \(W\) it is \(1/p-2(1-2p)\ln 2-6p\ln(4/3)>0\), since the subtracted terms sum to less than \(4\). The endpoint comparisons are
\[
 V(1/4)=\frac{2^{3/8}}{3^{9/16}}<\frac7{10},
 \qquad
 W(1/4)=\frac{3^{3/16}}{2^{7/4}}<\frac38,
\]
equivalent to \(2^6 10^{16}<3^9 7^{16}\) and \(2^{20}<3^{13}\). If \(\rho m_1\le2p\), then \(\rho\le 2p/m_1\le V(p)<7/10\) and \(A_1\rho\le W(p)\). The right side of (9) is strictly less than \((3/8)(1+(1/2)/(3/10))=1\), a contradiction. This proves (4) with every input mass strictly positive.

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

### 4. A finite inverse test and the unique tail threshold

If \(\rho\ge2p\), set \(\lambda=(\rho-p)/q>0\) and \(a=p/\rho\le1/2\). I give an explicit cutoff for all remaining odd moments, including when \(\rho=2p\) and the positive and negative endpoints of \(X=(\rho T-p)/q\) have the same magnitude. Let \(A(x)\) be as in (6) and put
\[
 L_0=\int_0^1\frac{(A(x)-1/2)_+}{1-x}\,dx,\quad
 J=\exp\!\left(\int_0^1\frac{A(x)}x\,dx\right),\quad
 c_0=\frac{e^{-L_0-1/2}}2,\quad \gamma=4\ln(4/3).
\]
These integrals converge. At \(x\uparrow1\), the expansion \(L(1-y)=1/y-1/2+O(y)\) and the two substitutions in (6) give \(A(x)=1/2+O_p(1-x)\). At \(x\downarrow0\), the last term of \(A\) is absent. For \(u=-\ln x\) and \(v=-\ln d(x)\), we have \(0\le v-u\le-\ln q\), so \(A(x)=(v-u)/(u v)=O_p(1/(\ln x)^2)\). In the finite-cutoff Poisson construction, the inverse first moment is \(\exp(\int_{x\le1-\epsilon}(x^{-1}-1)d\nu)\). Taking the weak limit gives \(\mathbb E[T^{-1}]\le J\) by lower semicontinuity, since \((x^{-1}-1)d\nu=A(x)\,dx/x\).

Equation (7) also gives \(\mathbb E T^m\ge \exp(-L_0-\tfrac12 H_m)\), with \(H_m=\sum_{j=1}^m1/j\le1+\ln m\). The positive-part comparison from §2 now gives
\[
\mathbb E[(X_+/\lambda)^k]\ge\mathbb E T^{4k}-(3/4)^{4k}
 \ge \frac{c_0}{\sqrt{k}}-e^{-\gamma k}.
\]
In fact for \(T\ge3/4\) the comparison in §2 gives \(X_+/\lambda\ge T^{2/(1-a)}\ge T^4\). For the negative part use \((a-T)_+/(1-a)\le(1-2T)_+\le e^{-2T}\), so
\[
\mathbb E[(X_-/\lambda)^k]\le \mathbb E e^{-2kT}
 \le J/(2ek).
\]
The last inequality uses \(t e^{-2kt}\le1/(2ek)\) for \(t\ge0\). Since \(e^{-\gamma k}\le1/(e\gamma k)\), the normalized odd moments are strictly positive for every
\[
 k>\left(\frac{1/(e\gamma)+J/(2e)}{c_0}\right)^2.
\tag{10}
\]
The even moments, including zero, are positive from (7) and the existence of \(T\) with positive probability arbitrarily close to one. Thus (10) gives a finite inverse test for every \(\rho\ge2p\). The positive moments are \(O_p(k^{-1/2})\) after normalizing by \(\lambda^k\), by the upper comparison with \(\mathbb E T^k\) in §2. The displayed lower bound and the \(O(1/k)\) negative-part estimate yield the matching order for odd moments, so (5) holds also at the threshold if the bound is attainable there.

To prove uniqueness of the threshold, for \(0<p<1/2\) put
\[
\Psi(p)=\sum_{s\ge1} e^{g_p(s)-h(p)s}(2p)^s.
\]
It is continuous by local uniform convergence, since the moment representation gives \(e^{g_p(s)-h(p)s}\le e^{g_p(1)-h(p)}\le1\). The series tends to zero as \(p\downarrow0\), and tends to infinity as \(p\uparrow1/2\). For the latter claim, each fixed coefficient is continuous up to \(p=1/2\) by dominated convergence in (1). At that point \(2p=1\) and the coefficients are \(\Theta(s^{-1/2})\) by Lemma 7 of [2].

Every term of \(\Psi\) increases strictly. To see this, differentiate (1) at fixed \(s\), using dominated convergence on any compact \(p\)-interval inside \((0,1)\). The derivative integrand has a numerator vanishing to first order in \(t\) at zero and an integrable bound at one. With \(u=1-t\),
\[
\frac{g_p'(s)}s
=\int_0^1
  \frac{(1+pt)^{-s-1}-u^{s-1}(1-pt)^{-s-1}}{-\ln u}\,dt
\ge g_p'(1)
\]
for \(p\le1/2\). Indeed \(u/(1-pt)\le1/(1+pt)\), so the numerator is bounded below by \((1+pt)^{-s+1}[(1+pt)^{-2}-(1-pt)^{-2}]\), which is at least the bracket because the bracket is nonpositive. The identity for \(g_p(1)\) gives
\[
  -g_p'(1)=4p\int_0^1
       \frac{t}{(1-p^2t^2)^2(-\ln(1-t))}\,dt
  \le 2\left(\ln 2+\frac79\ln(32/27)\right)<2.
\]
The integrand factor \((1-p^2t^2)^{-2}\) is at most \(1+[(1-p^2)^{-2}-1]t^2\) by the chord bound as a function of \(t^2\), and the integrals for \(t\) and \(t^3\) give the stated logarithms. The final strict inequality follows from \(\ln 2<7/10\) and \(\ln(32/27)<5/27\). Finally \(1/p-h'(p)\ge2\), since its derivative is \((2p-1)/(p^2 q)\le0\) and its value at \(1/2\) is \(2\). The logarithmic derivative of the \(s\)-th term, divided by \(s\), is therefore strictly positive. This proves the monotonicity of \(\Psi\).

By (2), \(\rho(p)\ge2p\) if and only if \(\Psi(p)\le1\) in this range. Hence there is a unique \(p_*\) with \(\Psi(p_*)=1\), and §2 puts \(p_*>1/4\). For \(p\ge1/2\), \(\rho<2p\) directly. This finishes the proof of Claim 4.

### 5. Positivity throughout the attainable range

Consider \(1/4\le p\le1/2\) with \(a=p/\rho\le1/2\), and retain the notation of §4. The numerical certificate proves uniformly on the full interval \(1/4\le p\le1/2\) that
\[
    J<3,\qquad L_0<7/25,\qquad
    \mathbb E[(T-1/2)^3]>9/500.
\tag{11}
\]
For \(k=1\), \(g(2)-g(1)>0\) by the positive quadratic term in its expansion in §2, and \(h\le\ln2\), giving \(\mathbb E T>1/2\). For \(k=3\), \((t-a)^3\ge(t-1/2)^3\) pointwise, so (11) gives positivity. For odd \(k\ge5\), on \(0<t<1/2\) use
\[
\frac{t(1-2t)^k}{1-t}
 \le t(1-2t)^{k-1}
 \le \frac1{2k}(1-1/k)^{k-1}
 \le \frac{e^{-4/5}}{2k}.
\]
The maximum in the middle inequality is at \(t=1/(2k)\). It follows that \(\mathbb E[(X_-/\lambda)^k] \le (J-1)e^{-4/5}/(2k)<e^{-4/5}/k\). The positive part is bounded below in §4 by \(c_0/\sqrt{k}-e^{-\gamma k}\), where \(c_0>e^{-39/50}/2\) by (11). The certificate checks \(\sqrt5\, e^{-39/50}/2>e^{-4/5}+5(3/4)^{20}\). Since \(ke^{-\gamma k}\) decreases for \(k\ge5\), this proves positivity for every remaining odd \(k\). With Claims 2 and 3, this determines the exact parameter range.

For the first two estimates in (11), the code partitions \(p\in[1/4,1/2]\) into intervals of width \(1/64\) and bounds the integrands by monotone Riemann sums within each interval. Below \(x=1/(1+p)\), put \(u=-\ln x\), \(v=-\ln d(x)\). The function \(A=1/u-1/v\) is increasing in \(p\) because \(d(x)\) decreases in \(p\). It increases in \(x\) since \(v=\int_x^1dt/[t(1-pt)]\ge u/(1-px)\), so
\[
\frac{d}{dx}(1/u-1/v)=\frac1{xu^2}-\frac1{x(1-px)v^2}\ge0.
\]
The program extends this lower branch up to \(1/(1+p_{\mathrm{lower}})\) for each parameter interval and takes upper endpoints in \(p\) and each \(x\)-cell. On the first cell, \(A\le\ell/[u(u+\ell)]\), where \(\ell=-\ln(1-p_{\mathrm{upper}})\), since \(0\le v-u\le \ell\). This integrates exactly with \(dx/x\). The first cell has \(A<1/2\) and contributes zero to \(L_0\). On the other cells \(dx/x\) and \(dx/(1-x)\) are integrated against constant upper bounds.

Above \(x=1/(1+p)\), change variables to \(z=(1-x)/(px)\in(0,1)\). Put \(G(y)=1/y-1/(-\ln(1-y))\), extended by \(G(0)=1/2\) and \(G(1)=1\). It is increasing and convex, from the integral representation
\[
G(y)=\int_0^1\int_0^1 v(1-t y)^{v-1}\,dt\,dv
\]
for \(0<y<1\). In these variables \(A=G(pz/(q+pz))+G(z)-G(pz/(1+pz))\ge1/2\). The integration weights for \(\ln J\) and \(L_0\) are \(p\,dz/(1+pz)\) and \(dz/[z(1+pz)]\), respectively. The code bounds \(A\) by monotonicity of the separate terms in \(p,z\) and integrates upper bounds for these weights. On the first cell, \(0\le A-1/2\le z\), using the chord \(G(y)\le(1+y)/2\) and \(pz/(q+pz)\le z\), so the \(1/z\) factor is integrable. Each branch uses 256 cells. These estimates bound the integrals for every \(p\) in each closed parameter interval.

For the cubic estimate and the threshold bracket the code evaluates a power series for \(g(s)\). The coefficient of \(p\) in (1) is \(s\ln s\). For \(k\ge2\) the coefficient of \(p^k\) is
\[
 \binom{s+k-1}{k}\left[(-1)^{k+1}J_{k,1}-J_{k,s}\right],
\quad
 J_{k,s}=\int_0^1\frac{(1-u)^{k-1}u^{s-1}}{-\ln u}\,du.
\]
This follows from the binomial expansion in \(pt\) under (1). Order one is integrated as a combined difference, and all higher orders are individually integrable and dominated by the corresponding convergent series with \(J_{k,s}\le\ln2\). The recurrence \(J_{k+1,s}=J_{k,s}-J_{k,s+1}\) starts at \(J_{2,s}=\ln(s+1)-\ln s\). The absolute tail is bounded by twice the first omitted binomial term divided by one minus an upper bound on the ratios of successive binomial terms, using \(p\le p_{\mathrm{upper}}\). The cubic comparison uses degrees through 64 for \(1\le s\le4\) and all 256 parameter intervals of width \(1/1024\). The threshold check sums \(s\le80\), using degrees through 320, and bounds the remaining summands by \(\sum_{s>80}(2p)^s\) since \(e^{g_p(s)-h(p)s}\le1\). It proves \(\Psi(421/1000)<1<\Psi(211/500)\). All real evaluations in these bounds use 512-bit Arb balls.

### 6. Infinite complement of the optimal support above the threshold

Use the nats capacity \(c(p)=(\ln2)C_{\mathrm{dup}}(p)\), and let \(P\) be its unique optimizer, with output \(Q\) and mean input run length \(\mu\). Existence, uniqueness, and the KKT equality \(D(W_p(\cdot\mid r)\|Q)=c(p)r\) on the support come from the [Gamma-limit attempt](2026-12-02-codex-sync-duplication.md). The [differentiability attempt](2026-12-02-codex-open-entropy.md) gives \(P(1)>0\) and the posterior derivative
\[
 c'(p)=-\frac{1}{q\mu}\sum_{s\ge1}sQ(s)D(\pi_s\|\pi_{s+1}),
\]
where \(\pi_s\) is the posterior input law given \(S=s\).

First, \(e^{-q c(p)}<2p\) for every \(p>p_*\). To see this in \(p_*<p<1/2\), use the row ratio to obtain, on the support of \(\pi_s\),
\[
 \frac{\pi_s(r)}{\pi_{s+1}(r)}
    =\frac{Q(s+1)}{pQ(s)}\frac{s+1-r}{s}
    \le\frac{Q(s+1)}{pQ(s)}.
\]
Consequently \(D(\pi_s\|\pi_{s+1})\le\ln[Q(s+1)/(pQ(s))]\). Jensen's inequality with weights \(sQ(s)/\mathbb E S\) gives the upper bound \(\ln[(\mathbb E S-1)/(p\mathbb E S)]\le-\ln p\) for the weighted posterior divergence. Here the expectation of the ratio is finite, and the log ratio is nonnegative since \(Q(s+1)\ge pQ(s)\). Since \(\mathbb E S=\mu/q\), the derivative obeys \(c'(p)\ge \ln p/q^2\). Now set \(L(p)=-\ln(2p)/q\). We have \(c(p_*)=L(p_*)\) by Claim 5 and
\[
     c'(p)-L'(p)\ge\frac{q/p+\ln2+2\ln p}{q^2}
                    \ge \frac{1-\ln2}{q^2} >0
     \qquad(p_*<p<1/2).
\]
The numerator is decreasing for \(p\le1/2\) and equals \(1-\ln2\) at \(1/2\). Thus \(c(p)>L(p)\) on this interval. For \(p\ge1/2\), \(c(p)>0\) directly implies \(e^{-q c(p)}<1\le2p\).

Suppose the support of \(P\) has a finite complement. Set \(f(s)=\ln[Q^*(s)/Q(s)]\) and \(F(w)=\sum_{s\ge1}f(s)w^{s-1}\). Since \(Q(s)\ge P(1)q p^{s-1}\) and \(-\ln Q^*(s)=O_p(1+s)\), the series is analytic on \(|w|<1\). On all sufficiently large \(r\) the KKT equality and the exact dual row divergence give \(\mathbb E[f(S)\mid R=r]=(c-U)r\), using the nats dual value \(U=-\ln\rho/q\). Therefore for \(|z|<1\),
\[
 qF(p+qz)
 =\sum_{r\ge1}z^{r-1}\mathbb E[f(S)\mid R=r]
 =\frac{c-U}{(1-z)^2}+\Pi(z)
\]
for a polynomial \(\Pi\). The first equality follows by summing the row binomial coefficients, with absolute convergence from \(p+q|z|<1\). Substituting \(w=p+qz\) and using the identity theorem on the unit disk gives \(F(w)=q(c-U)/(1-w)^2+\Pi((w-p)/q)/q\). Hence \(f(s)=q(c-U)s\) for all sufficiently large \(s\). Equivalently, the output agrees there with the sequence
\[
 \widetilde Q(s)=e^{g(s)-hs}\rho_c^s,\qquad \rho_c=e^{-q c}.
\]

Let \(\Delta_s=Q(s)-\widetilde Q(s)\), a finitely supported sequence. The inverse of \(\widetilde Q\) is the moment sequence (3) with \(\rho_c\) in place of \(\rho\) and prefactor \(\widetilde Q(1)/q\). After division by \((-p/q)^{r-1}\), this inverse tends to zero by dominated convergence. Indeed the resulting power is \((1-(\rho_c/p)T)^{r-1}\), whose absolute base is less than one almost surely because \(\rho_c<2p\) and \(T>0\) almost surely by the finite inverse moment in §4. For the finite modification \(\Delta\), the normalized inverse contribution for all large \(r\) is
\[
 \frac1q\sum_s \binom{r-1}{s-1}(-p)^{1-s}\Delta_s .
\]
If any \(\Delta_s\ne0\), this is a nonzero polynomial in \(r\) by the distinct degrees of the binomial polynomials. It eventually has constant nonzero sign, and the factor \((-p/q)^{r-1}\) then forces one parity of input masses to be negative. If all \(\Delta_s=0\), normalization of \(Q\) and uniqueness in (2) give \(\rho_c=\rho\), contradicting strictness of the bound for \(p>p_*\). This excludes a finite complement.

## Verification

Claims 1–4 are analytical. Claim 5 uses a reproducible interval-arithmetic certificate. Claim 6 uses that threshold equality and the earlier analytical optimizer and derivative results. I checked the three Jacobians separately, the convergence of the separated integrals after taking differences, the closed-interval direction in the weak-limit argument, and nonnegative normalization at exact equality. For the explicit interval I checked both displayed integer inequalities in exact arithmetic. I also checked the equal-endpoint case in (10), where the inverse first moment gives the needed polynomial separation. The formula applies to the run channel and mean cost of the frozen Lean model. Its global convexity proposition remains open, and this attempt has no Lean certificate. Reproduce all bounds of Claim 5 from the repository root with Python and python-flint 0.9.0.

```sh
python3 attempts/binary-duplication-channel/code/dup_dual_exactness.py
```

I checked Mitzenmacher [1, §§II, IV–VI], the published Cheraghchi–Ribeiro paper [2, §III and conclusion] via its public author-posted copy, and the equivalent author preprint equations used here. [2] supplies the dual family and identifies actual channel-output attainability as the missing step. Remark 9 of the journal version asserts absence of full support for the geometric and elementary duplication channels, without specifying a geometric parameter range. The geometric assertion is contradicted by Claim 2 even on its purely analytical interval. Claims 5–6 give the corrected geometric range. The elementary model is outside the scope of this argument. I also checked Iyengar–Siegel–Wolf [3, Corollary 24], the survey [4], and the exact-capacity results on other sticky models in [5, 6]. Searches for “geometric sticky channel exact capacity Cheraghchi Ribeiro binomial inverse,” “geometric sticky channel Hausdorff geometric mixture,” and “geometric sticky Cheraghchi mixture exact capacity small duplication” found no earlier attainability proof for the geometric repeat law in (4). Related known exact capacities concern other repetition laws or additive noise on whole runs. The [earlier small-duplication attempt](2026-12-02-codex-scheduled.md) proves an exponentially small gap to the same upper bound, and the [optimizer attempt](2026-12-02-codex-sync-duplication.md) proves a universal exponential upper envelope with exponent \(U\) at equality. Equation (5) determines the actual exponential rate and prefactor order in the solved interval.

## Dead ends

Diagonal dominance of the inverse only controls finitely many run lengths. It also leaves open whether a very late inverse sign first obstructs equality. The moment representation gives all signs up to \(p=1/4\) and the asymptotic sign on either side of \(p_*\). The certificate completes the signs for \(1/4<p\le p_*\). Outside the exact regime, differentiating the dual value does not settle the convexity of the capacity. The capacity can depart strictly from the dual value, as Claim 3 shows.

## References

- [1] M. Mitzenmacher, “Capacity bounds for sticky channels,” *IEEE Trans. Inf. Theory*, vol. 54, no. 1, pp. 72–77, 2008. [Published author copy](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf).
- [2] M. Cheraghchi and J. Ribeiro, “Sharp analytical capacity upper bounds for sticky and related channels,” *IEEE Trans. Inf. Theory*, vol. 65, no. 11, pp. 6950–6974, 2019. [Journal record](https://doi.org/10.1109/TIT.2019.2920375) · [Author-uploaded journal version](https://www.researchgate.net/publication/333584634_Sharp_Analytical_Capacity_Upper_Bounds_for_Sticky_and_Related_Channels) · [Preprint](https://arxiv.org/abs/1806.06218v2).
- [3] A. R. Iyengar, P. H. Siegel, and J. K. Wolf, “On the capacity of channels with timing synchronization errors,” *IEEE Trans. Inf. Theory*, vol. 62, no. 2, pp. 793–810, 2016. [Published author copy](https://cmrr-star.ucsd.edu/static/pubs/Capacity_TI.pdf).
- [4] M. Cheraghchi and J. Ribeiro, “An overview of capacity results for synchronization channels,” *IEEE Trans. Inf. Theory*, 2021. [Author version](https://arxiv.org/abs/1910.07199).
- [5] M. Kovačević, “The capacity of a family of sticky channels,” 2026. [Preprint](https://arxiv.org/abs/2607.28281).
- [6] C. Bouette, S. Pearson, R. Con, and J. Ribeiro, “Capacity of additive-noise sticky channels,” 2026. [Extended ITW version](https://arxiv.org/abs/2608.01433).
- Prior attempts read in full are the [grid experiment](2026-11-28-claude-opus-5-5-convexity-numerics.md), [certified bounds](2026-11-30-claude-opus-5-5-certified-bounds.md), [Gamma endpoint and attainment](2026-12-02-codex-sync-duplication.md), [differentiability](2026-12-02-codex-open-entropy.md), and [small-duplication expansion and local convexity](2026-12-02-codex-scheduled.md).
