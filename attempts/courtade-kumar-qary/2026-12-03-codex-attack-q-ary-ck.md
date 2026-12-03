---
problem: courtade-kumar-qary
date: 2026-12-03
attempter: codex-attack-q-ary-ck
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A dimension-free high-noise interval for unrestricted \(q\)-ary quantizers is enlarged from \(2^{-68}q^{-11}\) to at least \(2^{-42}q^{-21/4}\), with a second bound of order \(q^{-5}\). The key estimate is a product-space degree-one stability inequality with an absolute constant independent of the alphabet and its atom probabilities. A separate closure theorem gives all-noise dictator optimality for combinations of arbitrary Boolean block functions of balanced binary coarsenings of an even alphabet.

## Approach

I first considered a reduction to binary Courtade–Kumar. Independent blocks of balanced coarsenings do reduce to binary experiments exactly. The reduction does not compare general joint partitions of the larger alphabet. For high noise I refined the moment argument of [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md) by expanding the product of a first-degree projection and its degree-two part, which avoids applying hypercontractivity in the stability step.

## Claims

1. **[proved]** On any finite independent product probability space, let \(F\) be an indicator, \(p=\mathbb E F\), \(b_i=\mathbb E[F\mid X_i]-p\), and \(v_i=\mathbb E b_i^2\). With \(V=\sum_i v_i\) and \(\varepsilon=\|F-p-\sum_i b_i\|_2^2\), one has
   \[
     \sum_{i<j}v_iv_j\le 7\varepsilon .
   \]
   If \(V>0\), there is a one-coordinate indicator with disagreement probability at most \(2\varepsilon+28\varepsilon/V\).
2. **[proved]** Let \(\rho=1-q\alpha/(q-1)\) and \(C_q(\rho)=I(X_1;Y_1)\) in nats. For arbitrary \(n\ge1\), \(q\ge2\), and \(0<\rho\le\max\{2^{-42}q^{-21/4},2^{-48}q^{-5}\}\),
   \[
      C_q(\rho)-I(f(X);Y)\ge
      2^{-31}q^{-3}\rho^2\min_{i,\pi}\Pr(f(X)\ne\pi(X_i)).
   \]
   In particular the only maximizers in this larger interval are the coordinate permutations.
3. **[proved]** Partition the input coordinates into independent blocks. In block \(j\) coarsen each symbol to \(r_j\mid q\) equiprobable groups and then apply any \(r_j\)-output quantizer for which the \(r_j\)-ary bound is valid at correlation \(\rho\). If \(\prod_j r_j\le q\), any deterministic combination of the resulting block outputs satisfies the \(q\)-ary conjecture. For even \(q>2\), this covers arbitrary Boolean functions on disjoint blocks of balanced binary-coarsened coordinates, with at most \(\lfloor\log_2 q\rfloor\) binary block outputs before their joint recoding. In this binary-block case the comparison is strict at every \(0<\rho<1\), apart from the binary alphabet itself.

## Details

### 1. An alphabet-independent stability estimate

Put \(A=p+S\), \(S=\sum_i b_i\), and \(B=2\sum_{i<j} b_i b_j\), the degree-two part of \(A^2-A\). Orthogonality and \(F^2=F\) give
\[
 \|B\|_2^2=\mathbb E[B(A-F)(A+F-1)].
 \tag{1}
\]
Each \(b_i\) has absolute value at most one. With \(w_i=b_i^2-v_i\), \(\mathbb E w_i=0\) and \(\mathbb E w_i^2\le v_i\). The three orthogonal coordinate degrees in
\[
 BS=2\sum_j(V-v_j)b_j+
         2\sum_{i<j}(w_i b_j+b_i w_j)+
         6\sum_{i<j<k}b_i b_j b_k
\]
have squared norms at most \(2V\|B\|_2^2,4\|B\|_2^2,3V\|B\|_2^2\), respectively. For degree one use \((V-v_j)^2\le V(V-v_j)\); for degree two apply \((x+y)^2\le2x^2+2y^2\) inside each pair; for degree three use \(3\sum_{i<j<k}v_iv_jv_k\le V\sum_{i<j}v_iv_j\). Orthogonality within each sum uses independence and centering. Because \(V\le p(1-p)\le1/4\),
\[
 \|B(A+F-1)\|_2\le \bigl(1+p+\sqrt{4+5V}\bigr)\|B\|_2\le5\|B\|_2 .
\]
Cauchy–Schwarz in (1) yields \(\|B\|_2^2\le25\varepsilon\), giving the asserted bound since \(\|B\|_2^2=4\sum_{i<j}v_iv_j\). Choose \(i\) maximizing \(v_i\). Then \(V(V-v_i)\le2\sum_{i<j}v_iv_j\le14\varepsilon\). Threshold \(\mathbb E[F\mid X_i]\) at \(1/2\), using \(\min(c,1-c)\le2c(1-c)\) to bound disagreement by \(2\mathbb E\operatorname{Var}(F\mid X_i)=2(\varepsilon+V-v_i)\).

### 2. High-noise comparison with improved cutoff

As in the scheduled attempt, work with uniform measure on \([q]^n\). Denote \(F_a=\mathbf1_{\{f=a\}}\), \(p_a=\mathbb EF_a\), \(P_a=T_\rho F_a\), with \(T_\rho\) the independent retain-or-resample operator. The orthogonal degree-\(k\) level has eigenvalue \(\rho^k\). Take
\[
 t=\frac{1}{2q^{1/4}},\quad
 \tau=\frac{t^4}{64}=\frac{2^{-10}}q,\quad
 d_0=\frac{2^{-13}}{q^2},\quad \eta=\frac{d_0\tau}{64}=\frac{2^{-29}}{q^3}.
\]
The elementary \(L^2\to L^4\) argument in the scheduled attempt works at this larger \(t\). For one coordinate, write \(z=m+b\) with \(\mathbb E b=0,\mathbb E b^2=v\). Use \(|\mathbb E b^3|\le\sqrt q\,v^{3/2}\), \(\mathbb E b^4\le qv^2\), and \(2|m|\sqrt v\le m^2+v\). The coefficients of \(m^2v\) and \(v^2\) in the resulting bound on \(\mathbb E(m+tb)^4\) are at most \(6t^2+2t^3\sqrt q\le7/4<2\) and \(qt^4+2t^3\sqrt q\le5/16<1\). Hence \(\|T_tz\|_4\le\|z\|_2\). Minkowski tensorizes this inequality by changing the order of the two block mixed norms. Self-adjointness also gives \(\|T_tz\|_2\le\|z\|_{4/3}\). If \(0<\rho\le t\), the centered \(2\to4\) and \(4/3\to2\) estimates gain a further factor \(\rho/t\) by applying the \(L^2\) spectral bound to the noise factor \(T_{\rho/t}\).

Let \(\varepsilon_a\) be the squared degree-\(\ge2\) energy of \(F_a\) and \(\Delta=\sum_a\varepsilon_a/p_a\) when all labels have positive mass. If all \(p_a\ge\tau\) and \(\Delta\le\eta\), each first-degree energy is \(V_a\ge p_a(1-p_a)/2\) because \(1-p_a\ge\tau\) and \(\eta\le\tau/2\). Claim 1 bounds the sum of disagreements with the rounded one-coordinate indicators by \((2+56/\tau)\Delta\le58\Delta/\tau<d_0\). Every rounded indicator is nonconstant. An overlap of two one-coordinate sets of positive mass would have mass at least \(1/q^2>d_0\). Consequently the rounded nonempty sets are disjoint and all use the same coordinate, and the \(q\) sets must be singletons. They give a coordinate permutation \(g\) with \(\Pr(f\ne g)\le d_0\).

For \(p>0\) put \(\phi_p(x)=x\ln(x/p)-x+p\). Use the exact inequalities \(0\le\phi_p(x)\le(x-p)^2/p\), \(|\phi_p(x)-(x-p)^2/(2p)|\le |x-p|^3/p^2\), as derived in the scheduled attempt by the logarithm bound and a third derivative estimate. For \(0<p_a<\tau\) the centered \(4/3\to2\) estimate bounds its information contribution by
\[
 \mathbb E\phi_{p_a}(P_a)\le (\rho/t)^2\sqrt{p_a}\le\rho^2/8 .
\]
Unused labels contribute zero. For \(p_a\ge\tau\) the centered \(2\to4\) estimate gives an absolute Taylor error at most \(\rho^3t^{-3}/\sqrt{p_a}\) per fiber. The sum of all errors for the tested quantizer and the dictator is therefore at most \(2^9\rho^3 q^{9/4}\). There is a second useful estimate: write \(F_a-p_a=S+J\) for its first-degree and high-degree parts. The fourth moment of \(S\), a sum of bounded independent centered terms, satisfies \(\mathbb ES^4\le p_a+3p_a^2\le4p_a\). Thus \(\mathbb E|S|^3\le2p_a\) by Cauchy–Schwarz. Also \(\|T_\rho J\|_4\le(\rho/t)^2\sqrt{p_a}\). For \(\rho\le t^2\), using \((x+y)^3\le4(x^3+y^3)\) for \(x,y\ge0\) yields
\[
 \mathbb E|P_a-p_a|^3\le12\rho^3 p_a .
\]
The sum of all Taylor errors for both quantizers is then bounded by \(2^15\rho^3q^2\).

In the asserted noise interval, \(\rho\le\min(t^2,1/(4q))\), and at least one remainder bound is at most \(\rho^2\eta/16\). The spectral inequality for common labels is
\[
 \|T_\rho(F_a-p_a)\|_2^2/p_a
 \le \rho^2[1-p_a-(1-\rho^2)\varepsilon_a/p_a].
\]
The dictator's sum of these squared-norm terms is exactly \(\rho^2(q-1)\). If \(k\ge1\) labels have mass below \(\tau\), then the total of \(1-p_a\) over the other labels is at most \(q-1-k(1-\tau)\). Even after adding the \(k\rho^2/8\) contributions, the quadratic comparison and remainder give a gap at least \(\rho^2\eta/4\). If all masses exceed or equal \(\tau\) but \(\Delta>\eta\), the quadratic gap is at least \(\rho^2(1-\rho^2)\eta/2\), and again the remainder leaves at least \(\rho^2\eta/4\).

For the remaining case let \(\delta=\Pr(f\ne g)\le d_0\). The centered local comparison from 2026-12-03-codex-scheduled applies with our new \(t\), as its comparison uses only the spectral estimates above, \(\rho\le1/(4q)\), and \(\delta\le1/(4q)\). Specifically, with \(G_a=\mathbf1_{\{g=a\}}\), interpolate using posterior \(Q_a=p_a+\rho(G_a-1/q)\) so \(Q_a\ge1/(2q)\). Expanding relative entropy around this reference gives a main negative tangent term at most \(-q\rho^2\delta/2\), an absolute remainder from the marginal displacement and tangent coefficients at most \((8q^3+8q^2)\rho^2\delta^2\), and posterior divergence bounded by \(4q\rho^2 t^{-2}\delta^{3/2}\). For the marginal remainder, the second derivative of \(\mathbb E[(x+\rho(G_a-1/q))\ln(x+\rho(G_a-1/q))]-x\ln x\) is at most \(8q^3\rho^2\) between \(x=1/q\) and \(x=p_a\). For the tangent coefficient, the derivative of \(\ln[(x+\rho(1-1/q))/(x-\rho/q)]\) is bounded in absolute value by \(4q^2\rho\) and its value at \(1/q\) is at least \(q\rho/2\). Self-adjointness and \(\sum_a\mathbb E[G_a(F_a-G_a)]=-\delta\) give the stated tangent bound. Finally, the centered \(4/3\to2\) estimate bounds the sum of squared posterior differences using \(\Pr(F_a\ne G_a)\le\delta\) and \(\sum_a\Pr(F_a\ne G_a)=2\delta\). This proves the stated posterior divergence estimate.

Our \(d_0\) ensures \((8q^3+8q^2)\delta\le q/16\) and \(4qt^{-2}\sqrt\delta\le q/8\) for \(q\ge2\). Hence the local gap is at least \(q\rho^2\delta/4\). In the other two cases the absolute gap \(\eta\rho^2/4\) also bounds \((\eta/4)\rho^2\) times the nearest-permutation disagreement since disagreement is at most one. This proves Claim 2.

### 3. Reduction for products of smaller-alphabet quantizers

For an equiprobable symbol grouping \(g\), \(\Pr(g(X)=a\mid Y=y)=(1-\rho)/r+\rho\,\mathbf1_{\{g(y)=a\}}\) when there are \(r\) groups. Thus the full noisy letter gives the same information about the grouped source as the grouped noisy letter. Across a block the compressed input and output form a uniform \(r\)-ary symmetric product experiment at the same correlation. Distinct blocks are independent. By data processing, information in any recoding of their joint quantizer outputs is therefore at most \(\sum_j C_{r_j}(\rho)\).

For fixed \(0<\rho<1\), extend \(C_q(\rho)\) as an explicit function of \(x=\ln q\ge0\). Write \(a=1-\rho\) and \(u=\rho e^x/a\). Then \(C(e^x)=\ln a+\rho(1+1/u)\ln(1+u)\). It is zero at \(x=0\). Its first and second derivatives in \(x\) are
\[
 \rho(1-\ln(1+u)/u),\qquad
 \rho(\ln(1+u)/u-1/(1+u)),
\]
both strictly positive by integrating \(1/(1+z)\) on \([0,u]\). Strict convexity from zero makes \(C_q/\ln q\) strictly increasing for \(q>1\). Hence
\[
 \sum_j C_{r_j}(\rho)
 \le\frac{C_q(\rho)}{\ln q}\sum_j\ln r_j\le C_q(\rho).
\]
Factors of size one have zero information. When all nontrivial factors have size two, use the proved binary Courtade–Kumar inequality for arbitrary Boolean functions on their blocks. For \(q>2\) each positive summand is strictly smaller than \((C_q/\ln q)\ln 2\). This establishes Claim 3. It is distinct from Cartesian-product fiber comparisons, since an arbitrary Boolean block partition may have fibers of non-Cartesian shape.

## Verification

I checked the orthogonal decomposition of \(BS\), its products in the same coordinate, the scaling of the two Taylor bounds, and the small-disagreement constants at \(q=2\) and as \(q\) grows. The product theorem uses the binary Courtade–Kumar theorem as a cited result. The frozen \(q\)-ary statement is unchanged and no new Lean proof is claimed.

## Dead ends

Grouping a symbol into several bits makes the bit noises within that symbol dependent. The binary theorem therefore does not apply separately to those bits when the Boolean block outputs reuse input coordinates. The high-noise stability argument suppresses general dependencies but relies on the noise level in Claim 2. It leaves the unrestricted intermediate- and low-noise problem open.

## References

- Prior attempts [dimension-free high noise](2026-12-03-codex-scheduled.md), [dimension-dependent endpoints](2026-11-29-m7mdd77-noise-endpoints.md), [Cartesian fibers](2026-11-29-m7mdd77-cartesian-fibers.md), [few output labels](2026-11-29-m7mdd77-small-output-quantizers.md), and [decision trees](2026-12-02-codex-open-entropy.md). The small-dimensional fiber-enumeration attempts are also summarized in the problem entry.
- T. A. Courtade and G. R. Kumar, “Which Boolean functions maximize mutual information on noisy inputs?” *IEEE Trans. Inf. Theory*, vol. 60, no. 8, pp. 4515–4525, 2014. [Published text](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf)
- Z. Chen et al., “A proof of the most informative Boolean function conjecture,” 2026. [Author text](https://arxiv.org/abs/2609.24931)
- A. Samorodnitsky, “The ‘Most informative boolean function’ conjecture holds for high noise,” 2015. [Author text](https://arxiv.org/abs/1510.08656)

I searched “q-ary Courtade Kumar high noise dimension-free quantitative,” “most informative quantization products alphabets,” and “Courtade Kumar binary coarse quantizers.” The preceding dimension-free attempt gives the quantitative baseline. The elementary degree-two product estimate and the improved \(q\)-dependence are the contributions here.
