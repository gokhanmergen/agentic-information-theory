---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-03
attempter: codex-attack-bernoulli-prior
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

An explicit positive binomial mixture gives an exponentially flat divergence reference on every fixed interior interval. Its capacity upper bound has an explicit second-order term, and the gap from capacity is of order \(n^{-1/2}\). An exact count-splitting and polynomial inversion argument shows how exponential *interior* agreement of the optimal output with this reference would imply the conjectured \(n^{2/3}\) lower bound on support. Establishing that agreement and proving the matching upper bound remain open.

## Approach

I tested the exponential-flatness proof of Firdaus, Barletta and Dytso for the amplitude-constrained Gaussian channel against the exact frozen binomial model. The conditional Gaussian entropy is independent of the input, whereas the binomial entropy is not. A choice of reference with harmonic-number coefficients absorbs the binomial drift with exponentially small error in the interior. I checked that the reference is induced by a positive prior, then replaced Gaussian deconvolution by exact polynomial inversion of binomial sampling.

## Claims

Use natural logs and write \(W_p=\operatorname{Bin}(n,p)\). Put \(H_j=\sum_{i=1}^j i^{-1}\), \(h_s=sH_{s-1}\) for \(s\ge1\), and \(h_0=0\). Define
\[
v_{n,s}=\binom ns e^{h_s+h_{n-s}-h_n},\qquad
Z_n=\sum_{s=0}^n v_{n,s},\qquad Q_n^{\mathrm r}(s)=v_{n,s}/Z_n.
\]

1. **[proved]** For all \(n\ge1\), \(Q_n^{\mathrm r}\) is the output of a probability prior \(\pi_n^{\mathrm r}\) on \([0,1]\). These priors have uniformly bounded densities on each compact subinterval of \((0,1)\). With continuous interpretation at \(p=0,1\),
   \[
   \begin{aligned}
   D(W_p\|Q_n^{\mathrm r})&=\ln Z_n-R_n(p),\\
   R_n(p)&=np\int_p^1 (1-u)^{n-1}\frac{du}{u}
   +n(1-p)\int_{1-p}^1(1-u)^{n-1}\frac{du}{u},\\
   0&\le R_n(p)\le (1-p)^n+p^n .
   \end{aligned}
   \]

2. **[proved]** For all sufficiently large \(n\), there is an absolute \(c>0\) such that
   \[
      c n^{-1/2}\le \ln Z_n-C_n\le 2/Z_n.
   \]
   Let \(\gamma\) be Euler's constant, \(d_j=\exp(h_j-(1+\gamma)j)/j!\),
   \(u_j=4^{-j}\binom{2j}{j}\) and \(a=(2e)^{-1/2}\). Then
   \[
      \ln Z_n=\tfrac12\ln\frac{n\pi}{2e}
        +\frac{2}{a\sqrt{\pi n}}\sum_{j=0}^{\infty}(d_j-a u_j)
        +O(n^{-1}).
   \]

3. **[proved]** Fix compact nondegenerate intervals \(J\subset\operatorname{int} K\subset(0,1)\). Let \(Q_n^*\) be the capacity-achieving output, and define
   \[
     E_n(K)=\sum_{s/n\in K}|Q_n^*(s)-e^{-C_n}v_{n,s}|.
   \]
   There are \(B,c>0\) depending only on \(J,K\) such that every optimal atom \(p\in J\) has
   \[
     \pi_n^*(\{p\})\le \frac{B}{m}
       + B\sqrt n\, e^{B m^2/n}\big(E_n(K)+e^{-c n}\big)
     \quad(1\le m\le n/4)
   \]
   for all sufficiently large \(n\). In particular, if \(E_n(K)=O(e^{-\eta n^\alpha})\) for some \(\eta>0\) and \(0<\alpha\le1\), then \(J\) contains \(\Omega(n^{(1+\alpha)/2})\) atoms of \(\pi_n^*\). The case \(\alpha=1/3\) would prove the lower half of the frozen conjecture.

## Details

### 1. Divergence identity and positive reference

For \(B\sim\operatorname{Bin}(n-1,p)\), the integral \(H_j=\int_0^1(1-t^j)/(1-t)\,dt\) gives
\[
  \mathbb E H_B=\int_0^p \frac{1-(1-u)^{n-1}}{u}\,du
      =H_{n-1}+\ln p+\int_p^1\frac{(1-u)^{n-1}}{u}\,du.
\]
Size bias in the binomial law gives \(\mathbb E_{W_p} h_S=np\,\mathbb E H_B\). Applying the same identity to \(n-S\) proves the divergence formula. Bounding \(1/u\) by \(1/p\) in the first integral and by \(1/(1-p)\) in the second gives the upper bound on \(R_n\). The formula at the endpoints follows by continuity.

For \(x\ge0\) use \(H_x=\int_0^\infty(1-e^{-xt})/(e^t-1)\,dt\). Integration by parts gives
\[
  K(x)=xH_x=\int_0^\infty(e^{-xt}-1+xt)\frac{e^t}{(e^t-1)^2}\,dt.
\]
The boundary terms vanish, and the Lévy–Khintchine formula gives a real random variable \(Y\) with \(\ln\mathbb E e^{xY}=K(x)\) for all \(x\ge0\). The Lévy measure is on the negative half-line, with reflected density \(\nu(t)=e^t/(e^t-1)^2\), and \(\int(1\wedge t^2)\nu(t)\,dt<\infty\). Full linear compensation is valid because \(\int_1^\infty t\nu(t)\,dt<\infty\). Let \(X=e^Y\) with probability \(e^{-1}\), and \(X=0\) otherwise. Then \(\mathbb E X^s=e^{h_s}\) for integers \(s\ge0\), using \(sH_s-1=sH_{s-1}\) for \(s\ge1\) and the zeroth moment one. Take two independent copies \(X_1,X_2\), tilt their joint law by \((X_1+X_2)^n\), and let \(\pi_n^{\mathrm r}\) be the law of \(X_1/(X_1+X_2)\) under this probability tilt. The event of zero denominator has zero tilted mass. Expanding the normalizing moment by the binomial theorem shows the resulting channel output is \(Q_n^{\mathrm r}\).

We next give the interior density estimate used in Claim 3. Write \(Y_b\) for \(Y\) tilted by \(e^{bY}\), \(b\ge0\). Its characteristic function has modulus
\[
  \exp\left[-\int_0^\infty (1-\cos(ut))e^{-bt}\nu(t)\,dt\right]
  \le \exp[-c_0 u^2/(1+b+|u|)]
\]
for an absolute \(c_0>0\), by integrating up to \(1/(1+b+|u|)\), where \(\nu(t)\ge c/t^2\) and \(1-\cos(ut)\ge c u^2t^2\). Integrating this bound separately on \(|u|\le1+b\) and its complement gives an \(L^1\) bound \(O(\sqrt{1+b})\). Fourier inversion bounds the density of \(Y_b\), and hence that of \(Y_b-Y_{b'}\) for independent variables, by \(O(\sqrt{1+b})\).

Given an observed count \(s\) under the reference, the joint law of \(X_1,X_2\) is tilted from their independent law by \(X_1^s X_2^{n-s}\). On its positive branch, \(Z=\ln(X_1/X_2)\) therefore has the law of \(Y_s-Y_{n-s}\). If \(s=0\) or \(n\), there is also an endpoint atom, which contributes no interior density. Put \(\mu_s=K'(s)-K'(n-s)\). For \(\eta n\le s\le (1-\eta)n\), exponential tilting of \(Z\) by \(e^{tZ}\) for \(|t|\le\eta n/2\) gives the density bound
\[
 f_s(z)\le C_\eta\sqrt n\,\exp[-t(z-\mu_s)+C_\eta t^2/n].
\]
Here \(K''(b)=\int u^2 e^{-bu}\nu(u)\,du=O((1+b)^{-1})\) and the tilted density has the same bound by Fourier inversion for \(Y_{s+t}-Y_{n-s-t}\). The harmonic-number asymptotics give \(K'(b)=\ln b+\gamma+1+O(1/b)\) for \(b\ge1\). This also follows by the integer asymptotics of \(K(b)\), bounding \(K'\) between the adjacent first differences since \(K\) is convex. For \(z\) in a fixed compact logit interval, \(|z-\mu_s|\) is uniformly bounded when \(\eta\) is fixed, so taking \(t\) a sufficiently small fixed multiple of \(n(z-\mu_s)\) proves
\[
 f_s(z)\le C\sqrt n\,e^{-c n(z-\ln(s/(n-s)))^2}
 \qquad(\eta n\le s\le (1-\eta)n).
\]
For \(s<\eta n\), use the positive tilt \(t=\eta n\). Choose \(\eta>0\) small enough that \(\ln(2\eta/(1-2\eta))\) is strictly below the compact logit interval. The derivative of \(K(s+t)+K(n-s-t)\) in \(t\), throughout \([0,\eta n]\), is at most \(K'(2\eta n)-K'((1-2\eta)n)\). Thus the tilted density formula yields \(f_s(z)\le C\sqrt n e^{-c n}\). The upper endpoint follows by reflection.

By Stirling's formula,
\[
 Q_n^{\mathrm r}(s)\le \frac{C}{\sqrt{(s+1)(n-s+1)}},
\]
as also follows from the convolution estimates below. In the central range this is \(O(n^{-1})\). The values \(\ln(s/(n-s))\) are spaced by at least \(4/n\), by the derivative of the logit function. Consequently the Gaussian sum over these values is \(O(\sqrt n)\), uniformly in \(z\). Averaging the two density bounds under \(Q_n^{\mathrm r}\) gives an \(O(1)\) logit density on the fixed interval. The logit change of variables has bounded Jacobian there, proving Claim 1.

### 2. Capacity comparison and normalization

The divergence identity implies \(C_n\le \ln Z_n\). Also, evaluating the mutual information at \(\pi_n^{\mathrm r}\) gives
\[
 \ln Z_n-C_n\le\mathbb E_{\pi_n^{\mathrm r}} R_n(\Theta)
    \le Q_n^{\mathrm r}(0)+Q_n^{\mathrm r}(n)=2/Z_n .
\]
For the strict improvement to the upper bound, take \(n\ge32\) and \(b=e^{-4}/17\). Modify \(v_{n,s}\) by subtracting \(b\) from its log at \(s=1,n-1\), and adding \(b/8\) at \(s=2,n-2\). Denote the new sum of the unnormalized weights by \(\widehat Z_n\). If \(p\ge16/(n+15)\) and \(p<1\), the ratio \(W_p(2)/W_p(1)=(n-1)p/[2(1-p)]\) is at least eight and the left pair of modifications has nonnegative expected log change. For \(0<p<16/(n+15)\), the first term of \(R_n(p)\), divided by \(W_p(1)\), is at least
\[
 \frac1{n(p+1/n)}
      \left(1-\frac1{n(1-p)}\right)^{n-1}\ge e^{-4}/17.
\]
The first bound integrates just over \([p,p+1/n]\), and the second uses \(p\le16/n\le1/2\). This pays for the decrease in expected log weight at \(s=1\). The same argument with \(1-p\) handles the right pair, and the endpoints obey the bound directly. Hence the new normalized law has divergence at most \(\ln\widehat Z_n\) at every input, giving \(C_n\le\ln\widehat Z_n\).

For \(j\to\infty\), Stirling's formula and \(H_{j-1}=\ln j+\gamma-1/(2j)+O(j^{-2})\) show \(d_j=(2\pi e j)^{-1/2}(1+O(j^{-1}))\). Write \(e_j=d_j-a u_j=O((1+j)^{-3/2})\). We have \(\sum_{j=0}^n u_ju_{n-j}=1\), by squaring the series for \((1-z)^{-1/2}\). The front factor \(n!\exp((1+\gamma)n-h_n)=\sqrt{2\pi e n}(1+O(n^{-1}))\) gives
\[
 v_{n,s}=\sqrt{2\pi e n}\,(1+O(n^{-1}))d_s d_{n-s}.
\]
The sum of \(e_j u_{n-j}\) is \((\pi n)^{-1/2}\sum_{j\ge0}e_j+O(n^{-1})\). For \(j\le n/2\) this follows from \(|u_{n-j}-(\pi n)^{-1/2}|=O((j+1)n^{-3/2})\), and the remaining sum uses \(|e_j|=O(n^{-3/2})\). Also \(\sum e_je_{n-j}=O(n^{-3/2})\) by splitting at \(n/2\). These estimates prove the expansion in Claim 2 and the bound on \(Q_n^{\mathrm r}(s)\) used above.

For fixed \(s\), \(v_{n,s}\to d_s\). In particular \(v_{n,1}\) is bounded away from zero and \(v_{n,2}/v_{n,1}\to e^{1-\gamma}/2<3/2\). For this value of \(b\), \(1-e^{-b}\ge b/2\) and \(e^{b/8}-1\le b/4\). It follows that \(Z_n-\widehat Z_n\ge b v_{n,1}/4\) for large \(n\). As \(Z_n=\Theta(\sqrt n)\), \(\ln Z_n-\ln\widehat Z_n\ge (Z_n-\widehat Z_n)/Z_n\ge c/\sqrt n\).

For later use the divergence identity also gives \(D(Q_n^*\|Q_n^{\mathrm r})\le \ln Z_n-C_n\). The formula for \(v_{n,s}\) and the integrable endpoint bound on \(Q_n^{\mathrm r}\) show that \(S/n\) under \(Q_n^{\mathrm r}\) tends weakly to \(\operatorname{Beta}(1/2,1/2)\), by Riemann sums on compact interior intervals. The same holds under \(Q_n^*\) by Pinsker. Since \(\mathbb E[(S/n-\Theta)^2]\le1/(4n)\), the optimal priors have this weak limit as well.

### 3. Exact local deconvolution

Split the trials into \(n_1=\lfloor n/2\rfloor\) and \(N=n-n_1\). The two counts \(S_1,S_2\) given the total \(s\) are obtained by a hypergeometric split independent of the parameter or prior. Given a parameter \(p\), the two counts are independent. Fix an interval \(J_1\) whose interior contains \(J\) and which is strictly inside \(K\). Use the gate \(G(S_1)=\mathbf 1_{\{S_1/n_1\in J_1\}}\). Given \(p\in J\), the gate has probability at least \(1-e^{-c n}\) for all sufficiently large \(n\). Given \(s/n\notin K\), it has probability \(O(e^{-c n})\) by Hoeffding's sampling-without-replacement bound. Finally its probability is \(O(e^{-c n})\) given any parameter outside a fixed compact interval \(J_2\) whose interior contains \(J_1\).

For a target atom at \(p_0\in J\) put \(t(p)=2\arcsin\sqrt p\), \(t_0=t(p_0)\), and
\[
 F_m(x)=m^{-2}\left|\sum_{j=0}^{m-1}e^{ijx}\right|^2,\qquad
 P_m(p)=F_m(t(p)-t_0)+F_m(t(p)+t_0).
\]
This is a nonnegative polynomial of degree at most \(m-1\) in \(p\), has value at least one at \(p_0\), and is bounded by two. The integral of \(F_m\) over a period is \(2\pi/m\). Claim 1, the bounded Jacobian of the arcsine coordinate on \(J_2\), and the gate tail bound give
\[
 \mathbb E_{\pi_n^{\mathrm r}}[\mathbb E_\Theta G(S_1)\,P_m(\Theta)]
 \le C/m+Ce^{-cn}.
\]

To undo the binomial smoothing by the second block, let \(T f\) be the conditional expectation of a prior function \(f(\Theta)\) given \(S_2\) in the channel with \(N\) trials and the Jeffreys prior. Let \(T^*\) denote its adjoint. In the orthonormal Chebyshev basis \(1,\sqrt2\cos(j t(p))\), the operator \(T^*T\) has eigenvalues
\[
 \lambda_{N,j}=\binom{2N}{N+j}/\binom{2N}{N}.
\]
Indeed the beta posterior expectation takes a monomial of degree \(j\) to a polynomial of degree \(j\) in the count with leading coefficient \(1/[(N+1)\cdots(N+j)]\), and a count monomial has binomial expectation with leading coefficient \(N(N-1)\cdots(N-j+1)\). Their composition preserves each degree space and is self-adjoint, which yields the diagonalization. Therefore \(A_m=T(T^*T)^{-1}P_m\), with the inverse taken on degree at most \(m-1\), satisfies \(\mathbb E_p A_m(S_2)=P_m(p)\) for every \(p\). Its \(L^2\) norm under the Jeffreys count law is at most \(2\lambda_{N,m-1}^{-1/2}\). Each Jeffreys count probability \(4^{-N}\binom{2s}{s}\binom{2(N-s)}{N-s}\) is at least \(c/(N+1)\). Also \(-\ln\lambda_{N,m-1}\le C m^2/n\) for \(m\le n/4\) by its product formula. Thus
\[
 \|A_m\|_\infty\le C\sqrt n\,e^{C m^2/n}.
\]

Set \(a_n=e^{-C_n}Z_n\), bounded by Claim 2. Comparing the expectation of \(G(S_1)A_m(S_2)\) under the optimal output to \(a_n\) times its expectation under the reference output costs at most \(\|A_m\|_\infty(E_n(K)+C e^{-cn})\). This follows by conditioning on the total and using the gate tail bound when \(s/n\notin K\). Under any prior the expectation is the integral of the nonnegative \(\mathbb E_p G(S_1)\,P_m(p)\). Under the optimal prior it is therefore at least \((1-e^{-cn})\pi_n^*(\{p_0\})\). Combining the estimates proves the finite bound. If \(E_n(K)=O(e^{-\eta n^\alpha})\), take \(m=\lfloor c' n^{(1+\alpha)/2}\rfloor\) with \(c'>0\) small enough to absorb the exponential amplification and to satisfy \(m\le n/4\). Uniformly over \(p_0\in J\) the atomic weights are \(O(1/m)\), and \(\pi_n^*(J)\) tends to the positive Jeffreys mass of \(J\). This proves the implication in Claim 3.

## Verification

The argument uses the frozen binomial kernel and its exact information maximizers, with a change from bits to nats. The harmonic identity, normalization and localized implication are analytic. The following finite checks validate the polynomial coefficients in the identity for \(\mathbb E H_B\) using exact rational arithmetic. They also verify the symmetry and endpoint normalization by algebraic equality of the log-weight exponents.

~~~python
from fractions import Fraction as F
from math import comb

systems = 0
for n in range(1, 31):
    harmonic = [F(0)]
    for k in range(1, n + 1):
        harmonic.append(harmonic[-1] + F(1, k))
    exponent = [(s * harmonic[s-1] if s else 0)
                + ((n-s) * harmonic[n-s-1] if s < n else 0)
                - n * harmonic[n-1] for s in range(n+1)]
    assert exponent[0] == exponent[-1] == 0
    assert exponent == exponent[::-1]
    for j in range(n):
        coefficient = sum(comb(n-1, s) * harmonic[s]
                          * (-1)**(j-s) * comb(n-1-s, j-s)
                          for s in range(j+1))
        expected = F((-1)**(j+1) * comb(n-1, j), j) if j else F(0)
        assert coefficient == expected
        systems += 1
print(systems, "exact binomial harmonic coefficient checks")
~~~

## Dead ends

The exponential residual in Claim 1 concerns a reference law. For the optimal law, writing \(g_n(s)=\ln(Q_n^*(s)/(e^{-C_n}v_{n,s}))\), the KKT inequality gives \(\mathbb E_p g_n(S)+R_n(p)\ge0\) for all \(p\), with equality on the optimal support. Transferring the Gaussian proof still requires a weighted estimate that compares multiplication on the parameter side of the binomial kernel to multiplication on the count side, with error absorbable in the localized norm. The Gaussian heat semigroup's conjugation calculation does not apply to the binomial kernel. A global divergence comparison alone supplies only a polynomial error, and the strict gap in Claim 2 explains why the unmodified reference cannot have a globally negligible KKT gap. No matching upper support bound follows from these arguments.

## References and novelty check

- Prior attempts read: [KKT continuation](2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md), [arcsine support proof](2026-12-02-codex-arcsine-support.md), [Poisson endpoint limit](2026-12-02-codex-open-codes.md), [interval support bounds](2026-12-02-codex-scheduled.md), and [exact Jeffreys-output approximation](2026-12-03-codex-wave-bernoulli.md). The last supplies the Chebyshev spectral method. Here the harmonic reference replaces the Jeffreys divergence baseline in the interior, and the count split gives a local conditional inference at a finer scale.
- I checked [Zieder et al.](https://arxiv.org/abs/2401.12818), [Favano et al., v2](https://arxiv.org/html/2607.02683v2), [Baniasadi et al., v3](https://arxiv.org/html/2605.12472v3), [Abbott–Machta](https://arxiv.org/abs/1710.09351), and the December 1 [Firdaus–Barletta–Dytso preprint](https://arxiv.org/html/2612.01667) on the Gaussian analogue, especially Sections II–V. The Gaussian preprint proves its lower exponent using interior flatness and does not assert the binomial counterpart. Favano et al. use the Jeffreys beta-binomial output and prove closeness in divergence. I found no positive binomial mixture with the exact harmonic residual above in those works.
- Searches included “binomial channel harmonic numbers capacity entropy dual output distribution” and “harmonic number exponential moment Lévy digamma channel.” The harmonic factor \(d_s\) is the digamma weight introduced for the Poisson and deletion-channel capacity bounds in [Cheraghchi](https://arxiv.org/abs/1711.01630) and [Cheraghchi–Ribeiro](https://arxiv.org/abs/1801.02745). The claim here is the two-ended convolution reference, its positive prior representation, and the consequent local binomial inversion, rather than the use of the digamma coefficient itself.
