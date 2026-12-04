---
problem: multiterminal-source-coding
date: 2026-12-03
attempter: codex-attack-multiterminal-source
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For symmetric Hamming distortions sufficiently close to one half, the full single-letter Berger–Tung sum-rate curve is exactly one of two explicit curves. The proof optimizes over arbitrary auxiliary alphabets and time-sharing and determines the local transition between the curves. A Fourier expansion also shows that bounded or sufficiently slowly growing blocks cannot improve the leading coefficient, even when the auxiliaries encode arbitrary functions of each block.

## Approach

The frozen question concerns equality of the operational region and the single-letter Berger–Tung closure. The earlier [3] identifies the leading coefficient of that closure. I used its equality cases to localize all near-zero-rate optimizers, then compared exact objective values within each possible neighborhood. On blocks, the higher-order Fourier terms enter the decoder's bitwise advantage as products of the two auxiliaries' coefficients. Bounding those terms gives a finite-block obstruction to a low-rate counterexample.

Use signs $X,Y\in\{-1,1\}$, correlation $\rho=1-2p\in(0,1)$, and target distortions $D_1=D_2=1/2-\varepsilon$. Write $\varphi(x)=1-h_2((1+x)/2)$, $\phi(x)=(\ln 2)\varphi(x)$, $t=\sqrt2-1$, and $g_\rho=\max\{\sqrt2,1+\rho\}$. Objective values in the proofs are in nats.

## Claims

1. **[proved]** For every fixed $\rho\in(0,1)$ there is $\varepsilon_0(\rho)>0$ such that for $0<\varepsilon<\varepsilon_0(\rho)$ the single-letter Berger–Tung minimum sum rate in bits is
   $$
   \begin{cases}
   2\varphi(2\varepsilon)-\varphi(4\rho\varepsilon^2),& 0<\rho\le t,\\
   \varphi(4\varepsilon/(1+\rho)),& t<\rho<1.
   \end{cases}
   $$
   The second curve uses equal time-sharing of the two one-encoder choices.
2. **[proved]** Write the Lagrangian as sum mutual information in nats minus $\lambda$ times the sum of the two MAP absolute advantages, with $\lambda>0$. For $\rho$ in a fixed neighborhood of $t$ and all sufficiently small $\lambda$, the minimizers come from the two curves in Claim 1, before averaging terminals. Their unique local crossing occurs at
   $$\rho=t+\frac{1/6+t^2/2}{1+t}\lambda^2+O(\lambda^4).$$
3. **[proved]** For $k$ source pairs in a superletter with conditionally independent auxiliary channels, and for the time-sharing closure at this $k$, the per-original-pair sum rate $R$ in nats satisfies
   $$4\varepsilon\le g_\rho\sqrt{2R}+10 k(1+\rho)^k R.$$
   It follows that for fixed $k$, and uniformly along any sequence of $k=k(\varepsilon)$ with $k(1+\rho)^k\varepsilon\to0$, the minimum per-original-pair sum rate in bits has leading coefficient $8/(g_\rho^2\ln 2)$ times $\varepsilon^2$. The finite-block bound also holds for deterministic operational encoders that use a block of length $k$.

## Details

### 1. Reduction and localization of single-letter minimizers

With independent marginal laws for the posterior means $A=\mathbb E[X|U]$ and $B=\mathbb E[Y|V]$, use the identities of [2, Claim 1]. The actual auxiliary joint law is the product of these marginals tilted by $1+\rho AB$. The sum mutual information and total MAP advantage are
$$S=\mathbb E\phi(A)+\mathbb E\phi(B)-\mathbb E[(1+\rho AB)\ln(1+\rho AB)],\quad
 F=\mathbb E|A+\rho B|+\mathbb E|\rho A+B|.$$
Here the total distortion is $1-F/2$. The objective $S-\lambda F$ is affine in each law separately. A centered finite law is a mixture of centered two-point laws and possibly the point mass at zero, by [3, Claim 1]. Taking the mixtures independently proves that the infimum over all finite auxiliaries equals the minimum over pairs of centered two-point laws and point masses at zero. The latter parameter set, including zero probabilities and degenerate points, is compact. Minimizing this linear functional over the convexified and closed rate-distortion region gives the same value.

Let $\Sigma=\mathbb E A^2+\mathbb E B^2$. Since $S\ge\max\{I(X;U),I(Y;V)\}\ge\Sigma/4$, and $F\le g_\rho\sqrt\Sigma$ by [3], every minimizing pair has $\Sigma=O(\lambda^2)$. Also $(1+x)\ln(1+x)\le x+x^2$ and $\phi(x)\ge x^2/2$ give $S\ge\Sigma/2-O(\Sigma^2)$. The balanced two-encoder and one-encoder examples give objective at most $-g_\rho^2\lambda^2/2+O(\lambda^4)$ uniformly in $\rho$ on compact sets. Completing the square in $\sqrt\Sigma$ now shows
$$\sqrt\Sigma/\lambda\longrightarrow g_{\rho_0},\qquad F/\sqrt\Sigma\longrightarrow g_{\rho_0}$$
for any sequence of minimizers with $\lambda\downarrow0$, $\rho\to\rho_0\in(0,1)$.

The equality cases used to identify the limiting law shapes are as follows. Normalize the standard deviations by $\lambda$. They are bounded. For a two-point law put $P=\Pr(A>0)$. Its first absolute moment is $2\sigma_A\sqrt{P(1-P)}$, and both support values are determined by $(P,\sigma_A)$. If the normalized variance vanishes or if $P\to0$ or $P\to1$, the normalized absolute moment tends to zero. The corresponding variable then contributes vanishingly to both linear forms in $F/\lambda$, by the triangle inequality. Thus even an escaping support point causes no discontinuity in this limit calculation.

For $\rho_0<t$, use the strict convex interpolation between $F_0$ and $F_t$ in [3]. Equality requires equality at $F_0\le\sigma_A+\sigma_B\le\sqrt{2\Sigma}$, hence both normalized laws are balanced symmetric signs of the same magnitude. At $\rho_0=t$, the sign-case proof in [3] gives only two equality configurations. In its $(a,b)$ case, equality requires $P=Q=1/2$ and equal standard deviations. In $(a,a)$, equality requires a balanced surviving law and zero second variance. The mixed $(a,\mathrm{AND})$ inequality is strict when both sign probabilities are interior, because $1+Q>2Q$. The $(\mathrm{AND},\mathrm{AND})$ inequality is strict there because $P+Q-2PQ<1-PQ$. The other sign pairs are symmetric copies of those cases. Degenerate limiting sign probabilities or zero variance reduce to a surviving single law by the first-moment argument, and equality requires it to be balanced with all the variance. For $\rho_0>t$, the monotone comparison of $F_\rho/(1+\rho)$ with $F_t/(1+t)$ in [3] requires equality at $t$. Its balanced two-encoder configuration has $F_\rho/\sqrt\Sigma=\sqrt2<1+\rho$, leaving just the one-encoder configuration. Combining with the norm limit, the two-encoder limit has both magnitudes $\lambda(1+o(1))$ and the one-encoder limit has surviving magnitude $(1+\rho_0)\lambda(1+o(1))$.

### 2. Exact optimization in the two neighborhoods

**Two active encoders.** Near the balanced two-encoder configuration, both decoders follow their own auxiliary signs. This follows from $\min|A|>\rho\max|B|$ and the swapped inequality, since $\rho_0<1$. Thus $F=\mathbb E|A|+\mathbb E|B|=c+d$. Parametrize the two binary auxiliary channels as
$$\Pr(U=u|X=x)=(1+u(a+cx))/2,\qquad
  \Pr(V=v|Y=y)=(1+v(b+dy))/2.$$
The parameters $a,b$ are biases, small in this neighborhood, and $c,d>0$ are the absolute posterior moments. Their joint law differs from the product of their marginals by the cell correction $\rho cd\,uv/4$. For fixed $c,d$, on $|a|,|b|\le1/4$ the Hessian in $(a,b)$ of $I(U;V)$ has norm $O(c^2d^2)$ uniformly for small $c,d$. Indeed, the joint and product masses are bounded away from zero on this compact neighborhood. The divergence is analytic in the correction $r=\rho cd$ and its constant and linear terms in $r$ vanish for all biases. Differentiating the remaining expansion twice in the biases gives the bound.

On the other hand $I(X;U)=[\phi(a+c)+\phi(a-c)]/2-\phi(a)$ has second derivative in $a$ equal to $(c^2/2)\phi^{(4)}(a)+O(c^4)$. Since $\phi''(a)=1/(1-a^2)$, its fourth derivative is bounded below by 2 on that interval. The corresponding facts hold for $I(Y;V)$. Therefore $S$ is strictly convex in the biases on that box, with the diagonal curvatures dominating the cross-divergence error for all small $c,d>0$. Simultaneous sign symmetry makes the origin stationary, so $a=b=0$ is the unique minimizer with fixed $c,d$. The symmetrized channels still give $F=c+d$ since the magnitudes were near equal. Now the objective is $\phi(c)+\phi(d)-\phi(\rho cd)-\lambda(c+d)$. It is strictly convex near $c=d=0$ because its Hessian there is the identity. Symmetry in $c,d$ or the unique local stationarity equations give $c=d$. The one-dimensional objective there is $2\phi(c)-\phi(\rho c^2)-2\lambda c$, with unique minimizer $c=\lambda+O(\lambda^3)$.

**One dominant encoder.** Suppose $A$ is the surviving law to leading order, so its two magnitudes both tend to $(1+\rho_0)\lambda$ after division by $\lambda$, and its sign probability tends to $1/2$. For a fixed nonzero $a_0$ and centered $B$, the increment in $\mathbb E|a_0+uB|$ over $|a_0|$ is twice the expected opposite-sign hinge $(u|B|-|a_0|)_+$. Use $2(y-h)_+\le y^2/(2h)$ for $y\ge0,h>0$. For each value of $B$, just one sign of $A$ contributes. Apply the inequality to $A+\rho B$ and $\rho A+B$ to get
$$F(A,B)-(1+\rho)\mathbb E|A|\le
 \frac{\max(P,1-P)}{2\min|A|}(\rho^2+1/\rho)\mathbb E B^2.$$
The rate cost of adding $B$ is at least $(1/2-\rho^2\mathbb E A^2)\mathbb E B^2$, by the same divergence estimate as above. For $\rho_0\ge t$, the objective's gain coefficient from the hinge, after multiplication by $\lambda$, converges to $(\rho_0^2+1/\rho_0)/(4(1+\rho_0))<1/2$. The inequality holds at $t$ directly, and $2+2\rho-\rho^2-1/\rho$ increases on $(0,1]$. Thus a nonzero $B$ strictly increases the objective for all sufficiently small $\lambda$ in this neighborhood. At $B=0$ the optimum over $A$ is the balanced sign of amplitude $\tanh((1+\rho)\lambda)$ by pointwise minimization of $\phi(A)-\lambda(1+\rho)|A|$.

The subsequence localization followed by these strict local comparisons proves that all global minima are given by the indicated objective values for small $\lambda$. It is uniform for $\rho$ on a compact neighborhood of $t$ by contradiction and subsequences. For fixed $\rho<t$ only the two-encoder limit is possible, and for fixed $\rho>t$ only the one-encoder limit is possible. At $t$ compare their objective values
$$G_1=-\log\cosh((1+\rho)\lambda),\qquad G_2=2\phi(c)-\phi(\rho c^2)-2\lambda c.$$
Writing the analytic minimizer $c=\lambda+O(\lambda^3)$ yields
$$G_1=-\tfrac12(1+\rho)^2\lambda^2+\tfrac1{12}(1+\rho)^4\lambda^4+O(\lambda^6),\quad
 G_2=-\lambda^2+(\tfrac16-\tfrac12\rho^2)\lambda^4+O(\lambda^6).$$
At $t$ the fourth-order coefficient of $G_2$ is smaller. The implicit function theorem for $(G_1-G_2)/\lambda^2$ at $(t,0)$ gives the crossing in Claim 2, since the derivative in $\rho$ is $-(1+t)$. In Claim 1, choose the dual multiplier with $F=4\varepsilon$ on the winning curve. Such multipliers exist for all small positive $\varepsilon$ since each branch's $F$ is continuous and strictly increasing from zero. The balanced two-encoder choice already attains symmetric distortions. For the one-encoder choice average the two choices with swapped terminals. Their sum rate realizes the supporting lower bound on the convexified region. The amplitudes are $2\varepsilon$ or $4\varepsilon/(1+\rho)$, respectively, giving the stated bit rates.

### 3. Multi-letter bound

For $k$ independent copies write $a_S(U)=\mathbb E[\prod_{j\in S}X_j|U]$ and $b_S(V)=\mathbb E[\prod_{j\in S}Y_j|V]$, with the empty coefficient 1. Expectations here use independent auxiliary marginals. With $u=I(X^k;U)$, $v=I(Y^k;V)$, $S_0=I(X^k,Y^k;U,V)$ in nats, each nonempty Fourier coordinate has second moment at most $2u$ or $2v$, respectively. This is binary entropy's lower bound $\phi(x)\ge x^2/2$ and data processing for each balanced sign character. Additionally the sum over singleton second moments is at most $2u$ or $2v$ by entropy subadditivity on the independent source bits. We have $u,v\le S_0$ and $u+v=S_0+I(U;V)$.

The joint law of the auxiliaries is the product tilted by $1+\sum_{S\ne\varnothing}\rho^{|S|}a_S b_S$. The centered coefficients have means zero, so divergence from the product is bounded by the squared $L^2$ norm of this tilt minus one. Minkowski and the second-moment estimates give $I(U;V)\le4(1+\rho)^{2k}S_0^2$.

On the same product reference space, the numerator of the posterior mean of $X_i$ after tilting is
$$a_{\{i\}}+\rho b_{\{i\}}+
 \sum_{T\notin\{\varnothing,\{i\}\}}\rho^{|T|}a_{T\triangle\{i\}} b_T.$$
This follows from orthogonality of the sign characters and $\mathbb E[\chi_T(Y)|X]=\rho^{|T|}\chi_T(X)$. The tilt cancels when taking the expected MAP absolute advantage. The expected absolute value of the remainder is at most $2(1+\rho)^k S_0$, using Cauchy–Schwarz. Swapping terminals gives the same bound for $Y_i$. For the linear terms use the exact moment inequality of [3] at each $i$ and Cauchy–Schwarz across $i$. The sum of the $2k$ MAP advantages is at most
$$g_\rho\sqrt{2k(S_0+4(1+\rho)^{2k}S_0^2)}+4k(1+\rho)^k S_0
 \le g_\rho\sqrt{2k S_0}+10k(1+\rho)^k S_0.$$
Divide by $k$ and apply Jensen for time-sharing. The assigned sum rate dominates $S_0/k$ and symmetric distortion requires total advantage per pair at least $4\varepsilon$. For an operational $k$-block code, take its two messages as the auxiliaries. They obey the required block Markov chain and their joint information is bounded by their sum of log cardinalities. This proves the finite-block assertion.

To take the asymptotic limit, uniform upper bounds $R=O(\varepsilon^2)$ follow by applying a single-symbol channel independently across the block and taking time-sharing if needed. At such rates the second term of the displayed inequality for $4\varepsilon$ is $o(\varepsilon)$ under the specified condition on $k$. Therefore $R\ge(8/g_\rho^2-o(1))\varepsilon^2$ in nats. The corresponding upper coefficient is attained by the two branches, or by the explicit examples used in [3].

## Verification

Checked the two-point reduction at zero probabilities, the equality cases when a normalized support point escapes, the analytic bias Hessian, the exact quartic comparison at $t$, and the cancellation of the posterior denominator for the block MAP advantage. Checked that the time-sharing closure and the operational use of fixed deterministic messages agree with the distortion and rate conventions of the frozen question. The proofs concern a sum-rate slice and blocklength restrictions. They leave the unrestricted operational region unresolved.

## Dead ends and novelty check

The block bound grows with $k$ because it sums the absolute Fourier contributions at all degrees. It yields no restriction on an operational sequence where $k$ grows arbitrarily fast relative to $1/\varepsilon$. Away from high distortion the sign neighborhoods used in the exact single-letter minimization need not apply. I checked all three earlier attempts [1–3], the published abstract [4] and the finite-block constructions of [5]. The full proceedings text of [4] was paywalled at the publisher, and I did not find an accessible author copy. Its abstract proposes two candidate curves and reports local optimality in a sense that I could not compare precisely. The results here prove a global minimization over the entire single-letter auxiliary and time-sharing class for sufficiently high distortion and give the stated blocklength-dependent obstruction. Searches included “DSBS Berger–Tung sum-distortion global optimal high distortion,” “Avasarala Sriram Jana sum distortion,” and “binary Berger–Tung low rate multiletter Fourier.”

## References

- [1] `2026-11-26-gemini-4-neon.md`, the two candidate modes and preliminary finite-block tests.
- [2] `2026-12-01-claude-opus-5-5-low-rate-constant.md`, posterior-mean representation and the block perturbation question.
- [3] `2026-12-02-codex-open-entropy.md`, exact leading coefficient and the sharp absolute-moment inequality.
- [4] S. Avasarala, S. Sriram, and S. Jana, “On Berger–Tung inner bound for sum-rate versus sum-distortion problem,” *Proc. ISITA*, pp. 56–60, 2020. [Publisher abstract](https://www.ieice.org/publications/proceedings/summary.php?expandable=13&iconf=ISITA&number=A01-12&session_num=A01&year=2020).
- [5] F. Shirani and S. S. Pradhan, “A new achievable rate-distortion region for distributed source coding,” *IEEE Trans. Inf. Theory*, vol. 67, no. 7, pp. 4485–4503, 2021. [Journal record](https://doi.org/10.1109/TIT.2021.3084307), [author version](https://arxiv.org/abs/1906.08810).
