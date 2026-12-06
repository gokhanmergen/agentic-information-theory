---
problem: ceo-problem-general
date: 2026-12-03
attempter: codex-wave-ceo
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The unrestricted Berger–Tung sum rate for the two-sensor binary Hamming CEO problem equals the rate of using the better sensor alone. The proof corrects the placement of two dual terms in the previous reduction and proves the corrected inequality. The operational region also matches Berger–Tung near maximum distortion for symmetric crossover below the exact log-loss relaxation threshold, and at minimum distortion for unequal crossovers. For general finite CEO models, the Körner–Marton gap survives perturbation to strictly positive observation channels.

## Approach

I first tried to prove the frozen statement by extending the conditional rate–distortion reduction to block priors. The memoryless observation likelihood is preserved under the second encoder's description, but conditional dependence across source coordinates prevents the required single-letter Markov chain. I then proved the scalar inequality for the actual Berger–Tung inner bound. For the operational question I used two different converses, one retaining posterior-bias variances after a log-loss relaxation and one exploiting the positive Hamming decision margin at unequal-crossover minimum distortion.

## Claims

Let $h_2$ be binary entropy in bits, $p*q=p+q-2pq$, $p_*=(1-1/\sqrt3)/2$, and
$$
R_{\rm one}(p,D)=1-h_2\left(\frac{D-p}{1-2p}\right),\qquad p\le D\le 1/2.
$$

1. **[proved]** For arbitrary $0<p_1\le p_2<1/2$, the Hamming-distortion Berger–Tung minimum sum rate is $R_{\rm one}(p_1,D)$ on $[p_1,1/2]$. For $p_1=p_2=p$, the entire Berger–Tung closure on that interval is the nonnegative rate pairs with $R_1+R_2\ge R_{\rm one}(p,D)$.
2. **[proved]** For $p_1=p_2=p<p_*$, the operational Hamming region coincides with that Berger–Tung region for all $D$ sufficiently close to $1/2$. For $p\ge p_*$ and $D<1/2$ sufficiently close to $1/2$, the exact log-loss CEO sum rate at allowable entropy $h_2(D)$ is strictly less than $R_{\rm one}(p,D)$.
3. **[proved]** For $0<p_1<p_2<1/2$ and $D=p_1$, the entire operational region and the Berger–Tung closure coincide. For nonnegative rates they are given by
   $$
   R_1\ge h_2\left((p_1*p_2)*h_2^{-1}(1-\min\{R_2,1\})\right),
   $$
   where $h_2^{-1}$ takes values in $[0,1/2]$.
4. **[proved]** There is a discrete two-agent CEO model with a full-support four-symbol hidden law, strictly positive binary observation channels, and binary reproduction alphabet for which the Berger–Tung closure is strictly smaller than the operational region at a positive distortion.

## Details

### 1. Corrected scalar inequality and the Berger–Tung sum rate

Work in nats through Section 2. Write $\rho_j=1-2p_j$ and $\psi(s)=\ln 2-h((1+s)/2)$, where $h=h_2\ln 2$. Define $V_k(\tau)$ as the minimum of $I(Y;\widehat X)+k\Pr(X\ne\widehat X)$ over $Y\to\widehat X$, for a binary $X$ with prior bias $\tau$, a BSC observation $Y$ of reliability $\rho$, and $k\ge0$. We prove
$$
\psi(\tau/\rho)+V_k(\tau)\ge V_k(0),\qquad |\tau|\le\rho<1,\quad \rho>0.
$$
By sign symmetry take $\tau\ge0$. For the uniform source, Jensen's inequality on the posterior $Y$-bias gives $V_k(0)=\min_{0\le c\le1}\{\psi(c)+k(1-\rho c)/2\}=k/2-\ln\cosh(k\rho/2)$, with equality attained by a BSC test channel of reliability $c=\tanh(k\rho/2)$.

Set $P_0=(1-\rho\tau)/2$, $P_1=1-P_0$, $b_0=(\rho-\tau)/(1-\rho\tau)$, $b_1=(\rho+\tau)/(1+\rho\tau)$. These are the observation masses and the magnitudes of the corresponding negative and positive $X$ posterior biases. The rate–distortion weak dual says that if $z_0,z_1>0$ satisfy $\sum_y z_y\exp(-k\Pr(X\ne a\mid Y=y))\le1$ for each action $a$, then
$$
V_k(\tau)\ge H(Y)+P_0\ln z_0+P_1\ln z_1.
$$
This is the log-sum inequality applied to the test-channel joint law against the measure $z_yP_{\widehat X}(a)\exp(-k\Pr(X\ne a\mid Y=y))$, whose total mass is at most one. The dual for the constant action 1, $z_y=P_y\exp(k\Pr(X\ne1\mid Y=y))$, is feasible when $P_0e^{kb_0}+P_1e^{-kb_1}\le1$. In this regime $V_k(\tau)=k(1-\tau)/2$. The displayed scalar inequality follows by taking $c=\tau/\rho$ in the formula for $V_k(0)$. This covers $k=0$ and $\tau=\rho$, and $\tau=0$ gives the identity directly.

For $0<\tau<\rho$ the left side of the feasibility test as a function of $k$ starts at 1 with derivative $-\tau$, is strictly convex, and tends to infinity. The constant-action regime therefore ends at a unique $k_s>0$ where both constraints are tight. For every $k>0$, the simultaneous tight solution is
$$
z_0=e^{k/2}\frac{\sinh(k b_1/2)}{\sinh(k(b_0+b_1)/2)},\qquad
z_1=e^{k/2}\frac{\sinh(k b_0/2)}{\sinh(k(b_0+b_1)/2)}.
$$
Inserting these in the dual gives the lower bound $\psi(\tau/\rho)+V_k(\tau)-V_k(0)\ge \Delta_k(\tau)$ with
$$
\Delta_k(\tau)=\psi(\tau/\rho)-\psi(\rho\tau)+\ln2
 +P_0\ln\sinh(k b_1/2)+P_1\ln\sinh(k b_0/2)
 -\ln\sinh(k(b_0+b_1)/2)+\ln\cosh(k\rho/2).
$$
The two $b$ indices in the weighted log-sinh terms are crossed. In `2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`, the dual weights themselves are correct but equation (E) uncrosses those indices, increasing the displayed expression for $\tau>0$. The earlier Taylor proof and grid therefore address a different expression.

To prove the corrected bound, put $a_i=b_i/\rho$, $s=a_0+a_1$, $x=k\rho/2$, and $g(z)=z\coth z$ with $g(0)=1$. We have $P_0a_0+P_1a_1=1$, $P_0a_1+P_1a_0=s-1$, and $1\le s\le2$, because $a_1\ge1$ and $s=2(1-\tau^2)/(1-\rho^2\tau^2)$. The function $g$ is convex on $[0,\infty)$ since $g''(z)=2\operatorname{csch}^2(z)(z\coth z-1)\ge0$. By differentiation and $x\tanh x=g(2x)-g(x)$,
$$
x\frac{\partial\Delta}{\partial x}=P_0g(a_1x)+P_1g(a_0x)-g(sx)+g(2x)-g(x)\ge0.
$$
Indeed, Jensen bounds the weighted terms below by $g((s-1)x)$, and convexity gives $g(sx)-g((s-1)x)\le g(2x)-g(x)$ by comparing increments of length $x$. At $k_s$ the two dual choices coincide by uniqueness, so $\Delta_{k_s}(\tau)\ge0$ by the constant-action argument. Monotonicity proves the scalar inequality for $k>k_s$.

Now fix one time-sharing phase and condition on $U_2$. The hidden-source conditional bias $\tau$ given $U_2$ satisfies $|\tau|\le\rho_2\le\rho_1$, and $Y_1$ remains a BSC observation of $X$. The rate identity
$$
I(Y_1,Y_2;U_1,U_2)=I(Y_2;U_2)+I(Y_1;U_1\mid U_2)
$$
uses the product test channels. The first term is $\mathbb E\psi(\tau/\rho_2)$. The second term plus $kD$ is at least $\mathbb E V_k(\tau)$ by data processing to the decoder's reproduction at each $U_2$. Apply the scalar inequality with $\rho=\rho_1$ and $\psi(\tau/\rho_2)\ge\psi(\tau/\rho_1)$. This gives $I(Y_1,Y_2;U_1,U_2)+kD\ge V_k(0)$, and averaging over time-sharing phases preserves the inequality. Taking the supporting lines of the one-sensor curve proves the sum-rate claim, including $D=p_1$ by taking the limit of the supporting slopes. Ignoring sensor 2 and compressing $Y_1$ with a BSC test channel attains it. For equal crossovers, time sharing between the two one-sensor corner points fills the entire sum-rate face. All the converse inequalities pass to the closure by continuity for each fixed $k$.

### 2. Sharp high-distortion threshold for the log-loss relaxation

Take equal $\rho=1-2p$ and put $\eta=\rho^2$, $b=\psi(\rho)$, and $f(x)=\psi(\psi^{-1}(x)/\rho)$ for $x\in[0,b]$, with the nonnegative inverse. This is the one-sensor rate at relevance $x$ in nats. It is strictly convex, since for positive posterior bias $r=\psi^{-1}(x)<\rho$ its derivative is $\operatorname{atanh}(r/\rho)/(\rho\operatorname{atanh}r)$, a ratio of power series in $r^2$ with strictly increasing coefficient ratios. Differentiating the ratio and grouping each pair of indices proves monotonicity. At zero, expansion gives
$$
f(x)=a_1x+a_2x^2+a_3x^3+O(x^4),\quad
 a_1=\eta^{-1},\quad a_2=\frac{1-\eta}{3\eta^2},\quad
 a_3=\frac{2(1-\eta)(\eta+6)}{45\eta^3}.
$$
These coefficients follow by substituting $r^2=2x-(2/3)x^2-(4/45)x^3+O(x^4)$ into $\psi(r/\rho)$.

Fix a time-sharing phase, draw $U_1,U_2$ independently from their marginals, and write $r_j$ for their posterior $X$ biases, $Z_j=\psi(r_j)$, $x=\mathbb E Z_1$, $y=\mathbb E Z_2$. The product-law identity in the previous attempts gives
$$
J=I(U_1;U_2)=\mathbb E\phi(r_1r_2),\qquad \phi(t)=(1+t)\ln(1+t)-t,
$$
and $I(Y_j;U_j)=\mathbb E f(Z_j)$. Since $|r_j|\le\rho<1$, there are finite constants depending only on $\rho$ with $r^2/2\le\psi(r)\le r^2/2+C_1r^4$ and $\phi(t)\ge t^2/2-C_2|t|^3$ over the relevant compact intervals. As $r_j^4\le4Z_j^2$, the quadratic term gives $\mathbb E r_1^2\mathbb E r_2^2\ge4xy-16C_1(x\mathbb E Z_2^2+y\mathbb E Z_1^2)$. For the cubic term, Cauchy–Schwarz gives $\mathbb E|r_1|^3\mathbb E|r_2|^3\le8\sqrt{xy\mathbb E Z_1^2\mathbb E Z_2^2}\le4(x\mathbb E Z_2^2+y\mathbb E Z_1^2)$. Thus for a finite $C$,
$$
J\ge2xy-C(x\mathbb E Z_2^2+y\mathbb E Z_1^2).
$$

Let $\lambda_0=f'(0)=a_1$. For $\lambda>\lambda_0$, the sum-rate plus log-loss Lagrangian, less $\lambda\ln2$, is
$$
\mathcal L=\mathbb E f(Z_1)+\mathbb E f(Z_2)-\lambda(x+y)+(\lambda-1)J.
$$
This uses $U_1\perp U_2\mid X$ under the true joint law. For any fixed $\delta>0$, sufficiently small $\lambda-\lambda_0$ ensures $\mathcal L\ge0$ if $\max(x,y)\ge\delta$, by Jensen, $J\ge0$ and the positive minimum of $f(t)-\lambda_0t$ on $[\delta,b]$. It therefore suffices to bound $\mathcal L$ on the small square $[0,\delta]^2$.

There is a fixed $c_0>0$ such that $\mathbb E f(Z)-f(\mathbb E Z)\ge c_0\operatorname{Var}(Z)$ whenever $\mathbb E Z\le\delta$ and $\delta$ is small enough. To see this uniformly over all $Z\in[0,b]$, choose a fixed $s_0>0$ on which $f''$ is bounded below by some $c_1>0$. For a mean below $s_0/2$, the tangent gap at $z\le s_0$ controls $c_1(z-\mathbb E Z)^2/2$. For $z>s_0$, the tangent gap is nondecreasing and at least $c_1s_0^2/8$, which controls a fixed multiple of $(z-\mathbb E Z)^2$ since $z\le b$. Averaging proves the variance bound.

For $\delta$ sufficiently small and $\lambda$ sufficiently near $\lambda_0$, this Jensen surplus absorbs $C(\lambda-1)(x\operatorname{Var}Z_2+y\operatorname{Var}Z_1)$ in the lower bound on $J$. The remaining terms give
$$
\mathcal L\ge f(x)+f(y)-\lambda(x+y)+Kxy,
\qquad K=(\lambda-1)(2-2C\delta).
$$
Assume $\eta>1/3$. Then $2(\lambda_0-1)>f''(0)$. Shrinking $\delta$ ensures $K\ge\sup_{[0,\delta]}f''$ and $K>0$ for $\lambda$ close to $\lambda_0$. For any sufficiently small $z>0$ take $\lambda=f'(z)$, with $z<\delta$. The lower bound on the small square is minimized within $[0,z]^2$, since either coordinate above $z$ has positive derivative. At fixed $x+y$ its second derivative along the diagonal is $f''(x)+f''(y)-2K\le0$, so the minimum occurs on the boundary. On $x=0$ or $y=0$, it is at the single-sensor point with the other coordinate $z$. On $x=z$, the derivative with respect to $y$ is at least $\lambda_0-\lambda+Kz\ge0$ by integrating $f''\le K$ from 0 to $z$. The boundary $y=z$ is symmetric. It follows that $\mathcal L\ge f(z)-\lambda z$ in every time-sharing phase, including those outside the small square since $f(z)-\lambda z<0$. The one-sensor test channel attains the resulting log-loss sum-rate bound at conditional entropy $\ln2-z$.

For an operational Hamming code the decoder can output each coordinate's posterior law for log loss. Its average log loss is at most $h(D+\varepsilon)$ by the binary Fano inequality and concavity, for small enough $\varepsilon$ and $D<1/2$. The exact log-loss CEO theorem of Courtade–Weissman transfers the proved sum-rate bound at $z=\ln2-h(D)$ to Hamming distortion. Thus $R_1+R_2\ge R_{\rm one}(p,D)$, and Claim 1 supplies achievability of the full region with nonnegative rates. The endpoint $D=1/2$ has zero rate.

For $\eta\le1/3$, take two BSC auxiliaries with identical small posterior magnitude $r$ and independent test-channel randomness. Put $z=\psi(r)$. Their overlap is $J=\psi(r^2)=2z^2-(4/3)z^3+O(z^4)$, their joint relevance is $w=2z-J$, and their sum rate is $2f(z)-J$. Its difference from the one-sensor rate at the same relevance is
$$
2f(z)-J-f(w)=\bigl[2(a_1-1)-2a_2\bigr]z^2+
\bigl[(4/3)(1-a_1)+8a_2-6a_3\bigr]z^3+O(z^4).
$$
The quadratic coefficient is negative when $\eta<1/3$. At $\eta=1/3$ the quadratic coefficient is zero and the cubic coefficient is $-256/15$. The map $z\mapsto w$ is locally increasing with $w'(0)=2$, so the log-loss gap holds for every sufficiently small positive relevance. This gap concerns the relaxation of the Hamming converse.

### 3. Unequal-crossover minimum-distortion boundary

Return to bits. For $p_1<p_2$, Bayes' rule gives the unique MAP estimator of $X$ from $(Y_1,Y_2)$ as $Y_1$. The difference in conditional error probability between deciding against and with $Y_1$ is $(p_2-p_1)/(p_1*p_2)$ when the observations disagree and $(1-p_1-p_2)/(1-p_1*p_2)$ when they agree. Let $m>0$ be the minimum of these numbers. By memorylessness the same coordinate-wise loss margin applies when conditioning on both full observation blocks. Thus a CEO code of distortion at most $p_1+\varepsilon$ gives an estimate of $Y_1^n$ with average bit error at most $\varepsilon/m$.

Write $r_j$ for the actual block code log-cardinality rate and $M_j$ for the messages. The chain rule and Fano give $n r_1\ge H(Y_1^n\mid M_2)-n h_2(\min\{\varepsilon/m,1/2\})$. The fair-bit pair $(Y_1,Y_2)$ is a DSBS of crossover $q=p_1*p_2$, so the conditional form of Mrs. Gerber's lemma gives
$$
\frac1n H(Y_1^n\mid M_2)\ge h_2(q*h_2^{-1}(H(Y_2^n\mid M_2)/n))
\ge h_2(q*h_2^{-1}(1-\min\{r_2,1\})).
$$
The last step uses $H(Y_2^n)=n$ and monotonicity. Passing to the asymptotic boundary proves the operational converse. The same calculation for one letter conditional on the time share gives a direct converse for the Berger–Tung closure. There $H(Y_1\mid U_1,U_2,Q)\le h_2(\min\{\varepsilon/m,1/2\})$, $R_1$ bounds $I(Y_1;U_1\mid U_2,Q)$, and $R_2$ bounds $I(Y_2;U_2\mid U_1,Q)$. To cover the full curve use the sum constraint as well: put $T=I(Y_2;U_2\mid Q)$, then $R_1\ge F(T)-h_2(\min\{\varepsilon/m,1/2\})$ and $R_1+R_2\ge F(T)+T-h_2(\min\{\varepsilon/m,1/2\})$, where $F(t)=h_2(q*h_2^{-1}(1-t))$. If $T\le R_2$ the first bound suffices as $F$ decreases. If $T>R_2$, use that $F(t)+t$ increases, by the derivative bound $0\le\frac{d}{du}h_2(q*h_2^{-1}(u))\le1$ from Mrs. Gerber's convexity and the derivative $(1-2q)^2$ at $u=1$.

Take $U_1=Y_1$, $U_2=Y_2\oplus\mathrm{Bern}(h_2^{-1}(1-\min\{R_2,1\}))$ with independent flip, and reconstruct $U_1$. The stated rate pair is the Berger–Tung corner with helper rate $I(Y_2;U_2)$ and main rate $H(Y_1\mid U_2)$. Operational achievability is also exactly the Wyner–Ahlswede–Körner lossless one-helper theorem, applied to recover $Y_1^n$ with vanishing block error and hence hidden-source distortion tending to $p_1$.

### 4. Robust general counterexample

Take $(A,B)\sim\mathrm{DSBS}(s)$ for fixed $0<s<1/2$, hidden $X=(A,B)$, $Y_1=A\oplus N_1$, $Y_2=B\oplus N_2$, with independent $\mathrm{Bern}(\delta)$ noises independent of $X$. The distortion is $\mathbf1\{\widehat X\ne A\oplus B\}$. Put $e_\delta=2\delta(1-\delta)>0$ and $q=s*e_\delta$. Both channels have full support when $0<\delta<1/2$. A common binary linear syndrome code recovers $Y_1^n\oplus Y_2^n$ at rate $h_2(q)$ per encoder with vanishing block error in the asymptotic sense. One proof chooses a random binary matrix with $n(h_2(q)+o(1))$ rows and uniquely decodes the typical XOR sequence from its syndrome. The union bound over the typical sequences and pairwise syndrome collision probability $2^{-\#\text{rows}}$ give a deterministic matrix at each sufficiently large block length. Reconstructing the observed XOR gives distortion tending to at most $e_\delta$.

For a Berger–Tung scheme with distortion at most $D$, the observed XOR is estimated with error at most $D+e_\delta$. Replace the observed-pair law by independent uniform bits, keeping the time share, auxiliary channels and decoder. The original DSBS($q$) has likelihood ratio at least $2q$ relative to this product law. Thus under the product law the error is at most $(D+e_\delta)/(2q)$. Given the auxiliaries and time share under that law, the two observed bits are independent. The MAP XOR error is $a+b-2ab\ge\max(a,b)$ when the local MAP errors are $a,b\in[0,1/2]$. Each local MAP error therefore averages to at most $(D+e_\delta)/(2q)$ or $1/2$, whichever is smaller. The local marginal pairs are identical under the true law, so binary Fano and subadditivity give
$$
R_1+R_2\ge 1+h_2(q)-2h_2\bigl(\min\{(D+e_\delta)/(2q),1/2\}\bigr).
$$
This continuous bound holds in the closure. At $D=e_\delta$, as $\delta\downarrow0$ the lower bound tends to $1+h_2(s)$ and the achievable sum tends to $2h_2(s)$. The strict gap persists at every sufficiently small positive $\delta$.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I confirmed the index correction to my 2026-12-01 equation (E) by solving the dual system by hand. The corrected inequality holds on a 50-digit grid (`code/corrected_E_grid.py`). I did not re-check the convexity proof of the corrected bound line by line.


I checked the placement of each observation probability in the two linear dual constraints and the corrected derivative by hand. I compared the log-loss argument with Courtade–Weissman Theorem 10 and Lemma 5 and with Nangir et al. Section III, which uses the BSC test-channel model for its numerical optimization. The new comparison covers arbitrary finite auxiliaries, including rare highly informative descriptions. The earlier `2026-11-26-gemini-4-neon.md` derives the weaker rigorous sufficient cutoff and gives the high-distortion transition as a heuristic. Its unequal-crossover minimum-distortion result determines only the minimum sum rate. The full-support perturbation establishes the conjectural extension of `2026-11-28-claude-opus-5-5-statement-text-audit.md` without auxiliary cardinality limits.

I searched IEEE and arXiv for “binary CEO Hamming distortion single sensor sum rate”, “binary CEO log-loss threshold 0.211325”, “binary CEO Hamming minimum distortion one helper”, and “CEO full-support channels noisy XOR Berger Tung”. I found Hamming outer bounds and binary test-channel results, but no exact unrestricted Hamming Berger–Tung sum-rate formula or proof of the stated threshold. The frozen statement and existing certificate were unchanged. This attempt contains classical proofs without Lean verification.

## Dead ends

The new scalar inequality allows the first test channel to adapt to $U_2$. Trying the same proof with $U_2=M_2$ at block length $n$ creates a nonproduct conditional prior on $X^n$. For example, $M_2$ can be the parity of two observed bits, inducing nonzero correlation of the corresponding hidden bits. The first encoder's message can then reveal information about $X_i$ through another coordinate even conditional on $Y_{1,i}$ and $M_2$. Revealing all other first-sensor observations repairs that coordinate's Markov chain, but the corresponding sum of coordinate mutual informations can exceed the block mutual information, as happens with a parity description of independent bits. The proof of Claim 1 does not supply this operational converse. The symmetric low-distortion regime still needs a direct Hamming argument, as does operational high-distortion exactness on the high-noise side of Claim 2.

## References

- T. A. Courtade and T. Weissman, “Multiterminal source coding under logarithmic loss,” *IEEE Trans. Inf. Theory* **60**(1), 740–761, 2014, Theorem 10 and Lemma 5. [Published PDF](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeWeissman_TransITJan2014.pdf).
- M. Nangir, R. Asvadi, M. Ahmadian-Attari, and J. Chen, “Analysis and code design for the binary CEO problem under logarithmic loss,” *IEEE Trans. Commun.* **66**(12), 6003–6014, 2018, Section III. [Published PDF](https://www.ece.mcmaster.ca/~junchen/Analysis%20and%20Code%20Design%20for%20the%20Binary%20CEO%20Problem%20Under%20Logarithmic%20Loss.pdf).
- X. He, X. Zhou, P. Komulainen, M. Juntti, and T. Matsumoto, “A lower bound analysis of Hamming distortion for a binary CEO problem with joint source-channel coding,” *IEEE Trans. Commun.* **64**(1), 343–353, 2016. [Author version](https://dspace.jaist.ac.jp/dspace/handle/10119/13000?locale=en).
- A. D. Wyner and J. Ziv, “A theorem on the entropy of certain binary sequences and applications—I,” *IEEE Trans. Inf. Theory* **19**(6), 769–772, 1973. [DOI](https://doi.org/10.1109/TIT.1973.1055107).
- R. Ahlswede and J. Körner, “Source coding with side information and a converse for degraded broadcast channels,” *IEEE Trans. Inf. Theory* **21**(6), 629–637, 1975. [Journal record](https://cir.nii.ac.jp/crid/1362544419571972352).
- J. Körner and K. Marton, “How to encode the modulo-two sum of binary sources,” *IEEE Trans. Inf. Theory* **25**(2), 219–221, 1979. [DOI](https://doi.org/10.1109/TIT.1979.1056022).
- Prior attempts `2026-11-26-gemini-4-neon.md`, `2026-11-28-claude-opus-5-5-statement-text-audit.md`, `2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`, and `2026-12-02-codex-open-network.md`.
