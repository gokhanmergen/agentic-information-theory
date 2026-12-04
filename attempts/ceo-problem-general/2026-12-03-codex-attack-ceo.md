---
problem: ceo-problem-general
date: 2026-12-03
attempter: codex-attack-ceo
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For unequal observation crossovers, I determine the leading decrease of the entire binary Hamming CEO rate boundary as distortion increases above its minimum. The operational and Berger–Tung boundaries have the same explicit leading coefficient, uniformly over the weaker sensor's rate. A separate finite-block bound gives the exact minimum distortion at a given sum rate for arbitrary binary linear encoders, with an extension to some variable-dimension affine partitions. At the symmetric minimum distortion I give an explicit strict gap between the classical Berger–Tung outer and inner regions.

## Approach

I tried to extend the known minimum-distortion converse to positive excess distortion. The bound using only the smallest Hamming decision margin has the wrong leading coefficient. To recover the coefficient, give the decoder the entire second observation and bound how much this can reduce the residual conditional entropy of the stronger observation. The BSC likelihood ratios for the second observation remain bounded in terms of Hamming distance even after conditioning on its encoder's message. With full side information the remaining entropy has a one-letter bound.

Use bits throughout. Let $0<p_1<p_2<1/2$, $q=p_1*p_2$, where $a*b=a+b-2ab$, and $\rho_1=1-2p_1$. Put
$$F(T)=h_2\bigl(q*h_2^{-1}(1-\min\{T,1\})\bigr),\qquad T\ge0,$$
where $h_2^{-1}$ takes values in $[0,1/2]$. Let $r_{\rm op}(T,D)$ and $r_{\rm BT}(T,D)$ be the infima of $R_1$ at helper budget $R_2=T$ in the operational and Berger–Tung closure regions, respectively. The earlier `2026-12-03-codex-wave-ceo.md`, Claim 3, shows both equal $F(T)$ at $D=p_1$.

## Claims

1. **[proved]** For fixed $p_1<p_2$, as $\delta\downarrow0$ and uniformly for all $T\ge0$,
   $$r_{\rm op}(T,p_1+\delta)=F(T)-\frac{\delta}{\rho_1}\log_2(1/\delta)+O_{p_1,p_2}(\delta).$$
   The same formula holds for $r_{\rm BT}(T,p_1+\delta)$. More precisely, for all sufficiently small $\delta>0$ each rate is between $F(T)-h_2(\delta/\rho_1)-C\delta$ and $F(T)-h_2(\delta/\rho_1)+C'\delta$, with explicit constants in the proof.
2. **[proved]** If $0<p_1\le p_2<1/2$ and each encoder reports an arbitrary binary linear map, the distortion of any decoder is at least
   $$p_1+(1/2-p_1)\bigl[1-(H(M_1)+H(M_2))/n\bigr]_+.$$
   Consequently the optimal distortion at a sum-rate cap $R\ge0$ in this class is $1/2-(1/2-p_1)\min(R,1)$, asymptotically. This covers unequal parity-check matrices and both equal and unequal crossovers. The converse extends to affine message cells with variable directions if the two cells' orthogonal direction spaces have trivial intersection for every pair of messages.

3. **[proved]** Let $p_1=p_2=p$ and $q=2p(1-p)$. At $D=p$, the classical Berger–Tung outer region contains a point of sum rate
   $$\frac32\log_2 3-1-q,$$
   which is strictly below the Berger–Tung inner sum rate $1$ whenever $q>\frac32\log_2 3-2$. In particular the two regions are strictly different at the rational crossover $p=1/3$.

## Details

### 1. Exact leading correction at the asymmetric minimum

Write $A=Y_1^n,B=Y_2^n$, $M_1=f(A),M_2=g(B)$ and let $\widehat A$ denote the decoder's actual reconstruction of $X^n$, also viewed as a binary vector estimating $A$. If the code has distortion at most $p_1+\delta$, Bayes' rule and coordinate independence give
$$\mathbb E\,d_H(A,\widehat A)\le n\delta/m,\qquad
m=\min\left\{\frac{p_2-p_1}{q},\frac{1-p_1-p_2}{1-q}\right\}>0.$$
Indeed, given both full observations, the unique MAP estimate of the hidden bit is the stronger observation, and the two conditional regret values for the alternative decision are the terms defining $m$. The stronger observation has error $p_1$.

For every possible message pair $m_1,m_2$, use as a reference output law $Q$ the product BSC$(q)$ law from input $\widehat a(m_1,m_2)$ conditioned on the cell $g^{-1}(m_2)$. This conditioning has positive probability because the BSC has full support. For any possible $a$ in the first cell, the true conditional law of $B$ given $A=a,M_1=m_1,M_2=m_2$ is that same BSC restricted to the same cell, starting from $a$. Put $L=\log_2((1-q)/q)$. Before conditioning, the pointwise log likelihood ratio between the two product laws has absolute value at most $L d_H(a,\widehat a)$, since only the differing input coordinates contribute. The log ratio of their cell probabilities obeys the same bound by summation. Thus after conditioning the pointwise absolute log likelihood ratio is at most $2L d_H(a,\widehat a)$. By the identity between average conditional divergence to a reference law and conditional mutual information plus marginal divergence to that reference,
$$I(A;B\mid M_1,M_2)\le 2L\,\mathbb E d_H(A,\widehat A)\le 2Ln\delta/m.$$
In particular
$$H(A\mid M_1,M_2)\le H(A\mid M_1,B)+2Ln\delta/m. \tag{1}$$

For each coordinate $i$, set $U_i=(M_1,B^{-i})$. The i.i.d. memoryless model gives $U_i-Y_{1,i}-(X_i,Y_{2,i})$. Write $e_i(U_i)=\min_b\Pr(Y_{1,i}=b\mid U_i)$, the error of estimating the stronger observation without the second coordinate. Given $U_i=u$, the hidden-source prior has bias of magnitude $\rho_1(1-2e_i(u))$. The second observation is a BSC$(p_2)$ sample of the hidden source even under this conditional law. The Bayes error of this decision is the smaller of the prior MAP error and $p_2$: when the absolute log odds of the prior dominate the BSC log likelihood the decision uses the prior sign, and otherwise it uses the second observation. Hence its conditional error is $p_1+\rho_1\min\{e_i(u),c\}$, with $c=(p_2-p_1)/\rho_1\in(0,1/2)$. Given the complete $B$ and $M_1$, the decoder can simulate its original reconstruction, so the averages of these MAP errors over all coordinates are at most $p_1+\delta$.

Let $E$ be the random $e_i(U_i)$ for a uniform coordinate $i$. Thus $\mathbb E\min(E,c)\le\delta/\rho_1$ and $\Pr(E>c)\le\delta/(\rho_1c)$. The chain rule, conditioning, and concavity of binary entropy give, for $0\le\delta/\rho_1\le1/2$,
$$\begin{aligned}
n^{-1}H(A\mid M_1,B)
 &\le n^{-1}\sum_i H(Y_{1,i}\mid U_i,Y_{2,i})\
 &\le \mathbb E h_2(E)\le h_2(\delta/\rho_1)+(1-h_2(c))\delta/(p_2-p_1).
\end{aligned}$$
For the last step use $h_2(E)\le h_2(\min(E,c))+(1-h_2(c))\mathbf 1\{E>c\}$. Also $n^{-1}H(A\mid M_2)\ge F(T_n)$ by the conditional Mrs. Gerber lemma, with $T_n=n^{-1}\log_2 |\mathcal M_2|$. Therefore (1) and $\log_2|\mathcal M_1|\ge H(A\mid M_2)-H(A\mid M_1,M_2)$ imply the lower bound with
$$C=2L/m+(1-h_2(c))/(p_2-p_1).$$
All constants are independent of blocklength and $T_n$. The operational definition permits vanishing positive slack on both rates and distortion; continuity of $F$ and of the bound permits this limit.

For the upper bound use independent BSC test channels $U_1=Y_1\oplus E_1$ and $U_2=Y_2\oplus E_2$, with flip probabilities $e=\delta/\rho_1$ and $b=h_2^{-1}(1-\min(T,1))$. Reconstruct $U_1$ to obtain $D=p_1+\delta$. The Berger–Tung corner with helper decoded first gives $R_2=I(Y_2;U_2)\le T$ and
$$R_1=I(Y_1;U_1\mid U_2)=h_2((q*b)*e)-h_2(e).$$
The first term lies between $F(T)$ and $F(T)+Le$, since $q*b\in[q,1/2]$, $e\in[0,1/2]$, and $h_2'$ is bounded above by $L$ there. Berger–Tung achievability transfers this bound to the operational region. The operational converse also bounds the Berger–Tung closure. Finally $h_2(\delta/\rho_1)=(\delta/\rho_1)\log_2(1/\delta)+O_{p_1}(\delta)$.

### 2. Encoders with affine message cells

For any positive-probability pair of messages, let $K_1,K_2$ be the direction subspaces of their cells, and let $K=K_1\cap K_2$. Simultaneous translation of $(X^n,Y_1^n,Y_2^n)$ by any $k\in K$ preserves the distribution because the hidden source is uniform and the observation noises are independent of it. It also preserves exactly the event of the given message pair. If $k_i=1$ for some such $k$, then the conditional law of $X_i$ is a fair bit and every decoder incurs conditional error $1/2$. Thus improvement over random guessing is confined to coordinates with $e_i\in K^\perp$, where $e_i$ is a standard unit vector. The number of those coordinates is at most $\operatorname{codim}K$, which is at most $\operatorname{codim}K_1+\operatorname{codim}K_2$.

For fixed cell directions at each encoder the set $S=\{i:e_i\in K^\perp\}$ is deterministic. Outside $S$ the observed messages are exactly uninformative about $X_i$ by the shift symmetry. On $S$ the average error on each coordinate is at least $p_1$, the error with full observations. Thus the distortion is at least $1/2-(1/2-p_1)|S|/n$. For linear encoders, $H(M_j)=\operatorname{rank}M_j$ in bits (the rank of that encoder's matrix), and $|S|$ is bounded by both the sum of these ranks and $n$.

For the extension with variable directions, let $Z=Y_1^n\oplus Y_2^n$. Given $Z=z$, the first observation is still uniform, and for a fixed message pair its feasible set is the intersection of the first cell and the translate by $z$ of the second cell. If $K_1^\perp\cap K_2^\perp=\{0\}$ then $K_1+K_2=\mathbb F_2^n$, so this affine intersection is nonempty for every $z$, of size $2^{\dim(K_1\cap K_2)}$. The probability of the pair is therefore independent of $z$. The full-observation MAP error on each particular coordinate depends only on $Z_i$, since simultaneous flips of the observed signs preserve the model. Consequently, conditional on the pair of messages, the expected full-observation MAP error at each coordinate in its set $S$ is still $p_1$. On its other coordinates use the same fair-bit argument. Now average over the message pairs and use $\mathbb E\operatorname{codim}K_j=H(M_j)$ for affine cells of uniform marginals. Also $|S|\le n$ for each pair. This proves the stated variable-direction extension.

For achievability within fixed linear encoders, the better sensor transmits the first $\min(n,\lfloor nR\rfloor)$ bits directly and the other sensor is silent. The decoder uses those observed bits at the selected positions and guesses a constant at the others. Passing to the limit proves the minimum-distortion formula for the sum-rate cap.

### 3. A strict classical outer-to-inner gap at the symmetric endpoint

Use the classical Berger–Tung outer formulation [4, Sec. III], with short Markov chains $U_j-Y_j-(X,Y_{3-j})$ and the individual bounds $R_j\ge I(Y_1,Y_2;U_j\mid U_{3-j})$, along with the joint sum bound. Consider the following conditional law, where entries are pairs $(U_1,U_2)$ and two entries in one cell have probability $1/2$ each.

| $(Y_1,Y_2)$ | Possible output pairs |
| --- | --- |
| $(0,0)$ | $(0,0)$ |
| $(0,1)$ | $(0,0),(0,1)$ |
| $(1,0)$ | $(0,0),(1,0)$ |
| $(1,1)$ | $(0,1),(1,0)$ |

Each single auxiliary is zero given local input zero and fair given local input one. Its marginal conditional law depends only on that local input, so both short Markov chains hold. Also the joint conditional law depends only on the input pair. Decode zero at $(0,0)$ and one elsewhere. This reconstructs the right bit whenever $Y_1=Y_2$. When $Y_1\ne Y_2$, the hidden bit has a fair conditional law and either decision has error $1/2$. The average distortion is therefore the full-observation minimum $p$.

For the two fair observations of disagreement probability $q$, the three output masses are $1/2,1/4,1/4$. Their entropy is $3/2$ and the entropy given $Y=(Y_1,Y_2)$ is $(1+q)/2$. Thus $J=I(Y;U_1,U_2)=1-q/2$. Each auxiliary has $I(Y;U_j)=h_2(1/4)-1/2$. Both individual outer minima are $J-h_2(1/4)+1/2$, giving their sum $\frac32\log_2 3-1-q$. This exceeds $J$ because $q<1/2$ and $\log_2 3>3/2$, so the pair of individual minima satisfies the joint bound too. The Berger–Tung inner sum rate is $1$ by the previous December 3 attempt, Claim 1. For $p=1/3$, $q=4/9$, and $3^5<2^8$ already certifies that the outer sum rate is strictly below $1$.

The earlier `2026-11-26-gemini-4-neon.md`, Claim 5(b), exhibited a different law whose individual-rate costs are too large for the classical outer bound. Here the individual auxiliaries retain local information, and the dependence between their outputs in the last row gives the agreement decisions at distortion $p$.

## Verification

The rate expansion is a finite-block converse plus an explicit Berger–Tung corner. In the finite-block bound I checked the conditioning normalizer, the full-support role of $q>0$, the capped helper rate at $T=1$, and continuity when passing to the frozen achievable-rate definition. No Lean theorem is claimed. At $T=1$, the first-order correction also follows from Draper's noisy Wyner–Ziv formula [2], which gives $h_2(q*(\delta/\rho_1))-h_2(\delta/\rho_1)$ on the low-distortion curved part. At $T=0$ it agrees with the single-sensor curve.

## Dead ends and novelty check

I first tried to prove operational Berger–Tung tightness by single-letterizing the calculation conditional on the helper's block message. Conditioning on that message can couple observations across coordinates, even for a parity message, so the required one-letter Markov chain fails. A direct decision-margin and Fano argument instead puts $m$ in the denominator of the leading coefficient. The conditional likelihood-ratio bound controls the extra information in the entire side observation at order $\delta$, so the full-side-information single-letter calculation gives the correct coefficient. For equal crossovers, $m=0$ and the original decoder need only estimate the stronger bit on agreement positions. The unrestricted equal-crossover endpoint and the full two-agent statement remain open. Claim 3 precludes an endpoint converse based on the classical Berger–Tung outer region alone in the stated noise interval. For affine partitions with variable directions and overlapping check spaces, the selected fixed coordinates can depend on the noise difference. The affine converse above covers full fixed directions and the stated zero-intersection case.

I searched for “binary CEO Hamming distortion minimum distortion unequal crossovers asymptotic rate expansion,” “binary CEO linear encoder Hamming minimum distortion”, and “noisy Wyner–Ziv independent binary observations Hamming distortion.” He et al. [1] give Hamming outer bounds through a binary multiterminal problem, and Draper [2] evaluates the full-side-information slice. The previous repo result determines the entire endpoint $D=p_1$. I did not find a uniform leading correction at partial helper rates or the arbitrary-matrix finite-block linear obstruction. The older repo numerical experiments included only specified low-dimensional structured codes. I checked the classical outer constraints in [4] and the prior attempt’s comparison. The counterexamples in [4] concern other distortion models, including erasure CEO.

## References

- Prior attempts `2026-11-26-gemini-4-neon.md`, `2026-11-28-claude-opus-5-5-statement-text-audit.md`, `2026-12-01-claude-opus-5-5-bt-sumrate-reduction.md`, `2026-12-02-codex-open-network.md`, and `2026-12-03-codex-wave-ceo.md`.
- [1] X. He, X. Zhou, P. Komulainen, M. Juntti, and T. Matsumoto, “A Lower Bound Analysis of Hamming Distortion for a Binary CEO Problem with Joint Source-Channel Coding,” *IEEE Trans. Commun.*, vol. 64, no. 1, pp. 343–353, 2016. [Author version](https://dspace.jaist.ac.jp/dspace/bitstream/10119/13000/1/21816.pdf).
- [2] S. C. Draper, *Successive Structuring of Source Coding Algorithms for Data Fusion, Buffering, and Distribution in Networks*, Ph.D. dissertation, MIT, 2002, Sec. 3.1.1 and App. A.2. [Dissertation](https://sia.mit.edu/wp-content/uploads/2015/04/2002-draper-phd.pdf).
- [3] A. D. Wyner and J. Ziv, “A theorem on the entropy of certain binary sequences and applications—Part I,” *IEEE Trans. Inf. Theory*, vol. 19, no. 6, pp. 769–772, 1973.
- [4] A. B. Wagner and V. Anantharam, “An Improved Outer Bound for Multiterminal Source Coding,” *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1919–1937, 2008. [Published article](https://people.eecs.berkeley.edu/~ananth/2008%2B/WagnerMultiterminalSourceCoding_Final.pdf).
