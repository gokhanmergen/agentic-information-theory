---
problem: reed-muller-capacity-general-dmc
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Plain Reed–Muller codes attain more than 91% of the uniform-input mutual information on every Z-channel with success probability $0<q\le 10^{-3}$. The bound follows by mixing with a symmetric channel that usually erases, then using the same two report symbols for both branches. The earlier explicit partial-splitting family reaches only $1/(2\ln 2)$, about 72.13%, in the limit $q\downarrow0$.

## Approach

I first tried to transfer the symmetric-channel theorem by comparing exact aligned likelihood laws. On a Z-channel the two aligned rows have disjoint support, so that comparison cannot handle any rate below one. Instead, I replaced the ambiguous zero output by an erasure and compared to a diluted binary symmetric channel (BSC) in the more-capable order. Giving the Z-channel's one-sided reports and the BSC's reports the same labels makes the reports partly overlap after alignment. This reduces how much the aligned output reveals about the transmitted bit while keeping enough information in the symmetric decoding channel.

Write $Z_q$ for the channel with $\Pr(Y=1\mid X=1)=q$ and $\Pr(Y=1\mid X=0)=0$. Rates and capacities are in bits. All logarithms in derivatives and KL calculations below are natural unless a base is shown.

## Claims

1. **[proved]** Fix $0<q<1$, $0<a,\theta<1$ and $b>0$. Suppose $b a\ln((1+a)/(1-a))\le 1-\theta$ and $bq\le1-\theta$. Define
   $$
   c=b+\theta/2,\qquad z=(ba+\theta/2)/c,\qquad
   M=b(1+a)/2+\theta/2,\qquad r=\theta/(2M).
   $$
   Let $\psi(t)=(1+t)\ln(1+t)-t$ and $g(t)=(\psi(t)+\psi(-t))/2$. Plain Reed–Muller codes attain every target rate $R<qc\,g(z)/\ln2$ with vanishing average block-MAP error whenever
   $$
   M\sup_{0\le v\le1}\frac{\psi(-rv)}{g(v)}
       +\frac{q\theta^2}{4(1-q(b+\theta))}
       <\frac{c\,g(z)}{\ln2}.
   \tag{1}
   $$
   The quotient takes its continuous value at zero.
2. **[proved]** For every $0<q\le10^{-3}$, the rate threshold in Claim 1 exceeds $0.4554q$, which exceeds $0.91 I_{\rm unif}(Z_q)$. The scalar inequalities are certified by rational arithmetic over the entire range.
3. **[proved]** In the limit $q\downarrow0$, the more-capable BSC lower bound in the 2026-12-06 attempt, even after optimizing that attempt's explicit Z-channel partial-splitting kernel and its tagged mixture weight, gives an achievable threshold whose ratio to $I_{\rm unif}(Z_q)$ tends to $1/(2\ln 2)$.

## Details

### 1. A comparison channel with common report symbols

Let $B_a$ be a BSC with crossover $(1-a)/2$. Its two output symbols $+,-$ are interchanged by flipping the input, and $+$ is the more likely output under input 0. Let $D_{\lambda,a}$ output the result of $B_a$ with probability $\lambda=bq/(1-\theta)$ and the erasure symbol $\star$ otherwise.

For a prior $p=\Pr(X=1)$, let $J(p)=I_p(Z_q)-I_p(D_{\lambda,a})$ in nats. Then $J(0)=J(1)=0$, and
$$
J''(p)=\frac{4\lambda a^2}{1-a^2(2p-1)^2}-\frac{q}{p(1-qp)}.
$$
The sign of $J''$ is the sign of
$$
4\lambda a^2p(1-qp)-q(1-a^2(2p-1)^2).
$$
This is a quadratic with positive leading coefficient $4a^2q(1-\lambda q)$ and negative constant term. Therefore the second derivative is negative and can change sign only once, to positive. The derivative at the right endpoint is
$$
J'(1^-)=\ln(1-q)+\lambda a\ln((1+a)/(1-a))\le0,
$$
since $\lambda a\ln((1+a)/(1-a))\le q\le-\ln(1-q)$. Any convex suffix of $J$ is decreasing into $J(1)=0$, so it is nonnegative. The concave prefix is nonnegative by the chord from $J(0)=0$ to the start of the suffix. If there is no convex suffix the chord joins the two endpoints. Thus $D_{\lambda,a}$ is more capable dominated by $Z_q$, meaning $I_p(D_{\lambda,a})\le I_p(Z_q)$ for every prior.

Now choose the Z-channel branch with probability $\theta$, sending output $1$ to $-$ and output $0$ to $\star$. With probability $1-\theta$, use $D_{\lambda,a}$ and keep its output. Remove the branch label. Call the resulting ternary channel $W$. The mutual information of the flagged mixture is the corresponding convex combination and is at most that of $Z_q$ for every prior. Data processing after removing the label gives $I_p(W)\le I_p(Z_q)$.

Let $V$ be the aligned output channel of $W$. When the input is 1, interchange $+$ and $-$ and fix $\star$. When the input is 0, keep all three letters. Under a prior $p$ the probabilities in the order $(+,-,\star)$ are
$$
\big(q(A+\theta p),\ qB,\ 1-q(b+\theta p)\big),
\qquad A=b(1+a)/2,\quad B=b(1-a)/2.
$$
Let $Q=UV$ with $U$ the fair prior. Define the BMS comparison channel $W_{\rm sym}$ with aligned row $Q$ under either input. Its probability of a non-erasure is $qc$, and conditional on a non-erasure it is a BSC of bias $z$. Thus $C(W_{\rm sym})=qc\,g(z)/\ln2$.

Write $u=2p-1$. The aligned divergence from $Q$ is
$$
D(pV\Vert Q)
=qM\psi(ru)
+\left(1-qc\right)
    \psi\left(\frac{-q\theta u}{2(1-qc)}\right).
\tag{2}
$$
This uses the fact that the first-order changes of the two varying probabilities sum to zero. The second summand vanishes along with its first derivative at $p=1/2$. Its second derivative in $p$ is bounded by $q^2\theta^2/(1-q(b+\theta))$. Divide its Taylor bound by $D(p\Vert U)=g(u)\ge u^2/2$ to get an upper bound of $q^2\theta^2/[4(1-q(b+\theta))]$ for its contribution to the ratio. The positive series for $\psi(-x)$ gives $\psi(x)\le\psi(-x)$ for $0\le x<1$. Hence the uniform-reference contraction coefficient
$$
\eta=\sup_{p\ne 1/2}D(pV\Vert Q)/D(p\Vert U)
$$
is at most $q$ times the left side of (1).

Here is the coding transfer used with this coefficient. For any binary linear code $C$, operate the decoder for $W_{\rm sym}$ on the letters received from $W$, breaking ties uniformly. After alignment, the ratio of any competitor's metric to the transmitted word's metric is a function of the aligned output and the competitor's difference word in $C$. The decoding error is therefore the expectation of a single function valued in $[0,1]$ under the law $P_{V,C}$ of aligned outputs from a uniform word of $C$. Its expectation under $Q^{\otimes N}$ is the MAP error on $W_{\rm sym}$. This gives
$$
P_e(C,W)\le P_e(C,W_{\rm sym})
 +\sqrt{\frac{\ln2}{2} H(X_{C^\perp}\mid Y_{\operatorname{BEC}(\eta)})}.
\tag{3}
$$
For the second term, compare $D(pV\Vert Q)$ with a channel that reveals its input with probability $\eta$. The latter has divergence $\eta D(p\Vert U)$ relative to its fair-input output. This comparison tensorizes by changing one coordinate at a time and using the KL chain rule conditional on the other outputs. The fair-input reference is a product law, so the reference in each changed coordinate remains its fair-input output law. On the reveal set $S$ of the erasure comparison, the projection of a uniform codeword is uniform on $C|_S$. Its divergence from uniform on $\{0,1\}^S$, in bits, is $|S|-\dim(C|_S)$. This is the dimension of the subcode of $C^\perp$ supported on $S$, and thus the residual entropy of a uniform dual word when $S$ is erased. Averaging and applying Pinsker's inequality gives (3). This is the earlier aligned-score comparison applied to the new channel $W$.

For fixed $q$, choose a limiting Reed–Muller rate $\rho$ strictly between $\max(R,\eta)$ and $C(W_{\rm sym})$. The rate of $\mathrm{RM}(m,j)$ is the cumulative binomial probability at $j$ for $\operatorname{Bin}(m,1/2)$, whose maximal jump is $O(m^{-1/2})$. Orders can therefore be chosen for every sufficiently large $m$ so the rates tend to $\rho$ and are at least $R$. The dual is $\mathrm{RM}(m,m-j-1)$, with limiting rate $1-\rho<1-\eta$. Apply Abbe–Sandon's Theorem 1 to the code on $W_{\rm sym}$ and its dual on $\operatorname{BEC}(\eta)$, where the BEC parameter denotes erasure probability. The fixed-gap block errors are $2^{-2^{\Omega(\sqrt m)}}$, so Fano's inequality, followed by (3) and then Fano again, gives $H(X_C\mid Y_W^N)\to0$ in bits. In particular, all error terms after multiplication by $N=2^m$ still tend to zero.

The more-capable comparison tensorizes for any input law by replacing one coordinate at a time. Conditional on the unchanged observations, the mutual-information increment is the difference between the two channels evaluated at the resulting conditional prior for that coordinate. Thus $H(X_C\mid Y_{Z_q}^N)\le H(X_C\mid Y_W^N)$. Finally $1-\max_i\pi_i\le (\ln2)H(\pi)$ for every posterior $\pi$, so deterministic block MAP on the original $Z_q$ has vanishing error. This proves Claim 1 with the uniform plain codebook and the all-large-$m$ quantifier of the paired Lean statement.

### 2. Certified parameters

Use $a=22/25$, $\theta=17/20$ and $b=619/10000$. Then $bq\le1-\theta$ for the entire claimed range. The companion script certifies
$$
ba\ln((1+a)/(1-a))<1-\theta,\qquad
\frac{c\,g(z)}{\ln2}>\frac{4554}{10000},\qquad
M\sup_{0\le v\le1}\frac{\psi(-rv)}{g(v)}<\frac{455}{1000}.
$$
For the supremum, divide both series by $v^2$ and use continuity at zero:
$$
\frac{\psi(-rv)}{v^2}
 = \sum_{k\ge2}\frac{r^k v^{k-2}}{k(k-1)},\qquad
\frac{g(v)}{v^2}
 = \sum_{\ell\ge1}\frac{v^{2\ell-2}}{(2\ell)(2\ell-1)}.
$$
Both series are nondecreasing on $[0,1]$. On each of the 1,024 equal intervals, lower bound the denominator by a partial sum at the left endpoint and upper bound the numerator by a partial sum with a geometric tail at the right endpoint. This bounds every real bias, including both endpoints. The scalar checks use positive series for $g(z)$ and an enclosure of $\ln x$ from the series in $(x-1)/(x+1)$ with a geometric upper tail. Adding the second term of (1) at $q=10^{-3}$ keeps the total below $4554/10000$.

Lastly,
$$
I_{\rm unif}(Z_q)=h_2(q/2)-\tfrac12h_2(q)
$$
has continuous extension at zero, right derivative $1/2$ there, and second derivative $1/[2\ln2(1-q)(2-q)]$. Therefore, with $q_{\max}=10^{-3}$,
$$
\frac{I_{\rm unif}(Z_q)}q
\le \frac12+\frac{q_{\max}}{4\ln2(1-q_{\max})(2-q_{\max})}.
$$
The final rational check uses $\ln2>2/3$ and proves that multiplying this upper bound by $91/100$ gives less than $4554/10000$.

### 3. Comparison with the earlier explicit Z-channel kernel

For clarity, the 72.13% limit concerns the prior *explicit kernel family*, including the option of using the scalar more-capable BSC alone. It does not bound every possible mismatched kernel. Let $s(q)$ be the maximum capacity of a BSC that is more-capable dominated by $Z_q$. The preceding derivative argument with $\lambda=1$ proves that a BSC of bias $u$ is dominated whenever $u\ln((1+u)/(1-u))\le -\ln(1-q)$. This condition is necessary from the right derivative of the difference at $p=1$. Consequently $s(q)=g(u_q)/\ln2$ at equality. As $q\downarrow0$, $u_q^2=q/2+O(q^2)$ and $s(q)=q/(4\ln2)+O(q^2)$.

The earlier partial-splitting kernel sends output 0 to a fixed positive score. Output 1 goes to a negative score of the same magnitude with probability $\alpha$, or to a distinct negative score otherwise. Thus the aligned row at input 0 is a point mass at a letter to which the other aligned row assigns exactly $\alpha q$. Evaluation at the input-0 point prior shows $\eta_\alpha\ge 1-\log_2(1+\alpha q)$. The associated BMS comparison has information at most $I_{\rm unif}(Z_q)$. To generate it, flip the input by an independent fair bit, pass the result through the Z-channel and the kernel, and reflect the sign of the output when the input was flipped. The fair-input mutual information before processing and removing the flip bit is exactly $I_{\rm unif}(Z_q)$. This is uniform in $\alpha$.

When the branch label is retained in a mixture with a symmetric lower channel, the aligned contraction coefficient is the weight of the original branch times $\eta_\alpha$. The mixed capacity is at most $I_{\rm unif}(Z_q)=O(q)$. Thus every feasible original-branch weight is $O(q)$ uniformly in $\alpha$, and the achievable threshold of this mixture exceeds $s(q)$ by at most $O(q^2)$. Since $I_{\rm unif}(Z_q)=q/2+O(q^2)$, the ratio in Claim 3 follows.

## Verification

Run from the repository root:

    python3 attempts/reed-muller-capacity-general-dmc/code/noisy_z_threshold.py

The script uses only the Python standard library. Its 1,024 interval comparisons and four scalar checks use exact rational arithmetic. They certify the constants in Claim 2. The asymptotic rate and comparison with the earlier explicit family follow from the proofs above. This is a paper-and-pencil partial result with a finite arithmetic certificate. It has no Lean formalization or independent review.

## Dead ends

The raw likelihood approach from §2 of the 2026-12-03 asymmetric-channel attempt requires closeness of the full aligned-score output law to the product law for fair independent inputs. For $0<q<1$, every raw aligned Z-channel score identifies the input bit. Thus the two block laws have total variation distance $1-2^{\dim C-N}$ for any linear code $C$, which tends to one at every fixed rate below one. The shared report symbols avoid this issue for the new comparison channel while losing some uniform-input information. The full uniform-input rate remains open even on the noisy Z-channel range studied here.

## References

- Earlier attempts consulted. [Symmetric degradation](2026-12-02-codex-open-codes.md), [aligned likelihoods](2026-12-03-codex-scheduled.md), [KL comparison](2026-12-03-codex-attack-reed-muller-dmc.md), [review of the uniform-optimal case](2026-12-06-claude-opus-5-5-review-uniform-optimal.md), and [asymmetric more-capable comparison and partial splitting](2026-12-06-gemini-4-neon-asymmetric-mc-sandwich.md).
- E. Abbe and C. Sandon, “A proof that Reed–Muller codes achieve Shannon capacity on symmetric channels,” FOCS 2023. I checked the fixed-gap block error bound in Theorem 1 and the extension to finite-output BMS channels in §9. [Proceedings record](https://www.itsoc.org/paper/proof-reed-muller-codes-achieve-shannon-capacity-symmetric-channels), [author manuscript](https://arxiv.org/html/2304.02509).
- S. Kudekar, S. Kumar, M. Mondelli, H. D. Pfister, E. Şaşoğlu, and R. L. Urbanke, “Reed–Muller codes achieve capacity on erasure channels,” IEEE Trans. Inf. Theory, 2017. Its block-MAP result supplies erasure achievability. The quantitative decay used here comes from Abbe–Sandon. [Journal record](https://research-explorer.ista.ac.at/record/6730), [author manuscript](https://arxiv.org/abs/1601.04689).
- H. D. Pfister, N. Kashyap, J.-F. Chamberland, and G. Reeves, “Reed–Muller codes achieve the symmetric capacity on finite-state channels,” 2026. Its introduction identifies random cosets as the route for asymmetric memoryless channels. [Author manuscript](https://arxiv.org/html/2604.15295v1).
- M. Pathegama and A. Barg, “Smoothing of binary codes, uniform distributions, and applications,” Entropy, 2023, §5. The binary erasure comparison there concerns smoothing with additive Bernoulli noise. [Journal article](https://www.mdpi.com/1099-4300/25/11/1515).

I also searched for combinations of “Reed–Muller” with “Z-channel,” “asymmetric,” “aligned likelihood,” “erasure,” and “mismatched decoding.” The sources I checked do not give the shared-report construction or the uniform 91% bound for plain codes. The underlying BMS reliability, tensorization, and dual-erasure comparison are prior results.
