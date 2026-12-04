---
problem: covert-communication-second-order
date: 2026-12-03
attempter: codex-attack-covert
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a binary-input covert channel with equal active-symbol divergence at Bob and the warden, the first-order key requirement vanishes. If the warden's log-likelihood variance is positive, attaining the optimal message dispersion still requires a key of order $n^{1/4}\sqrt{\log n}$. The exact constant depends on the covertness metric and the allowed remainder in the message count. With zero warden variance the optimal key instead has a sharp $n^{1/4}$ coefficient determined by Bob's dispersion. Under KL covertness, a bounded key actually forces a bounded message count when the warden variance is positive.

## Approach

The two prior attempts give analytic achievability of the frozen missed-detection claim using unrestricted keys. I checked their constant-weight comparison and the finite-key expurgation in [2]. The critical regime $D(P_1\|P_0)=D(Q_1\|Q_0)$ remains after their results. Combine a warden score test with the union of codeword-specific likelihood events. For KL, reference the product of the average warden marginal and use the portion of the divergence budget left after the first-order shift. Match the converses by moderate-deviation resolvability with constant-weight random coding.

## Claims

Use natural logarithms. As in the frozen model, use independent uniform messages and keys, deterministic encoding and decoding, maximal error at most $\varepsilon\in(0,1)$, finite alphabets, $P_1\ll P_0$, $Q_1\ll Q_0$, and $Q_1\ne Q_0$. Set $D=D(P_1\|P_0)=D(Q_1\|Q_0)>0$, $V_B=\operatorname{Var}_{P_1}\log(P_1/P_0)$, $V_W=\operatorname{Var}_{Q_1}\log(Q_1/Q_0)$, and $\chi=\chi^2(Q_1\|Q_0)$. Let $A=s/\sqrt\chi$, with $s$ as follows.

| Covertness constraint | $s$ |
|---|---|
| $D(R_n\|Q_0^n)\le\delta$, $\delta>0$ | $\sqrt{2\delta}$ |
| $\mathrm{TV}(R_n,Q_0^n)\le\delta$, $0<\delta<1$ | $2\Phi^{-1}((1+\delta)/2)$ |
| $\beta_\alpha(Q_0^n,R_n)\ge 1-\alpha-\delta$, $0<\alpha<1$, $0<\delta<1-\alpha$ | $\Phi^{-1}(1-\alpha)-\Phi^{-1}(1-\alpha-\delta)$ |

The missed-detection converse uses deterministic tests, and the achievability works for randomized tests. Write
$$m_n^\star=AD\sqrt n+\Phi^{-1}(\varepsilon)\sqrt{A V_B}\,n^{1/4}.$$
For $0\le a<1/4$ require $\log M_n\ge m_n^\star-O(n^a+\log n)$. At $a=1/4$ require $\log M_n\ge m_n^\star-o(n^{1/4})$.

1. **[proved]** If $V_W>0$, the sharp key length is
   $$\log K_n = (c_a+o(1))\sqrt{A V_W}\,n^{1/4}\sqrt{\log n},\qquad
   c_a=\begin{cases}
   \sqrt{3/2-2a},&\mathrm{KL},\\
   \sqrt{1-2a},&\mathrm{TV\ or\ missed\ detection}.
   \end{cases}$$
   Here sharp means a lower bound on the liminf of the normalized key length of every admissible sequence and the existence of an admissible sequence attaining the constant. In particular $\sqrt{A V_W}$ and $\sqrt{A V_W/2}$ are the respective key coefficients for attaining dispersion.
2. **[proved]** If $V_W=0$, the sharp key length, in the same sense, is
   $$\log K_n=\bigl(\sqrt{A V_B}\,[\Phi^{-1}(1-\varepsilon)]_++o(1)\bigr)n^{1/4}.$$
   If $V_B>0$ and $\varepsilon>1/2$, the achievability sequence can have one key. If $V_B=0$ or $\varepsilon=1/2$, it can have $\log K_n=O(\log n)$. All these achievability claims hold with a message remainder $O(\log n)$ when $V_W=0$.

3. **[proved]** In the same equal-divergence regime with $V_W>0$ and fixed KL budget, for any code sequence with $M_n\to\infty$,
   $$\liminf_{n\to\infty}\frac{\log K_n}{\sqrt{(V_W/D)\log M_n\,\log\log M_n}}\ge1.$$
   In particular a bounded key bounds the maximal number of messages uniformly in $n$. For each fixed $0<L_0<AD$, at throughput $\log M_n=L_0\sqrt n+O(n^{1/4})$, the sharp key coefficient relative to $n^{1/4}\sqrt{\log n}$ is $\sqrt{L_0 V_W/(2D)}$.

## Details

### 1. Weight control for any near-optimal code

Write $w$ for the weight of the codeword selected by a uniform key-message pair, $w_*=A\sqrt n$, $z=\Phi^{-1}(\varepsilon)$, and $b_n=n^a+\log n$. At each key, a constant-weight subcode of size $J$ satisfies
$$\log J\le wD+z\sqrt{wV_B}+O(\log(n+2)). \tag{1}$$
This is the binary case of [2, Eq. (2)]. For completeness, Bob's true log likelihood against $P_0^n$ has mean $wD$ and variance $wV_B$. With a fixed sufficiently large additive constant at the Gaussian quantile, the probability below the threshold is at least $\varepsilon+c/(1+\sqrt w)$ by Berry–Esseen. For bounded $w$ enlarge the constant, and for $V_B=0$ the true likelihood is constant. Each successful decision region intersects the sublevel event in at least $c/(1+\sqrt w)$ true probability, so its $P_0^n$ probability is at least that quantity times the negative exponential of the threshold. Sum over disjoint decision regions to obtain (1).

For each key, the weight classes of size below $M/(n+1)^3$ contain at most $(n+1)^{-2}$ of the messages. For every other word (1) holds with $M$ in place of $J$ after increasing the logarithmic remainder. Call these words retained for the analysis, without altering the induced law. Inverting $wD+z\sqrt{wV_B}$ below $w_*$ gives
$$w\ge w_*-O(b_n) \tag{2}$$
for all retained words, using the assumed lower message count. Indeed, weights below $w_*/2$ violate (1) for large $n$. Above this threshold the derivative of that function is $D+O(n^{-1/4})$, bounded below by $D/2$. At $a=1/4$ the stronger message remainder still implies (2).

Put $u=Q_1/Q_0-1$ on the support of $Q_0$ and let $S_n=\sum_i u(Z_i)/\sqrt{n\chi}$. It has mean zero under the null and conditional mean $\sqrt\chi\,w/\sqrt n$ under every codeword. In the TV case take the rejection set $G_n=\{S_n>s/2\}$. In the missed-detection case take $G_n=\{S_n>\Phi^{-1}(1-\alpha)+C/\sqrt n\}$, with $C$ fixed large enough that the null probability leaves at least $n^{-2}$ slack below $\alpha$ for all large $n$. Null Berry–Esseen gives both statements with the same order of error. Denote the limiting threshold by $t$ and the target power by $\pi_*=\Phi(s-t)$. For warden words of weight at most $\sqrt n\log n$, Berry–Esseen gives conditional power $\Phi(\sqrt\chi w/\sqrt n-t)+O(n^{-1/2}\log n)$, uniformly. The centered variance is $1+O(w/n)$ and replacing it by $1$ incurs $O(w/n)$ uniformly by boundedness of $|r|\Phi'(r)$. Larger weights have power $1-\exp(-\Omega(\log^2 n))$ by Hoeffding. The average power of $G_n$ is at most $\pi_*+O(n^{-1/2})$ for TV by applying the constraint to this set, and at most $\pi_*$ for missed detection. Equation (2) gives power at least $\pi_*-O(b_n/\sqrt n)$ on all retained words. Any fixed positive excess in $w/\sqrt n$ over $A$ would improve this power by a fixed amount. Therefore $w/\sqrt n\to A$ in probability in both models.

For KL, let $\bar w=\mathbb E w$ and $Q_* = Q_0(1+\bar w u/n)$. The exact identity
$$D(R_n\|Q_0^n)=n D(Q_*\|Q_0)+D(R_n\|Q_*^n) \tag{3}$$
follows by summing the coordinate log ratios. Pinsker first gives $\bar w=O(\sqrt n)$, then Taylor expansion yields $\bar w\le w_*+O(1)$. Equation (2) gives $\bar w\ge w_*-O(b_n)$, implying
$$D(R_n\|Q_*^n)=O(b_n/\sqrt n). \tag{4}$$
Since weights below $w_*-O(b_n)$ have probability $O(n^{-2})$, the bound on their mean also gives $w/\sqrt n\to A$ in probability.

### 2. Moderate-deviation key converse

Given a weight-$w$ word $x$, write $\ell_x(Z^n)=\log(dQ_x/dQ_0^n)$, where $Q_x$ is its warden product law. Its distribution under $Q_x$ is the sum of $w$ independent active log-likelihoods. These random variables are bounded on their law's support and have mean $D$. If $V_W>0$, the centered standardized sum at threshold $c\sqrt{\log n}$ has upper-tail probability $n^{-c^2/2+o(1)}$ uniformly for $A\sqrt n-O(b_n)\le w\le 2A\sqrt n$ and fixed $c>0$. The upper bound follows by Chernoff tilting and the third-order moment-generating-function expansion. For the lower bound choose the tilt whose centered mean is $\sqrt{wV_W}(c\sqrt{\log n}+2)$ and apply Berry–Esseen to an interval of width one tilted standard deviation on either side of that mean. This interval lies above the threshold and has probability bounded below. Undoing the tilt costs $\exp(-c^2\log n/2-O(\sqrt{\log n})-O((\log n)^{3/2}/\sqrt w))$. The moment and variance estimates are uniform in the displayed weight range.

Suppose the key coefficient is strictly below the claimed threshold on a subsequence. Choose a fixed $c>0$ between the proposed normalized coefficient on this subsequence and the claimed constant, and put
$$T_n=\bigcup_x \{\ell_x>\log(MK)+d_n\}.$$
The union is over all key-message pairs, as an upper bound on the count even when words repeat. It has null probability at most $e^{-d_n}$. For retained words with $w\le 2w_*$, (1) gives $\log M-wD=O(n^{1/4})$ as an upper bound. By (2), the threshold for the active sum is at most $wD+c\sqrt{w V_W\log n}$ for all large $n$, when $d_n=o(n^{1/4}\sqrt{\log n})$. Almost all words are retained and lie in this weight range. Their own event in the union consequently has true probability at least $n^{-c^2/2+o(1)}$ uniformly.

For TV and missed detection choose $d_n=3\log n$ and add $T_n$ to $G_n$. Under each retained word of weight at most $2w_*$ the active portion of $S_n$ is bounded in absolute value by a constant. The innocent portion is independent of the active outputs and, by the ordinary CLT, has probability bounded below of being below any fixed negative threshold. Thus the word's own likelihood event occurs outside $G_n$ with probability at least a fixed multiple of its original probability, uniformly over such words. The resulting deterministic union increases the power by at least $n^{-c^2/2+o(1)}$ over the baseline lower bound $\pi_*-O(b_n/\sqrt n)$. Its additional null probability is at most $n^{-3}$. For missed detection the union is an admissible test at size $\alpha$. For TV the null increase subtracts only $n^{-3}$. As $c^2/2<1/2-a$, the extra power contradicts either covertness constraint.

For KL take $d_n=n^{1/4}/\log n$ and intersect $T_n$ with $\{\sum_i u(Z_i)\le\sqrt n\log n\}$. This loses superpolynomially small true probability uniformly for the same retained weight range, by Hoeffding. Its probability $p_n$ under $R_n$ still exceeds $n^{-c^2/2+o(1)}$, while its probability under $Q_*^n$ is at most $\exp(-d_n+O(\log n))$. This follows from $Q_*^n/Q_0^n\le\exp((\bar w/n)\sum_i u(Z_i))$ on that event. Binary data processing on the event lower bounds $D(R_n\|Q_*^n)$ by $p_n(d_n-O(\log n))-h(p_n)$, with $h(p)\le p(1+\log(1/p))$. The result is at least $n^{1/4-c^2/2+o(1)}$. For $c^2/2<3/4-a$ this contradicts (4).

If $V_W=0$, then $\ell_x=wD$ almost surely under every word. The retained-word bound (1) and weight concentration give $wD-\log M\ge -z\sqrt{A V_B}\,n^{1/4}-o(n^{1/4})$ on an event of probability $1-o(1)$. The $o(n^{1/4})$ can be made uniform on that event by choosing a slowly shrinking neighborhood of $A$ in the concentration result. Whenever $-z\sqrt{A V_B}>0$ and the key falls below the asserted coefficient by a positive constant, each such word's own event in $T_n$ has probability one, for either choice of $d_n$ above. This gives the same contradictions. If the asserted coefficient is zero, nonnegativity already proves the converse.

### 3. Constant-weight achievability at the sharp scale

For a selected integer $w=w_* - o(\sqrt n)$ below $w_*$, let $F$ be the warden law from uniform weight-$w$ input, let $Q_q=Q_0(1+q u)$ with $q=w/n$, and denote their densities against $Q_0^n$ by $f,g$. The earlier binary attempt [1, Claims 1–2] proves $\|f-g\|_2=O(n^{-1/2})$ and $\|f\|_2=O(1)$, uniformly for $w\asymp\sqrt n$. Its testing estimates, or [2, Details §1], show that $F$ meets TV and missed-detection covertness with slack of order $(w_*-w)/\sqrt n$ whenever $w_*-w\to\infty$ and $w_*-w=o(\sqrt n)$. For KL the same slack holds for $nD(Q_q\|Q_0)$ by Taylor expansion.

For KL we use a finer bound on $D(F\|Q_q^n)$ than the entropy-continuity estimate of [2]. Write $r_i=1+u(z_i)$ and $\bar r=n^{-1}\sum_i r_i$. Sampling indices uniformly with replacement and conditioning on distinctness shows $f\le C(\bar r)^w\le C\exp(q\sum_i u(z_i))$. The distinctness probability under uniform indices is bounded away from zero for $w=O(\sqrt n)$. When $\bar r\ge1/2$, the same sampling calculation with index probabilities $r_i/(n\bar r)$ gives $f\ge c(\bar r)^w$. Indeed, every such index probability is $O(1/n)$ and the probability of drawing no repeat in $w$ trials is at least $\prod_{i=0}^{w-1}(1-Ci/n)$, bounded away from zero. Also $\log g=q\sum_i u(z_i)+O(1)$ uniformly by Taylor expansion. Under the null, $f,g,g^{-1}$ therefore have uniformly bounded moments of every fixed positive order by Hoeffding's lemma. On $|\sum_i u(z_i)|\le C_0\sqrt{n\log n}$, $g^{-1}\le n^{o(1)}$. Choose $C_0$ so that the complement has null probability at most $n^{-6}$. Cauchy–Schwarz and the moment bounds then give
$$
 D(F\|Q_q^n)\le\chi^2(F\|Q_q^n)=\mathbb E_{Q_0^n}[(f-g)^2/g]
 \le n^{-1+o(1)}. \tag{5}
$$

Draw $M_0$ independent weight-$w$ words per key at $K_0$ independent keys. By the threshold-decoder argument of [1, §3] and [2, §1], choose a threshold $\gamma=wD+z\sqrt{wV_B}-O(1)$ with true miss at most $\varepsilon-\tau$ for $\tau\asymp1/\sqrt w$. This uses the Berry–Esseen bound with a fixed additional margin in the quantile. At $V_B=0$ take $\gamma=wD-1$. With $M_0=\lfloor e^\gamma n^{-13}\rfloor$, the expected average probability of any false pass is $O(n^{-13})$, by the bounded $L^2$ norm of Bob's constant-weight output density. Thus $\log M_0=wD+z\sqrt{wV_B}-O(\log n)$. Choose the smallest $K_0\ge1$ with
$$\log(M_0K_0)\ge wD+c\sqrt{w V_W \log n}$$
for any fixed $c>c_a$ when $V_W>0$. Below let $L=M_0K_0$ and let $R_{\mathcal C}$ be the empirical warden law. Rounding the key count changes its log by at most a constant.

For TV and missed detection, truncate each density $dQ_x/dQ_0^n$ above $\exp(B_n)$ with $B_n=wD+c'\sqrt{w V_W\log n}$ for $c_a<c'<c$. If $p$ is the tail probability under a word, the deleted mass for both the mean law and the empirical law is $p$, and $p\le n^{-c'^2/2+o(1)}$. The centered sample mean of the truncated densities has expected $L^2(Q_0^n)$ norm at most $\sqrt{e^{B_n}/L}$. Therefore $\mathbb E\mathrm{TV}(R_{\mathcal C},F)\le p+\frac12\sqrt{e^{B_n}/L}=o(n^{a-1/2})$ by a polynomial margin in the exponent.

For KL, conditioning on the first sampled word and output and applying Jensen to the other $L-1$ terms gives the direct bound
$$\mathbb E D(R_{\mathcal C}\|Q_q^n)\le D(F\|Q_q^n)+\mathbb E_{X,Z}\log\bigl(1+e^{\ell_X(Z)}/(L f(Z))\bigr). \tag{6}$$
Here $X$ is uniform of weight $w$ and $Z\sim Q_X$. On $\bar r\ge1-\log n/\sqrt n$ the lower bound on $f$ gives $f\ge n^{-C_1}$. Under every such input law the complement has superpolynomially small probability by Hoeffding. On it, the logarithm in (6) is bounded by $O(n)$ because $e^{\ell_X}/f\le\binom nw$ on the support of $Q_X$. Thus it suffices to upper bound the expectation of $\log(1+\exp(\ell_X-\log L+C_1\log n))$. Use $\log(1+e^u)\le\theta^{-1}e^{\theta u}$ for $0<\theta\le1$ and take $\theta=c\sqrt{\log n/(w V_W)}$. The bounded-summand expansion $\log\mathbb E e^{\theta(\ell_X-wD)}=wV_W\theta^2/2+O(w\theta^3)$ gives the bound $n^{1/4-c^2/2+o(1)}$. Together with (5) this is $o(n^{a-1/2})$ by a polynomial margin. The sum over all coordinate marginal changes of log likelihood against $Q_q^n$ is fixed by $w$, so
$$D(R_{\mathcal C}\|Q_0^n)=nD(Q_q\|Q_0)+D(R_{\mathcal C}\|Q_q^n).$$

For $0<a<1/4$ choose $w=\lfloor w_*-n^a\rfloor$, for $a=0$ choose $w=\lfloor w_*-\log n\rfloor$, and for $a=1/4$ choose $w=\lfloor w_*-n^{1/4-\eta}\rfloor$ with $\eta>0$ smaller than the polynomial margins above. These weights have enough covertness slack and the required message remainder. At $V_W=0$ use the $a=0$ weight for every case and take the smallest $K_0\ge1$ with $\log L\ge wD+C_2\log n$. For TV and missed detection, no truncation is needed since $e^{\ell_X}=e^{wD}$ on its support. For KL the bound (6) is also negligible at any desired polynomial rate apart from (5) when $C_2$ is sufficiently large. This gives the key constants in Claim 2 and the stated keyless case because $\log M_0>wD+C_2\log n$ eventually if $z\sqrt{V_B}>0$.

Finally apply Markov's inequality to the average false-pass probability and the relevant warden approximation. A codebook exists with false-pass probability at most $n^{-10}$ and approximation error below half the covertness slack. Discard keys with mean false-pass probability above $n^{-6}$, then discard words above $\tau$ in the remaining keys. Keep the same $\lfloor(1-n^{-4})M_0\rfloor$ words per kept key, possible because the bad fraction per kept key is at most $n^{-6}/\tau$. The new maximal error is at most $\varepsilon$ and the removal changes the warden law by $O(n^{-4})$ in TV. For KL the finite-alphabet entropy modulus and bounded $\log Q_0$ on its support turn this into $O(n^{-3}\log n)$ in divergence. For one initial key the bounds keep that key. The log message and key sizes are altered by $o(1)$. Taking a diagonal sequence as $c\downarrow c_a$ gives the exact key coefficient without losing the required message remainder. For $a<1/4$ the weight choice is independent of $c$ and the remainder constant stays bounded. For $a=1/4$ choose the diagonal thresholds so $n^{-\eta}$ still tends to zero.

### 4. A global KL lower bound and the subcapacity regime

Apply the individual decoding-region proof of (1) before grouping messages by weight. For each key at least three quarters of its decision regions have $P_0^n$ probability at most $4/M$. On every such word the same comparison with its true likelihood gives
$$\log M\le wD+z\sqrt{wV_B}+O(\log(w+2)).$$
This bound is independent of the blocklength. In particular, writing $m=\log M$, their weights are at least $m/D-O(\sqrt m)$ as $m\to\infty$. For any of these weights, the centered standardized warden likelihood threshold at $\log(MK)+d_m$ is bounded above by
$$O(1)+\frac{\log K+d_m}{\sqrt{wV_W}}.$$
Take $d_m=\sqrt m/\log m$. If $\log K$ falls below the asserted normalized constant by a fixed amount, this standardized threshold is at most $c\sqrt{\log m}$ with a fixed $0<c<1$, uniformly for those words. The tilted proof in §2 gives the lower tail estimate $m^{-c^2/2+o(1)}$ uniformly for all $w\ge m/D-O(\sqrt m)$. The union of all word-specific events has null probability at most $e^{-d_m}$ and alternative probability at least $m^{-c^2/2+o(1)}$. Binary relative entropy on the union gives divergence at least $m^{1/2-c^2/2+o(1)}$, which violates the fixed bound. If bounded keys allowed unbounded message counts, choose a sequence with $M\to\infty$ and apply this converse. For $\log M=L_0\sqrt n+O(n^{1/4})$ the normalization is asymptotic to $\sqrt{L_0V_W/(2D)}\,n^{1/4}\sqrt{\log n}$. For matching achievability repeat §3 at $w=\lfloor (L_0/D)\sqrt n\rfloor$, with constant positive KL slack. Equation (6) tends to zero for each $c>1/\sqrt 2$ in the $\sqrt{wV_W\log n}$ normalization. The same reliability and expurgation yield the stated throughput, and taking a diagonal sequence matches the lower coefficient.

## Verification

Checked the maximal-error requirement separately for each key, the unbounded-weight portion of the converse, the deterministic size-$\alpha$ test with added likelihood events, and the expected-law decomposition for KL. The claims use the same encoder and key model as the frozen statement. The frozen statement itself does not constrain key size. Its unlimited-key mathematical achievability is already established in [1] and [2], and remains unformalized here. The result uses nats, so converting key lengths to bits divides both sides by $\log 2$ with the variances as defined here.

## Dead ends and novelty check

A plain likelihood union suffices for a weak KL converse but loses the sharp constant, because it ignores the first-order shift's contribution to divergence. A global TV-to-KL continuity bound likewise loses a factor of order $n$ for codebook fluctuations. Equation (3) subtracts the first-order cost, and (6) controls the remaining divergence directly. For nonbinary channels with competing first-order optimal compositions, weights alone do not identify the relevant warden information spectrum. This proof treats equal divergence for one active input.

I checked the journal record and the author version of [3, Theorems 1–3 and 5], [4, Proposition 6 and Remark 2], [5], and [6, single-user capacity-key theorem]. Searches included “covert communication equal divergence second order key size,” “covert channel key moderate deviations,” and “binary covert communication minimum key fixed missed detection.” These sources give first-order key rates or second-order message rates with sufficient keys. Their first-order key coefficient vanishes in the equality regime, leaving the critical scales and constants obtained here.

## References

- [1] `2026-12-02-codex-open-quantum.md`, constant-weight missed-detection achievability.
- [2] `2026-12-03-codex-scheduled.md`, multiple active inputs and finite-key expurgation.
- [3] M. Tahmasbi and M. R. Bloch, “First- and second-order asymptotics in covert communication,” *IEEE Trans. Inf. Theory*, vol. 65, no. 4, pp. 2190–2212, 2019. [Journal record](https://doi.org/10.1109/TIT.2018.2878526), [author version](https://arxiv.org/abs/1703.01362v3).
- [4] Q. Zhang, L. Zhou, and X. Li, “Exact second-order asymptotics for covert communication over DMCs with variational distance constraints,” 2026. [Author version v2](https://arxiv.org/html/2609.24675v2).
- [5] M. R. Bloch, “Covert communication over noisy channels: A resolvability perspective,” *IEEE Trans. Inf. Theory*, vol. 62, no. 5, pp. 2334–2354, 2016. [Author version](https://arxiv.org/abs/1503.08778).
- [6] A. Bounhar, M. Sarkiss, and M. Wigger, “Capacity-key tradeoff in covert communication,” 2025. [Author version](https://michelewigger.github.io/Tradeoff_ITW2025.pdf).
