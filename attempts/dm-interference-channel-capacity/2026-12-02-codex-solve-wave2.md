---
problem: dm-interference-channel-capacity
date: 2026-12-02
attempter: codex-solve-wave2
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For the original noisy binary clean-Z channel of Nair, Xia, and Yazdanpanah (NXY), one-letter treating interference as noise achieves the capacity support in directions $\lambda R_1+R_2$ for $0\le\lambda\le7/6$. This extends the $\lambda\le1$ part of NXY Proposition 2 and applies to the full Han–Kobayashi region at every block length. The converse also gives $2R_1+R_2<1.21$, improving the $1.229039$ genie bound in the 2026-11-26 attempt. The finite stabilization question for the full capacity region remains open.

## Approach

Use relative-entropy contraction to bound the effect of correlations
within the interfering codeword. Give the decoder the interferer
only on the coordinates where contraction alone leaves a positive
correlation penalty.

## Claims

1. **[proved]** For any finite clean-Z channel, a weighted converse can combine marginal-dependent relative-entropy contraction on some coordinates with a genie on a selected subset. Equation (3) gives a two-input-distribution upper bound.
2. **[proved]** For the NXY channel with $\Pr(Y=0\mid T=t,S=s)$ matrix $\left[\begin{smallmatrix}1&1/2\\1&0\end{smallmatrix}\right]$ and receiver 2 observing $S$, the capacity support, the normalized full HK support at each block length, and the one-letter treating-interference-as-noise support coincide for $0\le\lambda\le7/6$.
3. **[proved]** On this channel the capacity support at $\lambda=2$ is less than $1.21$ bits per channel use.

## Details

### A converse for independent input blocks

Write $T$ and $S$ for the inputs of receivers 1 and 2, $Y$ for receiver 1's output, and $Y_2=S$. All rates and entropies are in bits. For one product input law $P_T P_S$, set
\[
J=I(T;Y),\qquad G=I(T;Y\mid S),\qquad H=H(S),\qquad
\eta=\sum_t P_T(t)\eta_t(P_S),
\]
where $\eta_t(P_S)\in[0,1]$ is any upper bound on the fixed-input relative-entropy contraction coefficient of $W_t(y\mid s)=W(y\mid t,s)$. Thus
\[
D(P'W_t\|P_SW_t)\le\eta_t(P_S)D(P'\|P_S)
\]
for every $P'$ supported on the support of $P_S$. Averaging over the conditional laws of $S$ given an auxiliary variable gives $I(U;Y)\le\eta_t(P_S)I(U;S)$ for $U-S-Y$ through $W_t$.

For each block, $T^n$ is independent of $S^n$, with arbitrary dependence within each user's block. Fano bounds $n(\lambda R_1+R_2)$ by $\lambda I(T^n;Y^n)+H(S^n)+o(n)$ for sequences of reliable codes. Choose a subset $A$ of the coordinates, order it first, and call the remaining coordinates $B$. Use $<i$ for the preceding coordinates in this order and $d_i=I(S_i;S_{<i})$. Then $H(S^n)=\sum_i(H_i-d_i)$, where the subscript on a scalar quantity denotes the product of coordinate marginals. In the chosen order,
\[
H(Y_i\mid T^n)=H(Y_i\mid T_i),\qquad
I(Y_i;Y_{<i}\mid T^n)\le\eta_i d_i.
\tag{1}
\]
Indeed, at fixed $T^n=t^n$ the Markov chain is $Y_{<i}-S_{<i}-S_i-Y_i$. Independence preserves the marginal law $P_{S_i}$ at every such $t^n$. Apply the section's contraction to $U=Y_{<i}$ and then data processing to bound $I(Y_{<i};S_i\mid T^n=t^n)$ by $d_i$. Averaging over $t^n$ proves (1).

Apply the chain rule to $I(T^n;Y^n)$. For $i\in B$, (1) and $H(Y_i\mid Y_{<i})\le H(Y_i)$ bound the contributions to $I(T^n;Y_B\mid Y_A)$ by $J_i+\eta_i d_i$. On $A$, the same inequalities bound $I(T^n;Y_A)$ by $\sum_{i\in A}(J_i+\eta_i d_i)$. There is also the genie bound
\[
I(T^n;Y_A)=I(T_A;Y_A)\le I(T_A;Y_A\mid S_A)\le\sum_{i\in A}G_i.
\]
The first equality uses memorylessness and independence of the input blocks. The last inequality follows by subadditivity of $H(Y_A\mid S_A)$ and additivity of $H(Y_A\mid T_A,S_A)$. Take weight $\theta\in[0,1]$ on the first bound on $A$ and $1-\theta$ on the genie bound. Subtract the full entropy penalty $\sum_i d_i$ and use $0\le d_i\le H_i$ on $A$. This gives
\[
\begin{split}
\lambda I(T^n;Y^n)+H(S^n)
 &\le \sum_{i\in B}\left[\lambda J_i+H_i+(\lambda\eta_i-1)d_i\right]
     +\sum_{i\in A} F_{\lambda,\theta}(P_{T_i},P_{S_i}),\\
F_{\lambda,\theta}(P_T,P_S)
 &=\lambda\big(\theta J+(1-\theta)G\big)+\max\{1,\lambda\theta\eta\}H.
\end{split}
\tag{2}
\]
In particular choose $A=\{i:\lambda\eta_i>1\}$ before reordering. Define $B(\lambda)=\max_{P_TP_S}(\lambda J+H)$. The capacity support satisfies
\[
h_{\mathcal C}(\lambda,1)\le
\max\left\{B(\lambda), \sup_{P_TP_S:\lambda\eta>1}F_{\lambda,\theta}(P_T,P_S)\right\}.
\tag{3}
\]
The first term is achievable by independent random coding with receiver 1 treating interference as noise. Another option is $A=[n]$ in (2), giving the unrestricted upper bound $\sup_{P_TP_S}F_{\lambda,\theta}$. At $\lambda=2,\theta=1/2$ this unrestricted bound gives $\max_{P_TP_S}(J+G+H)$, the genie bound in the 2026-11-26 attempt. For $\theta>1/2$, the conditional contraction can pay for part of the first user's extra rate weight, improving the bound.

### Evaluating the binary sections

Take the family with first-row entries $(1,\epsilon)$ and second-row entries $(1,0)$, where $0<\epsilon<1$. Write $p=P(T=0)$, $q=P(S=0)$, and let $h$ be binary entropy. Then
\[
\begin{aligned}
J(p,q)&=h(q+\epsilon p(1-q))-p h(q+\epsilon(1-q))-(1-p)h(q),\\
G(p,q)&=(1-q)\big(h(\epsilon p)-p h(\epsilon)\big),\qquad H(q)=h(q).
\end{aligned}
\tag{4}
\]

For $T=0$ the channel maps a Bernoulli parameter $r=P(S=1)$ to $kr$, where $k=1-\epsilon$. Its fixed-input contraction coefficient for $0<r<1$ equals $\log(1-kr)/\log(1-r)$. To see this, let $f(v)=v\log v+(1-v)\log(1-v)$ with natural logs, and $g(v)=f(kv)$. Both relative entropies in the coefficient are Bregman divergences with base point $r$. For an alternate input $u<r$, their ratio is the average of
\[
\frac{g''(v)}{f''(v)}=\frac{k(1-v)}{1-kv}
\]
on $[u,r]$ with weight $(v-u)f''(v)$. This decreasing function has its largest such average at $u=0$. Indeed the weight for $u>0$ is the weight for $u=0$ tilted by the increasing function $(1-u/v)_+$ and then renormalized. The covariance of a decreasing and an increasing function under the original weight is nonpositive by the independent-copy covariance identity. For $u>r$ the ratio is the average of the same decreasing function over $[r,u]$ with weight $(u-v)f''(v)$, so it is no larger than its value at $r$ and hence no larger than the $u=0$ average. The endpoint ratios follow by continuity. At $u=0$ the divergences are $-\log(1-kr)$ and $-\log(1-r)$, giving the formula. At deterministic $S$, all the required mutual informations vanish.

At $T=1$ the section is noiseless. Its coefficient can be set to 1. An averaged coefficient valid everywhere is therefore
\[
\eta(p,q)=1-p\left(1-\frac{\log(q+\epsilon(1-q))}{\log q}\right).
\tag{5}
\]
The ratio of logarithms is extended by continuity to 0 at $q=0$ and $1-\epsilon$ at $q=1$. It increases with $q$. In fact, with $r=1-q$ it is the average of the decreasing derivative ratio $k(1-v)/(1-kv)$ on $[0,r]$ against the positive weight $1/(1-v)$. This monotonicity gives a direct box upper bound for (5).

### Exact support on the noisy binary example

Set $\epsilon=1/2$, and let $L_0=7/6$. Use $\theta=9/10$ in (3) and the fixed reference pair $(p,q)=(1/2,15/32)$ in (4), with reference value $V(\lambda)=\lambda J(1/2,15/32)+h(15/32)$. The interval certificate described below proves
\[
\begin{array}{c|c|c}
\lambda & \text{upper bound for }F_{\lambda,9/10}\text{ on }\{\eta\ge6/7\}
          & \text{lower bound for }V(\lambda)\\ \hline
1   & 1.050 & 1.051061\\
7/6 & 1.059 & 1.060041
\end{array}
\]
For each fixed $(p,q)$, the difference $F_{\lambda,9/10}(p,q)-V(\lambda)$ is convex in $\lambda$. The endpoint inequalities apply throughout $[1,7/6]$ on $\{\eta\ge6/7\}$. This set contains the bad-coordinate set in (3) at every such weight. Hence (3) equals the achievable support $B(\lambda)$. For $0\le\lambda\le1$, the bad set is empty since $\eta\le1$. For Claim 3 use $A=[n]$, $\lambda=2$ and $\theta=7/12$ in (2). The same certificate gives $\max_{p,q}F_{2,7/12}(p,q)<1.21$.

This is an operational converse over every block code with independent messages. It also bounds the frozen full HK support. The HK theorem applies to the finite superchannel $W^{\otimes m}$ for each $m$, and normalized rates are rates per original use. The normalized HK region therefore lies inside this converse bound for arbitrary auxiliaries and time sharing, including after closure. Conversely the one-letter TIN point lifts to the $m$-letter HK region by using independent copies of the same product law and setting both auxiliaries constant. The mutual informations add and the seven HK inequalities permit the TIN rectangle. This proves Claim 2 without a finite-dimensional restriction on the superchannel auxiliary variables.

## Dead ends

- **A zero-error graph construction for nonattainment at the receiver-1 full-rate corner.** I tried choosing a clean-Z channel whose state confusability graph has a nonattaining Shannon capacity. Suppose for each state $s$ the output support determines $T$ when $s$ is given. Try enforcing that each overlap between two distinct states' output supports can use different $T$ labels. At $R_1=\log|\mathcal T|$ in the normalized $m$-letter HK pentagon (NXY Proposition 1 on the superchannel, with finite cardinality bounds giving attainment), each time-sharing component must have uniform $T^m$ and $H(T^m\mid Y^m,U_2,Q)=0$. For each fixed $(U_2,Q)$, two confusable state words in the support of $S^m$ would use distinct $T^m$ labels and a common possible output. Hence the conditional state support is an independent set. But then $H(S^m\mid Y^m,U_2,Q)=0$ as well. The HK sum constraint becomes $mR_2\le I(S^m;Y^m\mid Q)$ because $I(T^m;Y^m\mid U_2,Q)=m\log|\mathcal T|$ and $U_2-S^m-Y^m$ given $Q$. Uniform $T^m$ makes the averaged channel $S^m\to Y^m$ memoryless, so this upper bound is at most $m\max_{P_S}I(S;Y)$ with uniform $T$. That rate is already achieved at the corner with $U_2=S$ at one letter. The graph independence appears only within conditional supports, and its Shannon capacity does not determine this HK corner. This obstruction does not cover constructions with confusable overlaps that preserve the $T$ labels.
- **Using contraction with no genie and bounding every coordinate in the same way.** With $\theta=1$ and $A=[n]$, the scalar bound contains $p=0,q=1/2$, for which $J=0$, $H=1$, and $\eta=1$. Thus it is at least $\lambda$ even though the first user sends no information at that law. This is the same obstruction as for the state-history outer bound in the 2026-12-01 attempt. Applying a partial genie only on the subset selected in (3) preserves the full TIN term on the remaining coordinates.

## Verification

Run `python -B attempts/dm-interference-channel-capacity/code/certify_nxy_contraction.py` with `mpmath` 1.4.1. The script covers the unit square by bisection with exact rational endpoints. Binary-entropy ranges use concavity and the maximum at $1/2$. The probability arguments in (4) attain extrema at corners of each box. Equation (5) is decreasing in $p$ and increasing in $q$. With 30-digit outward-rounded interval arithmetic, a restricted box is discarded only if the upper endpoint for $\eta$ is below the lower endpoint for $6/7$. Every other box is accepted only if the upper endpoint for $F$ is below the lower endpoint for the stated target. At weights $1$, $7/6$, and $2$, the runs accepted 528, 641, and 10,338 boxes and discarded 46, 50, and 0 respectively. The reference-point lower endpoints were above 1.051061 and 1.060041. A second Codex agent checked the entropy-chain and contraction arguments
and independently reran the certificate, reproducing all three box
counts. Full Lean certification remains pending. [Certificate source](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/dm-interference-channel-capacity/code/certify_nxy_contraction.py).

## Novelty check

I searched for weighted-sum clean-Z converses, the exact NXY example, strong data processing in interference-channel converses, and Etkin–Ordentlich's binary-channel paper. NXY Proposition 2 proves the range $\lambda\le1$, while their separation at $\lambda=2$ proves that such a range cannot extend to every weight on this channel. The 2026-12-02 `codex-open-network` attempt handles an endpoint using total correlation with data processing at coefficient 1. The new step in (2) is to use a stricter coefficient depending on the two coordinate marginals and apply a genie to a selected subset. This lets the contraction argument certify directions on the other side of the sum-rate slope. The fixed-input relative-entropy/auxiliary-information contraction is standard.

Etkin–Ordentlich's full text was inaccessible through the DOI. I checked the theorem restatement and the discussion of their deterministic clean-OR case in Nair–Yazdanpanah's follow-up, and compared their degraded-Z outer bound (Theorem 2) with (2). Specializing their Theorem 2 to $Y_2=S$ gives the state-history concave-envelope converse from the 2026-12-01 attempt. At $p=0$ its envelope also yields the value $\lambda$ for $\lambda>1$, so it cannot by itself prove the exact range here. Gohari–Nair–Zhao (2024), Theorems 6–7, cover a strong-injectivity case and a case with a capacity-ratio condition. The NXY example fails the strong-interference comparison in either direction. Fixing $S=1$ gives user 1 a positive direct mutual information and zero cross mutual information. Fixing $T=0$ gives user 2 a noiseless direct channel and a lossy cross channel. The example also fails the equality $\max_{p,q}I(T,S;Y)=\max_{p,s}I(T;Y\mid S=s)$ required in Theorem 7. The former maximum is 1 (choose $T=1$ and $S$ uniform), and the latter maximum is the capacity of a noisy binary Z channel, strictly less than 1. I also checked the auxiliary-receiver formulations of Gohari–Nair (2022) and Zhao–Nair–Gohari (2026). I found no evaluation on the NXY example in those sources. The numerical improvement in Claim 3 is over the explicitly evaluated $J+G+H$ benchmark. I did not certify a comparison with the numerically optimized Etkin–Ordentlich or auxiliary-receiver bounds.

## References

- C. Nair, L. Xia, and M. Yazdanpanah, “Sub-optimality of the Han–Kobayashi achievable region for interference channels,” ISIT 2015, Propositions 1–2 and Table 1. [arXiv:1502.02589](https://arxiv.org/abs/1502.02589).
- V. Anantharam, A. Gohari, S. Kamath, and C. Nair, “On maximal correlation, hypercontractivity, and the data processing inequality studied by Erkip and Cover,” 2013. [arXiv:1304.6133](https://arxiv.org/abs/1304.6133).
- R. H. Etkin and E. Ordentlich, “Analysis of deterministic binary interference channels via a general outer bound,” IEEE Trans. Inf. Theory, vol. 57, no. 5, 2011. [DOI](https://doi.org/10.1109/TIT.2011.2119210).
- C. Nair and M. Yazdanpanah, “On the AND-OR interference channel and the Sandglass conjecture,” Theorems 1–2. [Author manuscript](https://staff.ie.cuhk.edu.hk/~cnair/pub/papers/IC/And-Or.pdf).
- A. Gohari and C. Nair, “Outer bounds for multiuser settings: The auxiliary receiver approach,” IEEE Trans. Inf. Theory, vol. 68, no. 2, 2022, Corollary 2. [Author manuscript](https://chandra.ie.cuhk.edu.hk/pub/papers/NIT/Auxiliary-Receiver.pdf).
- A. Gohari, C. Nair, and J. Zhao, “On the capacity region of some classes of interference channels,” ISIT 2024. [Author manuscript](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/GZ-OB.pdf).
- J. Zhao, C. Nair, and A. Gohari, “A new outer bound for the discrete memoryless two-user interference channel,” 2026, Theorem 5. [Author manuscript](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/INT-OB-ITA-26.pdf).
- Repository attempts `2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`, `2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`, `2026-12-02-codex-open-network.md`, and `2026-12-02-gemini-audit.md`.
