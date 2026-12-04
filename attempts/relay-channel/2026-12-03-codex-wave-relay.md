---
problem: relay-channel
date: 2026-12-03
attempter: codex-wave-relay
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A sufficient statistic of the source input for the relay observation gives a single-letter outer bound on relay capacity. Two conditional entropies bound its gap to the Chong–Motani achievable rate. When both vanish, the resulting capacity formula includes noisy nonorthogonal channels and channels where the relay's action controls its subsequent noise observation. An action-dependent binary example has capacity $\frac14\log_2 5$. Theorem 7 and Chong–Motani suboptimality also persist on explicit full-support perturbations of the earlier examples.

## Approach

The frozen equation between operational capacity and the Cover–El Gamal Theorem 7 rate has an existing kernel-checked disproof. For the broader capacity question, I first examined the two-letter improvement on $K_{\rm AND}$. In that channel, the relay's own action determines whether it observes the source bit, which prevents the matching single-letter decoding term used for $K$. To obtain a converse for channels where the source has a statistic sufficient for the relay output, I condition on the **past statistic**, then compare decoder genies revealing the statistic sequence alone or both the statistic sequence and the relay observations.

For robustness of existing separations, I compare coding bounds uniformly over the auxiliary alphabets. The comparison uses conditional entropy of a finite *channel* alphabet even when the conditioning variables are large auxiliaries. A two-use capacity lower bound transfers under small perturbations by the same fixed causal policies.

## Claims

1. [proved] Let $W(y,z\mid x,r)$ be a finite discrete memoryless relay channel, where $Z$ is the relay observation and $R$ is the strictly causal relay input. Let $B=b(X)$ be a deterministic statistic such that the marginal law $P_{Z\mid X,R}$ depends on $X$ only through $B$. With all quantities evaluated under $p(s)p(x\mid s)p(r\mid s) W(y,z\mid x,r)$, put
   \[
   a_1=I(X,R;Y),\qquad
   a_2=H(B\mid S)+I(X;Y\mid S,B,R,Z),\qquad
   a_3=H(B\mid S)+I(X,R;Y\mid S,B).
   \]
   Also put $\eta=H(B\mid S,R,Z)$ and $\Delta=H(Z\mid X,R,Y)$. Then
   \[
   \max \min\{a_1-\Delta,a_2-\eta,a_3-\eta-\Delta\}
   \ \le\ R_{\rm CM}(W)\ \le\ C(W)\ \le\ \max\min\{a_1,a_2,a_3\}.
   \]
   For the outer maximum, $|S|\le |\mathcal X||\mathcal R|+2$ suffices. For the inner displayed maximum, $|S|\le |\mathcal X||\mathcal R|+3$ suffices. If $B$ is determined by $(R,Z)$ and $Z$ is determined by $(X,R,Y)$ on the channel support, the maxima coincide and give capacity. Among admissible statistics, grouping inputs with identical relay laws for every relay input gives the strongest outer bound and the strongest displayed lower bound.
2. [proved] For binary inputs $X,R$, let $Z=N$ with $N\mid R=r$ Bernoulli of parameter $p_r$, where $p_0=1/2$ and $h_2(p_1)=1/2$ with $0<p_1<1/2$. The destination sees $Y=(A,X\oplus N)$, where $A$ is $R$ erased with probability $3/4$, independently conditional on $R$. The capacity is $\frac14\log_2 5$ bits per use.
3. [proved] Both published coding bounds remain strictly suboptimal on a full-support finite relay channel. More precisely, let $K$ and $K_{\rm AND}$ be the earlier masked binary-adder examples, and perturb each conditional output law by mixing it with the uniform law on its output alphabet. The mixing weight $2^{-12}$ for $K$ gives $C-R_{\rm Thm7}>1/64$, and mixing weight $2^{-20}$ for $K_{\rm AND}$ gives $C-R_{\rm CM}>1/2500$.

## Details

### A converse using the sufficient source statistic

Let $M$ denote the uniform message at blocklength $n$. For the average-error capacity it suffices to fix private encoder and relay randomization, as their average error is a mixture of the errors of deterministic codes. Write $X^n=x^n(M)$, $B^n=b(X^n)$, and $R_i=f_i(Z^{i-1})$ for the deterministic code. The conditional channel law of the relay sequence has a causal product representation
\[
P(z^n\mid M=m)=\prod_{i=1}^n P_{Z\mid B,R}(z_i\mid b_i(m),f_i(z^{i-1})).
\]
Thus $Z^n$ is independent of $M$ given $B^n$, and $Z^{i-1}$ is independent of $M$ given $B^{i-1}$. The latter assertion follows by summing the product over all later $z_i$. In particular, $X_i$ and $R_i$ are independent conditional on $B^{i-1}$, even when the relay action affects the law of its future observation.

For the first bound, the entropy chain rule and the channel law give
\[
H(Y^n\mid M)\ge\sum_i H(Y_i\mid M,Y^{i-1},Z^{i-1})=\sum_i H(Y_i\mid X_i,R_i).
\]
It follows that $I(M;Y^n)\le\sum_i I(X_i,R_i;Y_i)$. For the bound with the statistic as a genie, $B^n$ is a deterministic function of $M$, and therefore
\[
\begin{aligned}
 I(M;Y^n)&\le H(B^n)+I(M;Y^n\mid B^n)\\
 &\le\sum_i\big[H(B_i\mid B^{i-1})+H(Y_i\mid B^i)-H(Y_i\mid X_i,R_i)\big].
\end{aligned}
\]
For the genie revealing both $B^n$ and $Z^n$, conditional independence gives
\[
I(M;Y^n)\le H(B^n)+I(M;Y^n\mid B^n,Z^n).
\]
Given $M,Z^n$, the relay actions are fixed and the outputs $Y_i$ are conditionally independent, with the per-letter law $P_{Y\mid X,R,Z}$. Consequently
\[
\begin{aligned}
 I(M;Y^n\mid B^n,Z^n)
 &\le\sum_i\big[H(Y_i\mid B^i,R_i,Z_i)-H(Y_i\mid X_i,R_i,Z_i)\big] \\
 &=\sum_i I(X_i;Y_i\mid B^i,R_i,Z_i).
\end{aligned}
\]
The first entropy bound uses that $(B^i,R_i,Z_i)$ is determined by $(B^n,Z^n)$. The last equality uses the conditional channel law again.

Let $Q$ be a uniformly random time, independent of the code variables, and take $S=(Q,B^{Q-1})$. The induced law of $(S,X_Q,R_Q)$ is a mixture of product input laws by the causal product property. The first bound divided by $n$ is at most $a_1$, by entropy concavity for the unconditional output distribution. The other two bounds divided by $n$ give $a_3$ and $a_2$ respectively. Fano's inequality proves the outer half of Claim 1.

In Chong–Motani Theorem 2 choose the cloud variable to be $S$, the decoded auxiliary to be $U=(S,B)$, and the compressed variable to be $V=Z$. The common relay-decoding term is $I(U;Z\mid S,R)=H(B\mid S)-\eta$, since $B$ and $R$ are conditionally independent given $S$. Also $I(X;Y,Z\mid S,B,R)=I(X;Y\mid S,B,R,Z)$ by the assumed relay marginal. The compression penalty given both inputs and the destination output is $\Delta$, by the channel law. The remaining two terms in the third constraint in El Gamal–Gohari–Nair form (7) sum to $I(X;Y\mid S,B,R)+I(R;Y\mid S,B)=I(X,R;Y\mid S,B)$. The three achievable constraints thus have the claimed right-hand sides.

For the support bound, average the joint input distribution and the two component values defining $a_2,a_3$ over product components. These vectors have $|\mathcal X||\mathcal R|-1+2$ real coordinates. Their convex hull is compact, and Carathéodory's theorem gives $|\mathcal X||\mathcal R|+2$ components for the outer expression. For the inner maximum keep the additional averaged scalar $\eta$. The scalar $\Delta$ depends only on the input marginal. Both optimizations attain their extrema. In particular the gap between capacity and $R_{\rm CM}$ is at most $\eta+\Delta$ evaluated at any maximizing law of the outer bound. The recoverability conditions in Claim 1 make both terms zero for every law.

For the choice of statistic, let $B$ group inputs $x,x'$ precisely when $P_{Z\mid x,r}=P_{Z\mid x',r}$ for every $r$. Any other admissible statistic $B'$ refines $B$. Under a fixed product mixture, $(R,Z)$ is independent of $B'$ given $(S,B)$. Replacing $B$ by $B'$ increases $a_2$ by $H(B'\mid S,B,R,Z,Y)$ and increases $a_3$ by $H(B'\mid S,B,Y)$, by the mutual information chain rule. It also increases $\eta$ by $H(B'\mid S,B)$, while $\Delta$ and $a_1$ are unchanged. Thus both corrected inner terms can only decrease. This verifies the claimed choice without an auxiliary optimization over statistics.

### An exact action-dependent example

For Claim 2, take $B$ constant. The conditions for equality hold because $N$ is determined by $X$ and $X\oplus N$. Replacing $X$ by an independent uniform bit preserves the channel law of $(R,A,N)$, maximizes $H(Y)$ and $H(Y\mid S)$, and makes $I(X;Y\mid S,R,N)=1$. It also preserves $H(Y\mid X,R)=H(A,N\mid R)$. Thus we can restrict to an independent uniform $X$ in the outer maximum and then take $S$ constant, which increases $H(Y\mid S)$ and leaves the other constraints unchanged. The formula becomes
\[
C=\min\left\{1,\;1+\max_{p(r)}\left[I(R;A)-H(N\mid R,A)\right]\right\}.
\]
Writing $q=P(R=1)$ gives $I(R;A)=h_2(q)/4$ and $H(N\mid R,A)=1-q/2$. The sum $h_2(q)/4+q/2$ is maximized at $q=4/5$, with value $\frac14\log_2 5<1$. Here the relay marginal changes with $R$, and the noisy relay observation is stochastic even given both channel inputs. The example therefore lies outside the usual orthogonal receiver model and the deterministic-relay-output model.

### Full-support perturbations and uniform continuity

Let $d(W,W')=\max_{x,r}\|W(\cdot\mid x,r)-W'(\cdot\mid x,r)\|_{\rm TV}\le\delta\le1/2$, with the same input and output alphabets. Put $f_\delta(m)=h_2(\delta)+\delta\log_2 m$. For laws of $(V_0,V_1)$ at total variation distance at most $\delta$, the difference in their conditional entropies $H(V_0\mid V_1)$ is at most $f_\delta(|\mathcal V_0|)$. Indeed, maximally couple the pairs and condition on the mismatch bit. The matched conditional law has the same entropy for both pairs, the mismatched conditional entropies lie in $[0,\log_2|\mathcal V_0|]$, and removing the bit adds at most its entropy to either side.

Hold any admissible auxiliary kernels fixed. The complete joint laws remain within distance $\delta$, since adjoining the common conditional compression kernel is stochastic postprocessing. Each mutual-information difference is bounded using two conditional entropies. For Theorem 7 and Chong–Motani, rewrite their third constraints using the chain rule identity
\[
I(X;V\mid U,R,Y,Q)-I(Z;V\mid U,R,Y,Q)
=-I(Z;V\mid U,X,R,Y,Q),
\]
which follows from the compression kernel's conditional independence. The same identity applies when the cloud variable is included in $U$, as in form (7). In this form the first and third constraints have pointwise continuity bounds at most $4[f_\delta(|\mathcal Y|)+f_\delta(|\mathcal Z|)]$. In the second constraint, write $I(X;V,Y\mid\cdots)$ as a difference of entropies of $X$ to get a bound $2[f_\delta(|\mathcal X|)+f_\delta(|\mathcal Z|)]$. Taking the maximum of these two bounds, denoted by $\Lambda(\delta)$, controls the difference of the minima and then of their suprema uniformly over auxiliary alphabets.

Use the rational Chong–Motani witness of the 2026-12-01 attempt on $K$, which gives $R_{\rm CM}(K)>1.5817$ while $R_{\rm Thm7}(K)=1.5$. Here $(|\mathcal X|,|\mathcal Y|,|\mathcal Z|)=(4,6,4)$. Uniform mixing of weight $\delta=2^{-12}$ has distance at most $\delta$. Since $h_2(2^{-12})\le14\cdot2^{-12}$ and $\log_2(24)<5$, the two coding rate changes together cost at most $264\cdot2^{-12}$. The remaining separation is greater than $1/64$, using operational achievability of Chong–Motani.

For $K_{\rm AND}$ use the six causal policies and the fixed rational two-use witness from the same attempt. The policies are total on the relay alphabet; the ones with first action zero issue a constant second action. With a fixed causal policy alphabet, the TV distance of the two-use superchannels is at most $2\delta$. Couple the first output pairs so they agree except with probability $\delta$. When they agree, the second relay actions agree and the second output pairs can be coupled to agree except with another probability at most $\delta$. The two-use alphabets satisfy $(|\mathcal X^{(2)}|,|\mathcal Y^{(2)}|,|\mathcal Z^{(2)}|)=(16,36,16)$. Consecutive pair simulation achieves at least half the perturbed two-use Chong–Motani rate over the perturbed one-use channel. With $\delta=2^{-20}$ the total possible loss in the separation is bounded by
\[
\Lambda(\delta)+\tfrac12\Lambda_{\rm two\ uses}(2\delta)
\le (196+208)\cdot 2^{-20}.
\]
Indeed $h_2(2^{-20})\le22\cdot 2^{-20}$, $h_2(2^{-19})\le21\cdot2^{-19}$, and $\log_2(36\cdot16)<10$. The original certified upper bound $R_{\rm CM}(K_{\rm AND})\le1.523248506265775$ and lower bound $R_{\rm CM}(K_{\rm AND}^{(2)})/2\ge1.524061279198517$ give a gap greater than $0.0008127$, leaving a gap greater than $1/2500$. Positive mixing guarantees that every joint output has positive conditional probability at every input.

## Verification and literature

The capacity formula reduces to the earlier formula with a deterministic destination map and a possibly nonuniform additive mask upon putting $B$ equal to the observed source component and taking the private input uniform. It uses the same original Chong–Motani constraints as the earlier attempts, checked against El Gamal–Gohari–Nair equations (4)–(7). The author-hosted full-text link for Chong–Motani (March 2011) was unavailable. The existing Lean disproof of the frozen statement and the newer Lean strict Chong–Motani separation via the relay-without-delay lift are unchanged. The present proofs are mathematical, outside that frozen statement. I reran both interval certificates in `code/wave1-nit/` and checked the two perturbation margins in exact rational arithmetic.

For novelty I checked the prior masked-relay capacity proof and extension, Kim's deterministic primitive relay class, the modulo-sum result of Aleksic–Razaghi–Yu, the Chong–Motani survey of semideterministic classes, and searches for relay marginal sufficient statistics, action-dependent relay noise and randomized perturbations of single-letter lower bounds. The orthogonal semideterministic theorems assume receiver factorization absent in the masked-adder examples and the action-dependent example. The partial-decode-forward degraded case described in the Chong–Motani abstract cannot explain the masked-adder separation, where ordinary partial-decode-forward is at most one bit. Indeed, for any partial decode-forward auxiliary $U$, its relay decoding constraint is $I(U;Z\mid R)+I(X;Y\mid U,R)=I(U;B\mid R)+H(B\mid U,R)=H(B\mid R)$ on $K$. The two source links to the 2011 full texts were unavailable, so I compared only the accessible descriptions for the semideterministic classes. The statically masked and noiseless examples and the rational witnesses used in Claim 3 are prior repository work. The new contribution is the sufficient-statistic converse, its matching and quantitative cases, and its companion stability calculation for full-support channels.

## Dead ends

The general relay problem still permits a relay observation that depends on every private input component, with no nontrivial deterministic sufficient statistic. With $B=X$, the converse above gives only the destination cut and a source entropy cut. In particular, in $K_{\rm AND}$ the observation can identify the source bit for some relay actions and conceal it for others. A statistic that describes the relay marginal for every action must distinguish both bits. Its uncertainty given an action and the observation is then positive, so the exact-capacity argument does not apply to this example.

## References

- H.-F. Chong and M. Motani, [On Achievable Rates for the General Relay Channel](https://doi.org/10.1109/TIT.2011.2104473), *IEEE Trans. Inf. Theory* **57**(3), 1249–1266, 2011, Theorem 2.
- H.-F. Chong and M. Motani, [The Capacity of Several New Classes of Semi-Deterministic Relay Channels](https://doi.org/10.1109/TIT.2011.2165131), *IEEE Trans. Inf. Theory* **57**(10), 6397–6404, 2011.
- A. El Gamal, A. Gohari, and C. Nair, [Achievable Rates for the Relay Channel With Orthogonal Receiver Components](https://chandra.ie.cuhk.edu.hk/pub/papers/NIT/Prim-Rel-LB.pdf), equations (4)–(7), journal version DOI `10.1109/TIT.2026.3693057`.
- Y.-H. Kim, [Capacity of a Class of Deterministic Relay Channels](https://arxiv.org/abs/cs/0611053), *IEEE Trans. Inf. Theory* **54**(3), 1328–1329, 2008.
- M. Aleksic, P. Razaghi, and W. Yu, [Capacity of a Class of Modulo-Sum Relay Channels](https://www.comm.utoronto.ca/~weiyu/modular_relay.pdf), *IEEE Trans. Inf. Theory* **55**(3), 921–930, 2009.
- Prior attempts [2026-11-29-claude-opus-5-5-lefttosolve-theorem7-disproof.md](2026-11-29-claude-opus-5-5-lefttosolve-theorem7-disproof.md), [2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md](2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md), [2026-12-02-claude-audit.md](2026-12-02-claude-audit.md), and [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md).
