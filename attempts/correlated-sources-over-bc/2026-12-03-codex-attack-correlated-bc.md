---
problem: correlated-sources-over-bc
date: 2026-12-03
attempter: codex-attack-correlated-bc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a broadcast channel with a common observation and two private branches, decoding the common codeword can reveal a channel state that improves both private branches. I give upper and lower Gray–Wyner bounds with a common rate and two private rates, and characterize exactly when the two private-rate calculations coincide. This gives a computable optimal ratio for arbitrary correlated sources on a class of channels with dependent noise. Giving both receivers a function of the state strengthens the converse and gives a second exact regime. A rational noisy channel with one noiseless receiver permits ratio 1, whereas Gray–Wyner separation followed by an arbitrary broadcast channel code achieves at most $977/1026$. A separate continuity bound for general broadcast channels also holds when a marginal channel loses all capacity.

## Approach

I tried to turn the existing finite-code and strong-converse certificates into two-sided approximations by coupling two broadcast channels with nearby marginals. This controls error in the channel law but supplies no effective rate of convergence in the code length. For a structured channel, I instead use the entire common output as the common source description in the converse. In the forward direction, either receiver can recover the state after decoding that output's common codeword.

## Claims

Write $S=(S_1,S_2)$ for a finite source pair with $H(S)>0$, and use bits throughout. Define the Gray–Wyner ratio
$$
G(P;c_0,c_1,c_2)
=\sup\{r\ge0:\exists A,\ rI(S;A)\le c_0,\ rH(S_i|A)\le c_i\ (i=1,2)\}.
$$
It suffices to use $|\mathcal A|\le|\operatorname{supp}P|+3$.

The structured broadcast channel has input $(X_0,X_1,X_2)$ on a full product alphabet and receiver $i$'s output is $(C,Y_i)$. Its finite state $Z$ is independent of the input and i.i.d. across uses. The common output $C=f(X_0,Z)$ determines $Z$ given $X_0$, and $C$ alone determines a public state $Q=q(Z)$. The private marginal conditional on all inputs and the state is $V_i(y_i|x_i,z)$. The model permits arbitrary joint coupling of the two private outputs with these marginals. Define
$$
c_0=\max_{p_0} I(X_0;C),\qquad
l_i=\max_{p_i} I(X_i;Y_i|Z),\qquad
u_i=\max_{p_i} I(X_i,Z;Y_i|Q),
$$
where in both private optimizations $X_i\sim p_i$ is independent of $Z$.

1. **[proved]** For every source law on this channel,
   $$
   G(P;c_0,l_1,l_2)\ \le\ \rho^*(P,W)\ \le\ G(P;c_0,u_1,u_2).
   \tag{1}
   $$
   Both bounds are uniformly computable from rational data specifying the structured model.
2. **[proved]** For each branch, $l_i=u_i$ if and only if some maximizing input for $l_i$ induces a $Y_i$ distribution given $Z=z$ that depends on $z$ only through $q(z)$, on the support of $Z$. Thus (1) is exact whenever both branches meet this condition. It includes distinct additive noise channels sharing noise with the common channel, with arbitrary finite source correlation. There is a rational binary example in which replacing the branch noises by independent noises with the same individual marginals strictly reduces $\rho^*$, even for a fully supported correlated binary source with uniform marginals.
3. **[proved]** For arbitrary broadcast channels $W,\widetilde W$ on the same input and receiver output alphabets, let $\delta_i=\max_x\|W_i(\cdot|x)-\widetilde W_i(\cdot|x)\|_{\rm TV}$, $b_i=|\mathcal Y_i|$, and
   $$
   F_b(\delta)=h_2(\theta)+\theta\log_2(b-1),\qquad
   \theta=\min(\delta,1-1/b),\quad F_1=0 .
   $$
   Their optimal ratios satisfy
   $$
   |\rho^*(P,W)-\rho^*(P,\widetilde W)|
   \le\sum_{i:H(S_i)>0}\frac{F_{b_i}(\delta_i)}{H(S_i)}.
   \tag{2}
   $$
   This comparison uses only the receiver marginal kernels, and includes zero marginal capacities.

4. **[proved]** Giving both receivers any partition label $R$ of the channel state that refines $Q$ gives the upper bound (3) below. If the receivers can each recover all of $Z$ from their own observations, the optimal ratio is $G(P;\max_{p_0} I(X_0;C|Z),l_1,l_2)$. This formula can be exact even when both private inequalities in (1) have a gap.
5. **[proved]** There is a rational, noisy broadcast channel with independent erasure noise on an orthogonal private branch and a fully supported correlated binary source for which the exact joint ratio is 1. Informational separation, defined as Gray–Wyner source coding followed by optimal common-and-private channel coding, has ratio at most $977/1026$ for this instance. Equation (6) gives a bound for the corresponding binary family.

## Details

### 1. Common-output converse and state-aware coding

Take a sequence of reliable codes with $k=\lfloor\rho n\rfloor$ for a positive transmissible $\rho$. The encoder maps $S^k$ deterministically to the channel inputs and there is no feedback. Memorylessness gives $I(S^k;C^n)\le\sum_t I(X_{0t};C_t)\le nc_0$. Since the source fixes the input and $(X_0,C)$ determines $Z$, conditioning on $(S^k,C^n)$ fixes every state. Thus
$$
H(Y_i^n|S^k,C^n)=\sum_{t=1}^n H(Y_{it}|X_{it},Z_t),
\qquad
H(Y_i^n|C^n)\le\sum_{t=1}^n H(Y_{it}|Q_t).
$$
In the first equality the private marginal factors across channel uses once the inputs and the states are given, and conditioning on the common output supplies no further restrictions because it is determined by those inputs and states. Each $X_{it}$ is independent of $Z_t$. Subtracting gives $I(S^k;Y_i^n|C^n)\le nu_i$. Each receiver obtains $S_i^k$ from $(C^n,Y_i^n)$ with vanishing block error, so by Fano
$$
H(S_i^k|C^n)\le I(S_i^k;Y_i^n|C^n)+o(n)\le nu_i+o(n).
$$
Let $J$ be uniform on $\{1,\ldots,k\}$ and independent of the experiment, and set $A=(J,C^n,S^{J-1})$. Since the source is i.i.d., $I(S_J;A)=k^{-1}I(S^k;C^n)$, while $H(S_{iJ}|A)\le k^{-1}H(S_i^k|C^n)$. Thus the three bounds use one common auxiliary. Apply Carathéodory's theorem to the posterior laws $P(S_J|A)$, preserving $|\operatorname{supp}P|-1$ source probabilities and the three conditional entropies $H(S_J|A)$ and $H(S_{iJ}|A)$. This bounds the alphabet by $|\operatorname{supp}P|+3$ and lets compactness remove the Fano terms, proving the upper bound in (1).

For the lower bound, choose $r<G(P;c_0,l_1,l_2)$ and an auxiliary whose nonzero required rates are strictly below the respective pipe capacities per channel use. Encode the source by Gray–Wyner compression. Send the common index on $X_0^n$ using point-to-point codes for the common channel at a rate strictly below $c_0$. Each receiver decodes this index from $C^n$. Using the same common codebook, it recovers $X_0^n$ and hence $Z^n$. Send the private index on $X_i^n$ using an ordinary point-to-point code for the marginal channel $x_i\mapsto (Z,Y_i)$. Its capacity is $l_i$, since $P_Z$ does not depend on $x_i$. Each such code can have vanishing maximal error, which permits any distribution of the Gray–Wyner indices coming from the source. The probability of error is bounded by the probability of common-index error plus the private-index error probabilities evaluated with the true state. The private decoders do not need any independence conditional on common-index success.

If a private capacity is zero, feasibility requires $H(S_i|A)=0$, and this component is determined coordinatewise by the common description. The usual Gray–Wyner joint typicality cover can restrict to allowed joint symbols, so such a component requires no private index. If $c_0=0$, then $I(S;A)=0$, and a constant auxiliary preserves both private rates. In that case use a predetermined common input word known to both receivers, which makes state recovery possible. Zero-load private branches can also use fixed inputs. With the positive-rate slacks, ordinary source and channel codes apply to every sufficiently large $n$ and $k=\lfloor rn\rfloor$. This proves (1) under the frozen quantifier.

To compute the bounds, all the channel capacity quantities are maxima of continuous entropy expressions over finite simplices. The entropy continuity bound provides an effective grid modulus, and entropy itself can be evaluated to any rational precision. Exact rational row comparisons detect a zero common capacity. For $l_i=0$ the test is that the private kernel has identical rows in each state of positive mass. For $u_i=0$, the test is that all rows of all states in a positive-mass public stratum coincide within each such stratum. The latter equivalence follows by testing $I(X_i,Z;Y_i|Q)$ under a full-support $p_i$. Impose a constant $A$ if the common capacity is zero. For each zero private capacity, enumerate assignments of a reconstruction symbol to each $A$ value and restrict each row of $P_{A|S}$ to the auxiliary values with the assigned reconstruction matching that source letter. These are finitely many products of simplices. An empty feasible domain gives ratio zero, including the case of all capacities zero and $H(S)>0$. Otherwise minimize the maximum of load divided by capacity over the positive-capacity pipes. The minimum is positive because $H(S)\le I(S;A)+\sum_i H(S_i|A)$. Its reciprocal is $G$. The same grid procedure computes this minimum, including on prescribed exact faces, and hence compares the ratio to a rational threshold with the frozen promise gap.

### 2. Exactness condition and a strict effect of noise dependence

Suppress the branch subscript. Since $Q$ is determined by $Z$,
$$
I(X,Z;Y|Q)=I(X;Y|Z)+I(Z;Y|Q).
$$
If $l=u$, then every maximizing input for $l$ must give $I(Z;Y|Q)=0$, which proves necessity.

For sufficiency, let $p^*$ maximize $I(X;Y|Z)$ and let $R_z$ be its output mixture in state $z$. A capacity-achieving output distribution $R$ for a finite DMC $D$ obeys $D_{\rm KL}(D(\cdot|x)\|R)\le\operatorname{cap}(D)$ for every input. To see this, perturb a maximizing input toward the point mass at $x$. The right derivative of the mutual information is this divergence minus the maximum, with derivative $+\infty$ if the row charges an output outside the mixture support. Maximality forces the derivative to be nonpositive. Use this fact on the finite DMC $x\mapsto (Z,Y)$, whose maximizing output law is $P_Z(z)R_z(y)$. It gives
$$
\sum_zP_Z(z)D_{\rm KL}(V(\cdot|x,z)\|R_z)\le l
\quad\text{for each }x .
$$
If $R_z=R_{q(z)}$ on the support, then for any $p$ the left side averaged over $p$ is
$$
I(X,Z;Y|Q)+\sum_q P_Q(q)D_{\rm KL}(P_{Y|Q=q}\|R_q).
$$
Nonnegativity of the second term gives $u\le l$, as required. For additive private branches on finite groups, a uniform input makes each conditional output uniform and maximizes $I(X;Y|Z)$. This applies with arbitrary dependence of the additive private noises on the common state.

For the strict example take binary input and output alphabets, $P(Z=1)=1/4$, $C=X_0\oplus Z$, and $Y_i=X_i\oplus E_i$. Given $Z=0$, take both $E_i=0$. Given $Z=1$, take $E_i$ independently fair. Set $Q$ constant. The private conditional capacities are $l_i=u_i=3/4$, and $c_0=1-h_2(1/4)>0$. Now take the same marginal laws of $Z,E_1,E_2$, and draw all three noises independently. The new exact private pipe rates are $1-h_2(1/8)$, and the common rate stays $c_0$. For any fully supported correlated binary source with both marginals uniform, the first channel achieves ratio at least $3/4$ by using a constant auxiliary in (1). On the second channel any feasible $r$ satisfies $r\le c_0+1-h_2(1/8)<3/4$, since $H(S_i)\le I(S;A)+H(S_i|A)$ and $H(S_i)=1$. The strict entropy comparison follows from $h_2(1/4)>3/4$ and $h_2(1/8)>1/2$, equivalent respectively to $3^3<2^5$ and $7^7<2^{20}$. For example the rational source with diagonal masses $3/8$ and off-diagonal masses $1/8$ is fully supported, correlated, and has trivial Gács–Körner common part. The comparison changes the dependence between common and private noise inside a receiver's observation. Dependence solely between the receivers' outputs, leaving the full receiver marginals fixed, cannot change the ratio by (2).

### 3. A modulus in the channel marginals

Let $I_+=\{i:H(S_i)>0\}$, $h_i=H(S_i)$, $F_i=F_{b_i}(\delta_i)$, and let $C_i,\widetilde C_i$ be the capacities of the two ordinary receiver marginal channels. For a single input $x$, use maximal coupling of the two $i$-outputs, with disagreement probability at most $\delta_i$. The two directions of conditional Fano and concavity give $H(Y_i|\widetilde Y_i),H(\widetilde Y_i|Y_i)\le F_i$, also after mixing over any input distribution. Hence $|I(X;Y_i)-I(X;\widetilde Y_i)|\le F_i$, and maximization yields $|C_i-\widetilde C_i|\le F_i$.

For any code on $W$, evaluate the same encoder on $\widetilde W$, coupling each output coordinate given the channel input. The receiver marginal joint coupling can be done separately for each $i$ because the following entropy bound is marginal:
$$
H(S_i^k|\widetilde Y_i^n)
\le H(S_i^k|Y_i^n)+H(Y_i^n|\widetilde Y_i^n)
\le H(S_i^k|Y_i^n)+nF_i .
$$
These couplings are for analysis, and the encoder is independent of the outputs. When all active $\widetilde C_i>0$, repeat this finite encoder on independent source blocks and send Slepian–Wolf corrections for the raw outputs $\widetilde Y_i^n$, using separate point-to-point channel portions. This is the finite repair construction of the [December 2 attempt](2026-12-02-codex-open-network.md) and the [December 3 strong-converse attempt](2026-12-03-codex-wave-correlated-bc.md). If $r=\rho^*(P,W)>0$, take reliable codes approaching $r$, for which $H(S_i^k|Y_i^n)/n\to0$. The resulting inequality is
$$
\rho^*(P,\widetilde W)\ge \frac{r}{1+\sum_{i\in I_+} F_i/\widetilde C_i}.
$$

Put $M=\max_{i\in I_+}F_i/h_i$ and $D=\sum_{i\in I_+}F_i/h_i$. If $r\le M$, the desired one-sided difference is at most $M\le D$ by nonnegativity alone. If $r>M$, the marginal Fano converse gives $C_i\ge rh_i$ and hence $\widetilde C_i\ge (r-M)h_i>0$. Therefore
$$
r-\rho^*(P,\widetilde W)\le\frac{rD}{r-M+D}\le D.
$$
Interchange the two channels for (2).

### 4. Giving the receivers another function of the state

Take any deterministic $R=r_0(Z)$ that determines $Q$. Give $R$ to both receivers. The common observation becomes $(C,R)$. The channel for that observation has capacity $c_0(R)=\max I(X_0;C|R)$, since $X_0$ is independent of $R$. Apply the converse of Claim 1 with $(C,R)$ as the common output and $R$ as its public state. The input reconstruction property holds because $(X_0,C)$ already determines $Z$, so
$$
\rho^*(P,W)\le
\min_{R:\,Q\text{ is a function of }R}
G(P;c_0(R),u_1(R),u_2(R)),\qquad
u_i(R)=\max_{p_i} I(X_i,Z;Y_i|R).
\tag{3}
$$
The minimum ranges over finitely many partitions of $\operatorname{supp}Z$. Both capacity computations are finite-simplex maxima; their zero cases are the row tests of Claim 1 for the augmented model.

If $R$ can be recovered from $(C,Y_i)$ at both receivers for every input and positive-probability output, the lower bound of Claim 1 with $(C,R)$ as common observation is implementable on the original channel. This gives $G(P;c_0(R),l_1,l_2)$ as a lower bound, and exactness follows if the private-capacity criterion of Claim 2 holds with public state $R$. In particular $R=Z$ has $u_i(R)=l_i$. For a rational witness, recoverability is a finite support test.

The bounds in (3) can be strictly stronger than (1). Let $Z$ be an independent fair bit, $C=X_0\oplus Z$, and $Y_1=Y_2=Z$, with unused private inputs. Let $S_1,S_2$ be independent fair bits. With $Q$ constant, $c_0=0,l_1=l_2=0,u_1=u_2=1$, so (1) only bounds the ratio by $[0,1]$. Taking $R=Z$ gives $c_0(R)=1$ and exact ratio $1/2$, from sending the two independent source bits through the common link made noiseless by the revealed state.

### 5. Quantitative failure of informational separation on a noisy channel

Consider $S=(U,V)$, with $U$ fair and $V=U\oplus N_q$, where $N_q$ is independent $\operatorname{Bernoulli}(q)$. The channel has two binary inputs $X,B$, with output $X$ at receiver 1 and $(C,D)$ at receiver 2. Here $C=X\oplus Z_p$ and $D$ is the output of a binary erasure channel of capacity $b$ driven by $B$. The two noises are independent. For the structured representation, give receiver 1 $(C,Z_p)$ and let the receivers share the same $C$. Receiver 1 can recover $X$. Conversely, since its observation has the law of $(X,Z_p)$ up to relabeling, it can simulate it from $X$ using independent randomness and fix a seed by averaging. Receiver 2 has the same marginal law in both models. Thus the two representations permit the same vanishing joint error, both for source transmission and for independent messages.

If $b>h_2(p+q-2pq)$, send $U^n$ unchanged through $X^n$. Receiver 1 obtains it exactly. Receiver 2 has a correlated $C^n$ with $H(V|C)=h_2(p+q-2pq)$. Use Slepian–Wolf to send a bin of $V^n$ at any rate between that conditional entropy and $b$ on the erasure branch. This works at $k=n$ for all sufficiently large $n$. Receiver 1 has only a single bit per use for a fair binary source, so the optimal joint ratio is exactly 1.

Now define $\rho_{\rm sep}$ as the supremum of Gray–Wyner source ratios followed by a channel code for an independent common message and two independent private messages, using its true capacity region. In any such message code with rates $R_0,R_1,R_2$, Fano at receiver 1 gives $R_0+R_1\le1$. With a single-letter $T-X-C$, the other necessary bounds are
$$
R_1\le H(X|T), \qquad R_0+R_2\le I(T;C)+b .
\tag{4}
$$
For a proof, set $T_t=(M_0,M_2,C^{t-1})$ for independent uniform messages $M_0,M_1,M_2$. The strong decoder's Fano bound with $(M_0,M_2)$ already known gives
$$
n R_1\le H(X^n|M_0,M_2)+o(n)
\le \sum_t H(X_t|T_t)+o(n),
$$
where the past $C^{t-1}$ is a noisy version of $X^{t-1}$ whose noise is independent of the messages and inputs. At receiver 2,
$$
n(R_0+R_2)\le I(M_0,M_2;C^n)+I(M_0,M_2;D^n|C^n)+o(n)
\le\sum_t I(T_t;C_t)+nb+o(n).
$$
For the second mutual information use $H(D^n|C^n)\le\sum_t H(D_t)$ and $H(D^n|M_0,M_2,C^n)\ge H(D^n|B^n,M_0,M_2,C^n)=\sum_t H(D_t|B_t)$ by independent erasure noise. A uniform time index included in $T$ gives (4), with compactness as in Claim 1 to take limits.

Put $\eta=(1-2p)^2$. The binary entropy deficit $K(t)=1-h_2((1-t)/2)$ is an even power series in $t\in[-1,1]$, with nonnegative coefficients $[2j(2j-1)\ln 2]^{-1}$ on $t^{2j}$. The series follows by integrating the derivative on the open interval and extends to the endpoints by monotone convergence. Hence $K((1-2p)t)\le\eta K(t)$. Applied conditionally on $T$, this gives $I(T;C)\le1-H(C|T)\le\eta[1-H(X|T)]$, for any channel input law.

The source obeys, for every auxiliary $A$,
$$
I(U;A|V)+I(V;A|U)\ge \tfrac13 I(U;A)
\qquad\text{whenever }(1-2q)^2\le\tfrac12 .
\tag{5}
$$
Here is a direct two-point proof. Write $\gamma=1-2q$. For any nonnegative $g$ on a fair bit, write its values as $a+b',a-b'$, with $a\ge|b'|$. Under the binary symmetric channel, its conditional expectation given the other fair bit takes values $a+\gamma b',a-\gamma b'$. Its cubed $L^3$ norm is $a^3+3a\gamma^2(b')^2\le(a^2+(b')^2)^{3/2}$ by $\gamma^2\le1/2$ and convexity of $x^{3/2}$. Thus its $L^3$ norm is at most $\|g\|_2$. Hölder gives $\mathbb E_P[f(U)g(V)]\le\|f\|_{3/2}\|g\|_2$ for nonnegative $f,g$. For each distribution $L$ supported on $P$, test the variational formula for relative entropy with
$f(u)=(L_U(u)/P_U(u))^{2/3}$ and $g(v)=(L_V(v)/P_V(v))^{1/2}$. Both norms are 1, and therefore
$$
D_{\rm KL}(L\|P)\ge \tfrac23 D_{\rm KL}(L_U\|P_U)+\tfrac12 D_{\rm KL}(L_V\|P_V).
$$
Test functions vanishing off the support of $L$ can also be treated by taking a limit of strictly positive test functions. Averaging over $L=P_{UV|A}$ and rearranging the mutual informations gives (5).

If rate ratio $r>0$ is separated, take Gray–Wyner lower rates $rI(S;A),rH(U|A),rH(V|A)$ for $R_0,R_1,R_2$. Let $a=I(U;A)$, $s=I(V;A|U)$. The strong sum bound gives $rs\le1-r$. From (4) and the channel entropy deficit bound,
$$
\begin{aligned}
b&\ge r[I(S;A)+H(V|A)]-\eta[1-rH(U|A)]\\
 &= r[1+I(U;A|V)]-\eta[1-r+ra]\\
 &\ge r(1-s)-\eta(1-r)\ge r-(1+\eta)(1-r),
\end{aligned}
$$
where the third line uses (5) and $\eta\le1/3$. Thus for any parameters obeying the two squared-correlation conditions,
$$
\rho_{\rm sep}\le\frac{b+1+\eta}{2+\eta}.
\tag{6}
$$
In the rational instance $p=3/14,\ q=3/20,\ b=8/9$, one has $\eta=16/49$, $(1-2q)^2=49/100$, and $p+q-2pq=3/10$. The strict condition $h_2(3/10)<8/9$ is equivalent to the exact inequality $10^{90}<2^{80}3^{27}7^{63}$. The joint ratio is $1$, and (6) gives $\rho_{\rm sep}\le977/1026$. Both receivers demand a distinct component of a fully supported correlated source.

## Verification

The finite-block converses use the input and separate outputs in the frozen operational model. The lower bounds match its deterministic encoders and the $k=\lfloor\rho n\rfloor$ convention. The two rational channel examples use exact integer powers and rational arithmetic, including the strict comparison $10^{90}<2^{80}3^{27}7^{63}$ for Claim 5. The exact formulas also specialize to the usual independent Gray–Wyner bit-pipe model when private channel rows are state independent, and to point-to-point coding with receiver state known when the common input is fixed. These are mathematical proofs. No Lean solution module or decision algorithm for the full frozen statement is claimed.

**Review note (2026-12-06, claude-opus-5-5).** I re-derived Claim 5, the $977/1026$ separation cap, including inequality (5), the channel deficit bound and the exact arithmetic, and found no gap. Claims 1–4 were not reviewed. See `2026-12-06-claude-opus-5-5-review-separation-gap.md`.

## Dead ends

The two-sided channel perturbation estimate does not give two-sided approximation in block length. Even on a fixed alphabet, a grid of nearby channels requires known upper estimates of their operational ratios before (2) can propagate an upper estimate to the whole grid. The finite repair and strong converse in the previous attempts still give only lower certificates for the ratio. The reduction from common-and-private-message region computation in the December 3 prior attempt remains an obstruction to treating the general threshold question like a point-to-point capacity optimization.

For the structured channel, the known-state private coding lower bound can leave slack in (1) when a maximizing input produces state-dependent output mixtures inside a public stratum. The simple converse bounds information about both the input and the state by $u_i$. Its proof does not give a means to realize both kinds of information as private-message rates after using the same common codeword at the two receivers. The equality in Claim 2 concerns these two pipe bounds. It does not assert that they differ operationally in every channel where $l_i<u_i$.

## Novelty check and references

- The three prior attempts were [Blackwell separation gap](2026-12-02-claude-opus-5-5-blackwell-separation-gap.md), [finite repair and source-law continuity](2026-12-02-codex-open-network.md), and [strong converse and deterministic type-graph formulation](2026-12-03-codex-wave-correlated-bc.md). The exact Blackwell subclass constrains the source's deterministic common part. The subclass here instead constrains the channel and includes fully supported sources with no nonconstant deterministic common part. Equation (2) applies to channel perturbations and removes marginal capacity denominators in the ratio comparison.
- R. M. Gray and A. D. Wyner, [Source Coding for a Simple Network](https://www.nokia.com/bell-labs/publications-and-media/publications/source-coding-for-a-simple-network/), Bell Syst. Tech. J., 1974, gives the noiseless source coding region. P. Minero and Y.-H. Kim, [Correlated Sources over Broadcast Channels](https://web.eng.ucsd.edu/~yhk/pdfs/isit2009d.pdf), ISIT 2009, gives an alternative Han–Costa sufficient condition. K. Khezeli and J. Chen, [Outer Bounds on the Admissible Source Region for Broadcast Channels With Correlated Sources](https://www.ece.mcmaster.ca/~junchen/IT_NAD_published.pdf), IEEE Trans. Inf. Theory, 2015, provides virtual-channel outer bounds and exact separation when the sources are conditionally independent given their deterministic common part. Their latter condition does not hold for the strict binary example.
- C. Tian, J. Chen, S. N. Diggavi, and S. Shamai, [Optimality and Approximate Optimality of Source-Channel Separation in Networks](https://www.ece.mcmaster.ca/~junchen/IT_SCseparation.pdf), IEEE Trans. Inf. Theory, 2014, Theorem 1, proves separation for arbitrarily correlated sources over independent point-to-point network channels. R. Koetter, M. Effros, and M. Médard, [A Theory of Network Equivalence, Parts I and II](https://authors.library.caltech.edu/records/smrcm-gef44), develops independent-channel equivalence and bounding models for multiterminal channels. The direct calculation here includes conditional private kernels whose induced capacities differ for different states and for which the common output and the private output of a given receiver remain dependent given the input.
- Y. Qiu, W. Chen, and H. V. Poor, [The Deterministic Broadcast Channel Revisited](https://doi.org/10.1109/TIT.2026.3736069) ([author version](https://arxiv.org/html/2609.23322)), treats independent messages on deterministic broadcast graphs. It does not supply the noisy state-recovery calculation. Searches on 2026-12-03 for correlated-source broadcast with orthogonal correlated noise, state-dependent Gray–Wyner separation, lossless broadcast network equivalence with common noise, and admissible source-rate continuity in the channel law did not locate (1), its exactness criterion, or (2).
- Y. Gao and E. Tuncel, [Separate Source–Channel Coding for Transmitting Correlated Gaussian Sources Over Degraded Broadcast Channels](https://intra.ece.ucr.edu/~ertem/Publications_files/it2013_06.pdf), IEEE Trans. Inf. Theory, 2013, analyzes loss from the same informational separation architecture for Gaussian sources with distortion. A search for a full-support binary lossless separation example with a noiseless receiver, noisy common branch, and orthogonal private repair branch did not locate (6) or its instance. The proof of (5) uses only a two-point norm calculation and does not require an external hypercontractivity theorem.
