---
problem: primitive-relay-channel-bsc
date: 2026-12-03
attempter: codex-wave-primitive-bsc
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A repetition code with a quantized relay count recovers the full leading term of the two-output capacity whenever the pipe rate dominates the sum of squared link reliabilities. This holds at vanishing pipe rates and for unequal BSCs. For fixed positive pipe rate the gap to the two-output capacity is fourth order in the link reliabilities. At finite rescaled pipe rate, a binary Gaussian shift experiment gives a lower bound.

## Approach

The prior Lean disproofs settle the frozen equality to time-shared single-letter compress-and-forward (CF). The remaining operational question is the capacity itself. The two-output cut can be strictly above capacity at each fixed crossover probability, and the fixed-crossover right derivative at zero pipe rate does not control a joint limit as the crossover tends to \(1/2\). I tried matching the two-output cut to first order in that joint limit. The scheme uses a constant input within each block and independent blocks in the outer code. Two separate estimates control dependence from repetition and information loss from reporting a finite quantization of the relay count.

Write \(p_i=(1-k_i)/2\) for the destination and relay crossover probabilities, with \(0\le k_i<1\), and \(K=k_1^2+k_2^2\). Let \(C(p_1,p_2,R_0)\) be the operational capacity and write
\[
 C_\infty=1+h_2(p_1\star p_2)-h_2(p_1)-h_2(p_2),\qquad
 p_1\star p_2=(1-k_1k_2)/2 .
\]
Entropies and rates are in bits. The symmetric notation is \(k_1=k_2=k\), \(p=(1-k)/2\), \(C_{\rm d}=1-h_2(p)\), and \(\overline R_{\rm CF}(p,R_0)\) is the time-shared single-letter CF rate.

## Claims

1. **[proved]** For positive integers \(L\) and \(M\ge2\) with \(LK\le1\) and \(\log_2 M\le LR_0\), deterministic scalar quantization of one relay count per repetition block gives
   \[
    0\le C_\infty-C(p_1,p_2,R_0)
    \le \frac{LK^2}{2\ln 2}
      +\frac{\operatorname{atanh}^2(k_2)}{2\ln 2}\,\frac{12+16\ln M}{M^2}.
   \]
   If \(\log_2(L+1)\le LR_0\), forwarding the exact relay count gives the same bound with only the first error term, with no restriction on \(LK\). For fixed \(L\), the gap between \(C_\infty\) and the achievable rate of this exact-count scheme is \((L-1)K^2/(4\ln 2)+O_L(K^3)\) as \(K\to0\).

2. **[proved]** As \(K\to0\) with \(\tau=R_0/K\to\infty\),
   \[
   C_\infty-C(p_1,p_2,R_0)
      =O\!\left(K^2+K\frac{1+\ln\tau}{\tau}\right),\qquad
   C(p_1,p_2,R_0)=\frac{K}{2\ln2}+o(K).
   \]
   The constants in the gap bound are absolute. For symmetric links and \(R_0\to0\) with \(R_0/k^2\to\infty\), the ratio \(C(p,p,R_0)/\overline R_{\rm CF}(p,R_0)\) tends to \(2\). For every fixed \(R_0>0\), the gap to \(C_\infty\) is \(O_{R_0}(K^2)\).

3. **[proved]** For symmetric links there are absolute constants \(r_*,\gamma,k_*>0\) such that for \(0<k<k_*\) and all \(R_0\ge0\),
   \[
     C(p,p,R_0)-C_{\rm d}\ \ge\ \gamma\min\{R_0,r_* k^2\}.
   \]
   In particular, if \(R_0/k^2\to r\in(0,\infty)\), the capacity gap above time-shared single-letter CF is at least a positive multiple of \(k^2\) for all sufficiently small \(k\).

4. **[proved]** Suppose the links are symmetric and \(R_0/k^2\to r\in(0,\infty)\). For any \(t>0\), let \(U\) be a uniform sign and let \(G_1,G_2\), given \(U=u\), be independent \(\mathcal N(u\sqrt t,1)\) variables. Every finite interval quantizer \(Q\) satisfying \(H(Q(G_2)\mid G_1)<rt\) gives
   \[
     \liminf_{k\to0}\frac{C(p,p,R_0)}{k^2}
         \ \ge\ \frac{I(U;G_1,Q(G_2))}{t}.
   \]
   For \(Q(g)=\mathbf 1_{\{g\ge0\}}\), the conditional entropy in the constraint is strictly less than one bit for every \(t>0\).

## Details

### Claim 1

The one-use channel, giving both outputs to the destination, is symmetric under simultaneous sign flip. Mutual information is concave in the input law so a uniform sign achieves its capacity. The joint output entropy at that law is \(1+h_2(p_1\star p_2)\) and the conditional entropy is \(h_2(p_1)+h_2(p_2)\). Giving the destination both output sequences, including the relay's observation, upper bounds the operational capacity by the capacity of this memoryless channel.

Use signs for the outputs. Repeat the same uniform sign \(U\) for \(L\) channel uses. Under a uniform sign in one use, the pair \(W=(Y,Z)\) has distribution and posterior mean
\[
 P(y,z)=\frac{1+k_1k_2yz}{4},\qquad
 m(y,z)=\mathbb E[U\mid W=(y,z)]=\frac{k_1 y+k_2 z}{1+k_1k_2 yz}.
\]
In particular \(\mathbb E_P m=0\) and, with \(v=\mathbb E_P m^2\),
\[
 v=\frac{K-2 k_1^2k_2^2}{1-k_1^2k_2^2}\le K.
\]
The inequality uses \(K\le 2\). Write \(P_L\) for the unconditional distribution of all \(L\) pairs when the sign is repeated. Each time marginal is \(P\), and, given \(U\), all the pairs are independent. Consequently
\[
 LC_\infty-I(U;W^L)=LH(P)-H(P_L)=D_2(P_L\|P^{\otimes L}),
\]
where \(D_2\) denotes relative entropy with logarithm base two. The likelihood ratio with respect to \(P^{\otimes L}\) is
\[
 \Lambda(W^L)=\tfrac12\!\left[\prod_{j=1}^L(1+m(W_j))+\prod_{j=1}^L(1-m(W_j))\right].
\]
The two squares in \(\mathbb E_{P^{\otimes L}}\Lambda^2\) give \((1+v)^L\) and the cross term gives \((1-v)^L\). Jensen's inequality for \(\log\) under \(P_L\) yields
\[
 \begin{aligned}
 D_2(P_L\|P^{\otimes L})
 &\le \log_2\mathbb E_{P^{\otimes L}}\Lambda^2
 =\log_2\!\left(\frac{(1+v)^L+(1-v)^L}{2}\right)\\
 &\le \log_2\cosh(Lv)
 \le \frac{L^2K^2}{2\ln2}.
 \end{aligned}
\]
The last inequality uses \((\ln\cosh x)''\le1\) and its value and derivative at zero. At fixed \(L\), \(\Lambda-1\) is a sum of even products of the \(m(W_j)\) of degree at least two and is uniformly \(O_L(K)\). Taylor expansion of \(\Lambda\ln\Lambda\) at \(1\) and \(\mathbb E_{P^{\otimes L}}(\Lambda-1)=0\) give
\[
 D_2(P_L\|P^{\otimes L})
 =\frac{\mathbb E_{P^{\otimes L}}(\Lambda-1)^2}{2\ln2}+O_L(K^3)
 =\frac{\binom L2 K^2}{2\ln2}+O_L(K^3).
\]
Here the second moment identity gives \(\binom L2 v^2+O_L(v^4)\) for the variance, and \(v=K+O(K^2)\).

The destination's count and the relay's count are sufficient statistics for the repeated sign. With \(\alpha_i=\operatorname{atanh}(k_i)\) and \(S=\sum_{j=1}^L Z_j/\sqrt L\), the full posterior satisfies \(\Pr(U=u\mid Y^L,Z^L)=e^{uT}/(2\cosh T)\) at
\[
 T=\alpha_1\sum_{j=1}^L Y_j+\sqrt L\,\alpha_2 S.
\]
In particular, forwarding the exact relay count costs \(\log_2(L+1)\) bits per block in the fixed-cardinality pipe and gives the rate \(I(U;W^L)/L\).

For a relay bin \(J\) and a reconstruction \(\hat S=\hat S(J)\), use the score
\(\hat T=\alpha_1\sum_j Y_j+\sqrt L\,\alpha_2\hat S\). The cross-entropy inequality for the predicted posterior \(e^{u\hat T}/(2\cosh\hat T)\) yields
\[
 (\ln2) I(U;Y^L,J)\ge\mathbb E[U\hat T-\ln\cosh\hat T].
\]
The full mutual information satisfies equality with \(T\). For \(f(x)=\ln\cosh x\), the expectation of \((U-f'(T))(T-\hat T)\) vanishes by the full posterior. Subtracting the inequalities and using \(f''\le1\) yields
\[
 (\ln2)\big[I(U;W^L)-I(U;Y^L,J)\big]
 \le\mathbb E\!\left[f(\hat T)-f(T)-f'(T)(\hat T-T)\right]
 \le \tfrac12 L\alpha_2^2\mathbb E(S-\hat S)^2 .
\]
This controls the information loss using mean squared quantization error.

For \(LK\le1\), the magnitude of the conditional mean of \(S\) is at most one. The conditional Hoeffding inequality for \(L\) independent signs gives
\(\Pr(|S|>A+u)\le2e^{-(A-1+u)^2/2}\) for \(A\ge1\), \(u\ge0\), also after averaging over the two signs. Set \(A=1+2\sqrt{\ln M}\), clip \(S\) to \([-A,A]\), and report the bin in the partition into \(M\) equal intervals with midpoint reconstruction. The reconstruction error is at most \((|S|-A)_++A/M\). Integrating the tail bound using \((A-1+u)^2\ge(A-1)^2+u^2\) gives \(\mathbb E[(|S|-A)_+^2]\le4/M^2\). Squaring the error bound and using \(A^2\le2+8\ln M\) gives \(\mathbb E(S-\hat S)^2\le(12+16\ln M)/M^2\). Divide the two information-loss bounds by \(L\) to obtain the displayed gap.

For operational achievability, group \(n\) uses into \(m=\lfloor n/L\rfloor\) complete blocks and pad the remaining uses with a constant input. The DMC coding theorem at the uniform superinput gives every strict rate below \(I(U;Y^L,J)/L\). The relay transmits the tuple of indices, whose cardinality \(M^m\le 2^{nR_0}\) is an integer and so fits the pipe after taking the floor. The outer code can operate with strict rate slack, so for all sufficiently large \(n\) its message set can be reduced to \(\max(1,\lfloor 2^{nR}\rfloor)\) by taking the messages with the smallest individual errors. Remap any decoder outputs outside the chosen set to a fixed chosen message. The average error does not increase. This produces a deterministic encoder, relay and decoder in the operational model. The exact-count case uses \(M=L+1\) and the same transfer.

### Claim 2

For large \(\tau\), choose \(b=(\log_2 \tau)/2\), \(M=\lfloor\sqrt\tau\rfloor\) and \(L=\lceil b/R_0\rceil\). Then
\[
 LK\le K+b/\tau,\qquad M\ge\sqrt\tau/2,\qquad \log_2 M\le b\le LR_0 .
\]
In particular \(LK\le1\) eventually. Near zero, \(\operatorname{atanh}^2(k_2)=O(k_2^2)\) uniformly. Claim 1 now gives the stated gap. Expanding the three binary entropies in \(C_\infty\) gives \(C_\infty=K/(2\ln2)+O(K^2)\), including cases where one reliability is zero or tends to zero faster than the other.

For symmetric links, the linear ceiling in Theorem 1 (Linear Ceiling and Exact Initial Slope of Time-Shared CF) of the in-repository primitive BSC relay manuscript gives
\[
 C_{\rm d}\le \overline R_{\rm CF}(p,R_0)\le C_{\rm d}+\frac{k^2}{1+k^2}R_0 .
\]
Only its small-\(k\) case is needed. Thus for \(R_0\to0\) the CF rate is \(k^2/(2\ln2)+o(k^2)\). The full leading term proved here is \(k^2/\ln2\), giving the ratio. A fixed \(R_0>0\) permits a fixed \(L\) with \(\log_2(L+1)\le LR_0\) because \(\log_2(L+1)/L\to0\). The exact-count bound yields the stated fixed-rate result.

### Claim 3

In the quantitative proof of Claim 2 choose any sufficiently large constant \(\tau_0\) and use its \(L\) and \(M\) for \(R_0^*=\tau_0 K\). For all sufficiently small \(K\), \(LK\le1\), and the same error bound, with an absolute constant, applies. Choose \(\tau_0\) so that its \(K(1+\ln\tau_0)/\tau_0\) term is at most \(K/(16\ln2)\). The other gap term is \(O(K^2)\), while \(C_\infty-C_{\rm d}=K/(4\ln2)+O(K^2)\) for the symmetric links. For small enough \(k\), the same construction therefore achieves a capacity gain of at least \(K/(8\ln2)=k^2/(4\ln2)\) at \(R_0^*=2\tau_0 k^2\).

Use raw quantized repetition on a fraction \(\lambda=\min(1,R_0/R_0^*)\) of the symbols and direct transmission on the rest, coding each part separately. For \(0<\lambda<1\) take the relay-assisted segment of length \(\lfloor\lambda n\rfloor\), which costs at most \(nR_0\) bits under the product-cardinality constraint. Both lengths tend to infinity. The average error of the product code is bounded by the sum of its average errors, and the strict overall rate slack allows the minimum-error message restriction used in Claim 1. The endpoints use the single designated scheme. This gives the result with \(r_*=2\tau_0\) and \(\gamma=1/(4r_*\ln2)\). At \(R_0/k^2\to r\in(0,\infty)\), the CF ceiling gives a gain \(O(k^2R_0)=o(k^2)\), proving the strict scaled gap.

### Claim 4

Fix \(t>0\) and take \(L=\lceil t/k^2\rceil\). Denote the two normalized signed counts by \(S_{1,k},S_{2,k}\). Given \(U=u\), their means are \(u\sqrt L\,k\to u\sqrt t\), their variances are \(1-k^2\to1\), and the counts are independent. The Lindeberg central limit theorem applies to the centered normalized sums because their increments are bounded by \(2/\sqrt L\). Thus each count converges in law, conditionally on \(U\), to its respective \(G_i\).

Set \(J_k=Q(S_{2,k})\) and \(\pi_{u,k}=\Pr(J_k=\cdot\mid U=u)\). These finite probability vectors converge to \(\pi_u=\Pr(Q(G_2)=\cdot\mid U=u)\), since the quantizer boundaries have Gaussian probability zero. Given \(S_{1,k}=s\), the sign posterior has mean \(m_k(s)=\tanh(\sqrt L\operatorname{atanh}(k)s)\). This converges uniformly on compact sets to \(m(s)=\tanh(\sqrt t\,s)\), the Gaussian posterior mean. Conditional independence gives the conditional laws of \(J_k\) given \(S_{1,k}=s\) as the mixtures
\[
 \tfrac12(1+m_k(s))\pi_{+,k}+\tfrac12(1-m_k(s))\pi_{-,k}.
\]
Their entropies are bounded and converge uniformly on compact sets in \(s\) to the entropy of the corresponding Gaussian mixture. Tightness and convergence in law of \(S_{1,k}\) yield \(H(J_k\mid S_{1,k})\to H(Q(G_2)\mid G_1)\). The same argument, now using \(h_2((1+m_k(s))/2)\), gives convergence for \(I(U;S_{1,k})\). Also \(H(J_k\mid U)\to H(Q(G_2)\mid U)\), so the chain rule and conditional independence give
\[
 I(U;S_{1,k},J_k)=I(U;S_{1,k})+H(J_k\mid S_{1,k})-H(J_k\mid U)
       \longrightarrow I(U;G_1,Q(G_2)).
\]

For each fixed \(k\), take a source codebook with independently drawn uniform superletters and use Slepian–Wolf coding to convey \(J_k\) over many blocks with the destination count as side information. A fixed deterministic Slepian–Wolf encoder and decoder at any superletter rate above \(H(J_k\mid S_{1,k})\) have vanishing compression error under the i.i.d. joint law. Averaging over the source codebook and uniform message gives this same i.i.d. law for the true pairs, so the average compression error still vanishes. A DMC random coding decoder acting on the ideal pairs has vanishing average error at any strict superletter rate below \(I(U;S_{1,k},J_k)\). The union bound for the two errors supplies a deterministic choice of source codebook for each sufficiently large length. Padding and message restriction work as in Claim 1. The strict Gaussian entropy inequality in the claim and \(LR_0\to tr\) leave room for the compression rate for all small \(k\). Divide by \(L k^2\to t\) to obtain the lower bound.

For the binary sign quantizer, \(\Pr(Q(G_2)=1\mid U=+1)=\Phi(\sqrt t)>1/2\), where \(\Phi\) is the standard normal distribution function. The corresponding probability for \(U=-1\) is \(1-\Phi(\sqrt t)\). The conditional Bernoulli parameter given \(G_1=g\) is then \(1/2+(\Phi(\sqrt t)-1/2)m(g)\), different from \(1/2\) almost surely. This proves the strict entropy bound.

## Dead ends

The one-letter CF ceiling grows by only \(O(k^2R_0)\) above direct transmission in the joint regime. It cannot give the full order-\(k^2\) relay gain at \(R_0\to0\). The fixed-\(p\) unit-slope theorem concerns a shrinking interval in \(R_0\) with constants that depend on \(p\). It does not supply a uniform lower bound at \(R_0/k^2\) fixed or diverging.

Forwarding exact counts while taking \(LK\to0\) does not handle a slowly diverging \(\tau\). For example, let \(R_0=K\log\log(1/K)\). The pipe constraint \(\log_2(L+1)\le LR_0\) forces \(L\ge 1/R_0\), so \(\log_2(L+1)\ge\log_2(1/R_0)\) is of order \(\log(1/K)\). On the other hand \(LR_0=LK\log\log(1/K)=o(\log\log(1/K))\) if \(LK\to0\). The scalar quantizer decouples the pipe alphabet from the number of possible counts.

A matching upper bound at arbitrary finite \(R_0/k^2\) is still open in this attempt. The Gaussian formula is a lower bound based on repetition and interval quantization. The order of the gap to \(C_\infty\) for diverging \(R_0/K\) can also be investigated beyond the upper bound in Claim 2.

## Verification

The arguments are analytic. The finite-block coding transfer uses the exact floor conventions for message and relay index cardinalities in the frozen model. The existing CF ceiling is used only in the symmetric high-noise comparisons. The new rate estimates are not Lean claims.

## Novelty check and references

- The earlier attempts are [time sharing and fixed-crossover first order](2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md), [CF slope and product-input obstruction](2026-11-30-gemini-4-neon-slope-and-cf-optimality.md), [unit operational slope at fixed crossover](2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md), [audit](2026-12-02-claude-audit.md), [finite Lean witness](2026-12-02-claude-opus-5-5-lean-disproof.md), and [optimal fixed-size count quantizers](2026-12-02-codex-open-network.md). The [primitive BSC relay manuscript](../../paper/primitive-bsc-relay-disproof/main.tex) gives the CF ceiling, finite repetition examples, and fixed-\(p\) small-pipe results. The channel dimensions and quantizer sizes here are chosen with the joint scaling in mind.
- Kim's original primitive relay treatment gives the cutset and compress-and-forward machinery. Khormuji and Skoglund study optimized finite-memory relays in an orthogonal binary relay model. El Gamal, Gohari, and Nair's published strengthened cutset paper gives the critical pipe characterization for product-form channels, and Liu and Özgür give stronger converses using reverse hypercontractivity. The critical-pipe characterization concerns exact saturation at a fixed channel. The joint estimate above permits a finite positive gap for each channel. [Kim](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf), [Khormuji and Skoglund](https://doi.org/10.3390/e14122589), [El Gamal, Gohari, and Nair](https://www-isl.stanford.edu/~abbas/papers/Strengthened_Cutset_Upper_Bound_on_the_Capacity_of_the_Relay_Channel_and_Applications.pdf), [Liu and Özgür](https://arxiv.org/abs/1811.11303).
- Fereydounian, Hassani, Jamali, and Mahdavifar, “Channel Coding at Low Capacity,” analyze repetition loss in point-to-point BMS channels. In particular, negligible relative loss for unquantized repetition with vanishing capacity per repetition block has precedent there. The pair-channel estimates here quantify that loss for two independent BSCs, and the pipe-constrained result also controls the loss of the second output through a finite quantizer as \(R_0\) shrinks. The finite-ratio bound uses the original Slepian–Wolf lossless coding theorem with side information. [Fereydounian et al.](https://www.seas.upenn.edu/~hassani/low_rate.pdf), [Slepian and Wolf](https://web.mit.edu/6.454/www/www_fall_2001/kusuma/slepwolf.pdf).
- Searches for “binary symmetric primitive relay channel low signal noise limit repetition quantized counts,” “orthogonal binary relay finite memory low capacity,” and “compress and forward performance low SNR relay channels” found the above work and Gaussian power-constrained low-SNR studies. I did not find the quantitative joint BSC estimate or the finite-ratio Gaussian lower bound stated there. The novelty claim is limited to these estimates and their consequences.
