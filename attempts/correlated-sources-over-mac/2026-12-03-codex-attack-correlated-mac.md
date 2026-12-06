---
problem: correlated-sources-over-mac
date: 2026-12-03
attempter: codex-attack-correlated-mac
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

A noisy modification of the Cover–El Gamal–Salehi example has a strict gap below the cooperative cut for every positive nonuniform ternary noise level. One-letter input-marginal restrictions alone allow the cut, because the source pair itself maximizes one-use mutual information. The new converse uses the dependence between output coordinates forced by reusing the same source coordinate. Source domination and channel perturbation also give explicit comparison bounds for the general operational ratio.

## Approach

I considered turning noninteractive simulation of MAC input pairs into a convergent outer approximation. A single-coordinate simulation bound cannot detect reuse of source variables across channel uses. In a modified noisy ternary adder, approaching maximum one-use mutual information forces both encoders' bits to depend on the same source coordinate. The cooperative cut requires more channel uses than source symbols, which forces repeated use of these coordinates. Output dependence then gives a strict loss in joint mutual information.

## Claims

1. **[proved]** Let $(U,V)$ be uniform on $\{00,01,11\}$ and $0<e<2/3$. On these same three input pairs the channel $W_e$ sends the sum through the ternary symmetric channel of crossover $e$, with rows $(1-e,e/2,e/2)$ up to permutation. On input $10$ it outputs a uniform ternary letter. Put $H=\log_2 3$ and $C_e=H-H(1-e,e/2,e/2)$. There is an explicit positive $B_e<C_e$ such that
   \[
   \rho^*(P,W_e)\le\frac{C_e-B_e}{H-B_e}<\frac{C_e}{H}.
   \]
   Constants $B_e$ can be bounded away from zero for $0<e\le1/3$. The sum-mutual-information outer bound that maximizes over noninteractively generated single-coordinate input pairs gives exactly $C_e/H$ on this family.
2. **[proved]** On this family,
   \[
   \rho^*(P,W_e)\ \ge\
     \bigl[1+H(1-e,e/2,e/2)/C_{\rm prod}(e)\bigr]^{-1},
   \]
   where $C_{\rm prod}(e)$ is the sum mutual information for independent fair inputs. In particular $1-\rho^*(P,W_e)=\Theta(e\log(1/e))$ as $e\downarrow0$. Its leading lower bound on loss has coefficient strictly larger than that given by the cooperative cut.
3. **[proved]** If $P\ge\lambda Q$ cellwise for $0<\lambda\le1$, then $\rho^*(Q,W)\ge\lambda\rho^*(P,W)$. If MACs $W,V$ are on the same alphabets and their rows are within total variation $\delta$, and $V$ has positive solo capacities $C_1(V),C_2(V)$, then
   \[
   \rho^*(P,V)\ \ge\
   \frac{\rho^*(P,W)}
   {1+[h_2(\delta)+\delta\log_2(|\mathcal Y|-1)](1/C_1(V)+1/C_2(V))}
   \tag{1}
   \]
   for $\delta\le 1-1/|\mathcal Y|$. Thus the ratio has an explicit channel continuity modulus where the solo capacities stay positive, and a multiplicative source comparison.

## Details

### 1. A dimension-independent stability estimate

For the source used in Claims 1–2, the standardized bits $\phi(U),\psi(V)$ have correlation $1/2$. The products $\phi_S,\psi_T$ on $k$ independent pairs satisfy
$\mathbb E[\phi_S\psi_T]=\mathbf1_{\{S=T\}}2^{-|S|}$. To see this, factor across coordinates and use the zero means on the nonmatched coordinates. For nonconstant Boolean functions $A=f(U^k),B=g(V^k)$, let $s_f,s_g$ be the fractions of their variances on Fourier levels at least two. Cauchy–Schwarz in this diagonal expansion gives
\[
 \operatorname{Corr}(A,B)\le \tfrac12\sqrt{1-3s_f/4},
 \qquad
 \operatorname{Corr}(A,B)\le \tfrac12\sqrt{1-3s_g/4}.
\]
In particular correlation at least $1/2-z$ for $0\le z\le1/2$ gives $s_f,s_g\le16z/3$.

Here is an explicit low-degree stability argument for the two biases in this source. Suppose a Boolean $f$ has variance at least $1/8$ and Fourier mass $\epsilon\le1/16$ on levels at least two. Write its degree-at-most-one projection as $L=m+\sum_j c_j\phi_j$ where $m=\mathbb Ef$ and $S=\sum_j c_j^2\le1/4$. The mean-zero part has
\[
 \Pr(|L-m|>x)\le 2e^{-16x^2/9},
\]
by Hoeffding's inequality, since the range of each standardized bit is $3/\sqrt2$. Let $M$ be any absolute upper bound on $\sqrt{\mathbb E(|L|+1)^6}$ from this tail inequality. Such a computable $M$ follows by expanding $(|L-m|+2)^6$ and integrating the Gaussian tail. Since $f^2=f$, Cauchy–Schwarz gives
\[
 \|L^2-L\|_2^2
  =\mathbb E[(L-f)^2(L+f-1)^2]\le M\sqrt\epsilon.
\]
Indeed $(L-f)^2(L+f-1)^4\le (|L|+1)^6$. The degree-two coefficients of $L^2-L$ are $2c_i c_j$ for $i<j$. Therefore $S(S-\max_j c_j^2)\le 2\sum_{i<j}c_i^2c_j^2\le M\sqrt\epsilon/2$. Since $S\ge1/16$, choosing a coordinate with largest coefficient leaves conditional variance at most $\epsilon+8M\sqrt\epsilon$. Rounding to the conditional Boolean mode yields a Boolean function of that coordinate within disagreement probability
\[
 \eta(\epsilon)=2\epsilon+16M\sqrt\epsilon. \tag{2}
\]

Now suppose the joint law of $(A,B)$ is within total variation $t\le1/48$ of the source law. Their variances are at least $2/9-t\ge1/8$, their covariance is at least $1/9-3t$, and the denominator of the correlation is at most $2/9+t$. Hence $\operatorname{Corr}(A,B)\ge1/2-16t$. For each bit its high-degree mass is then at most $64t/3$ by the variance upper bound $1/4$. If $64t/3\le1/16$, apply (2). For $t+\eta(64t/3)<1/3$, the near-coordinate function can only be the noncomplemented bit, by the different means of constants and complemented coordinates. The coordinates used for the two encoders must match if $t+2\eta(64t/3)<1/9$. Otherwise the private coordinate bits are independent, with joint $(1,1)$ probability $2/9$, while the actual pair has $(1,1)$ probability at least $1/3-t$. Thus a joint input law sufficiently close to the source law forces both encoders to approximate the same source coordinate, uniformly in $k$.

### 2. Convert the single-coordinate stability into a joint entropy loss

For any two encoders on $k$ source pairs and $n$ channel uses, let $z_i$ be the probability of using the invalid input $10$ at coordinate $i$, and let $Y^n$ be the output. The channel is memoryless, and its row entropy is $H-C_e$ on each valid input and $H$ on the invalid input. Hence with $D=C_e-I(U^k,V^k;Y^n)/n$,
\[
 nD=\sum_i\bigl[C_e z_i+H-H(Y_i)\bigr]
       +\sum_iH(Y_i)-H(Y^n).                                  \tag{3}
\]
All terms on the right are nonnegative. Put $\xi=1-3e/2$. The output distribution is the uniform ternary law plus $\xi$ times the difference of two ternary laws, namely the law obtained by moving the invalid-input mass uniformly onto the valid symbols, minus uniform. In a slot with $C_e z_i+H-H(Y_i)\le\delta$, its input pair is therefore within
\[
 t=\delta/C_e+\xi^{-1}\sqrt{\delta\ln2/2}
\]
in total variation of the source pair. This follows from Pinsker's inequality for $Y_i$ relative to uniform, undoing the factor $\xi$ and moving the invalid mass back. Choose $\delta>0$ small enough that $t$ satisfies all constraints in Section 1 and
$\eta(64t/3)\le\min\{1/48,\xi^2/24\}$. Such a choice is effective using the displayed formulas. It can be uniform for $e\le1/3$, since $\xi\ge1/2$ and $C_e$ is bounded below by its positive value at $1/3$.

Call these slots good. Each good slot's actual noisy output can be coupled to a noisy copy of its corresponding source sum with mismatch probability at most $2\eta(64t/3)$, by using the same noise when the inputs coincide. In two good slots assigned to the same source coordinate, the two ideal noisy outputs are independent conditional on that sum, and the sum is uniform. They agree with probability $1/3+2\xi^2/3$, while the product of their marginal laws has agreement probability $1/3$. Passing to the actual joint law and to the product of its marginals costs at most $8\eta(64t/3)$ in the difference by the coupling and the product total variation bound. Thus the actual joint law differs from its product marginals on the agreement event by at least $\xi^2/3$. Pinsker gives mutual information at least $J_e=2\xi^4/(9\ln2)$ for every such pair.

There are at most $nD/\delta$ bad slots by (3). Partition the other slots according to their assigned source coordinate and pair disjoint slots within each class. If there are $g$ good slots, one obtains at least $(g-k)/2$ pairs, since at most one slot per class remains unpaired. The total correlation $\sum_i H(Y_i)-H(Y^n)$ is at least the sum of their mutual informations, by subadditivity of entropy on the disjoint pairs and leftover slots. It follows that
\[
 D\ge \frac{J_e}{2}\bigl(1-k/n-D/\delta\bigr),\qquad
 D\ge B_e(1-k/n),\qquad B_e=\frac{J_e\delta}{2\delta+J_e}.
\]
Choose also $\delta<C_e$ so that $B_e<C_e$, uniformly if desired for $e\le1/3$. For reliable codes, Fano gives $(k/n)H\le C_e-D+o(1)$. This yields Claim 1. Conversely, a single-coordinate joint law equal to the source law is realized by sending the two raw bits, and gives $I(X_1,X_2;Y)=C_e$. Thus a one-coordinate marginal constraint in the sum converse cannot produce this loss.

### 3. Achievability and the small-noise order

Transmit each source pair uncoded once. Its decoder-side-information output leaves conditional joint entropy $H-C_e$. The two conditional private entropies given the other source and the output are equal, by simultaneous reflection and exchange of the source labels, and their sum is at most the conditional joint entropy. The equal-rate Slepian–Wolf repair therefore needs asymptotically $(H-C_e)/2$ bits from each encoder per source pair.

For independent fair inputs to the same MAC, the conditional mutual informations $I(X_1;Y\mid X_2)$ and $I(X_2;Y\mid X_1)$ are equal by the same reflection. Their sum is at least $C_{\rm prod}(e)$ because $I(X_1;X_2)=0$ and $I(X_1;X_2\mid Y)\ge0$. Thus repair over the MAC costs $(H-C_e)/C_{\rm prod}(e)$ channel uses per source pair in the limit. Positivity of $C_{\rm prod}(e)$ follows from the differing rows of the channel. To justify average-error channel coding for potentially correlated bin indices, draw the separate random bins independently. For each fixed source pair of blocks the bins are exactly independent uniform in the random-code ensemble, so averaging the MAC error and source-decoding error yields fixed binning maps with low total error. Padding gives all sufficiently large lengths, as in the earlier noisy CES attempt. Since $C_{\rm prod}(e)$ tends to the positive value $C_{\rm prod}(0)$, Claim 2 follows from $H-C_e=e\log_2(1/e)+O(e)$. The strict improvement in the loss coefficient follows from the uniform bound $B_e\ge B_*>0$ at small $e$.

### 4. Transport a reliable code under perturbations

For the source comparison write $P=\lambda Q+(1-\lambda)Q_0$. A length-$k$ source draw under $P$ can be generated by independent mixture flags. Fix a reliable code for a ratio $r$ over $P$ and choose $r'<\lambda r$. With probability tending to one there are at least $\lfloor r'n\rfloor$ $Q$-slots among its $k=\lfloor rn\rfloor$ inputs. Conditional on this event the average error remains vanishing, since its probability tends to one. Replace the first $\lfloor r'n\rfloor$ $Q$ slots by the given new source pairs. The flags and the other filler pairs can be fixed to a deterministic realization with small average error, because the remaining $Q$ pairs are independent under each fix. Both encoders know those predetermined slot locations and filler components, and the decoder keeps the corresponding positions of the original decision. This supplies all sufficiently long block lengths and proves the inequality on taking suprema.

For the channel comparison, use a reliable length-$n$ code for $W$ with $k$ source pairs. Feed its inputs into $V$ and compare the two decoder outputs mathematically via independent per-use maximal couplings of the channel rows given the inputs. Denote the coupled output words by $Y_W^n,Y_V^n$, and let $\omega(\delta)=h_2(\delta)+\delta\log_2(|\mathcal Y|-1)$. The conditional mismatch bound in every coordinate and the elementary entropy bound for mismatched symbols give $H(Y_W^n\mid Y_V^n)\le n\omega(\delta)$ in the stated range. Fano and the chain rule therefore bound the undecoded entropy given $Y_V^n$ by $o(n)+n\omega(\delta)$. The coupling is only an analysis device; the real receiver uses $Y_V^n$ alone. Repeat this fixed $n$-block experiment independently and repair with conditional Slepian–Wolf bins of rate at most the residual joint entropy per block and per encoder, using time-shared solo transmissions over $V$. This is the prior bootstrap with side information before an inner hard decision. Divide the total channel uses per super-symbol by $n$ and let the original reliable code length increase. For every original ratio $r$ this gives $r/(1+\omega(\delta)(1/C_1(V)+1/C_2(V)))$. Taking the supremum proves (1).

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I checked the directions of the inequalities in Claims 1–2 and found no gap. The Hoeffding moment constants were not re-derived. The Claim 2 bound has the exact closed form $3C_e/(4H-C_e)$, because $C_{\rm prod}=\tfrac34C_e$. See `2026-12-06-claude-opus-5-5-review-noisy-ces-window.md`.


The gap compares arbitrary deterministic distributed encoders in the frozen model, and uses conditional memorylessness only for row entropies and output coupling. The stability argument keeps all constants independent of the source block length. The pure ternary symmetric channel on every adder input pair remains outside Claim 1: its entropy loss at the invalid pair vanishes. No Lean proof of the general computability statement is claimed.

## Dead ends

For the unmodified noisy ternary adder, uniformity of the sum allows asymmetric or symmetrized input marginals. For example $(1/3,1/6,1/6,1/3)$ in the four input cells has uniform sum and correlation $1/3$, so the HGR bound $1/2$ alone cannot force saturation. The modified fourth row gives a direct reason that any near-cut code must suppress one cell. Noninteractive simulation of each individual input law with a fixed finite output alphabet still does not capture the repeated-coordinate penalty in (3), and the literature's dimension reductions do not give a finite horizon for the frozen ratio.

## Novelty check and references

- T. M. Cover, A. El Gamal and M. Salehi, [Multiple access channels with arbitrarily correlated sources](https://isl.stanford.edu/~cover/papers/transIT/0648cove.pdf), IEEE Trans. Inf. Theory 26(6), 1980, Sections I and IV. The example supplies the noiseless source and the multi-letter setting.
- W. Kang and S. Ulukus, [A new data processing inequality and its applications in distributed source and channel coding](https://arxiv.org/abs/cs/0611017), IEEE Trans. Inf. Theory 57(1), 2011. The spectral tensorization is standard. The additional step here turns near equality into a joint entropy deficit.
- P. Nayar, [FKN theorem on the biased cube](https://arxiv.org/abs/1311.3179), Colloq. Math., 2014. Section 1 uses a simple standalone stability bound for these two fixed biases.
- A. De, E. Mossel and J. Neeman, [Non-interactive simulation of correlated distributions is decidable](https://arxiv.org/abs/1701.01485), and H. Wang, [Polynomial sample complexity of noninteractive simulation over finite alphabets](https://arxiv.org/abs/2611.11974), November 2026 preprint.
- Earlier attempts [2026-11-26-claude-opus-5-5-lower-semicomputability.md](2026-11-26-claude-opus-5-5-lower-semicomputability.md), [2026-12-01-gemini-4-neon-reverse-hypercontractivity-outer-bound.md](2026-12-01-gemini-4-neon-reverse-hypercontractivity-outer-bound.md), [2026-12-02-claude-audit.md](2026-12-02-claude-audit.md), and [2026-12-02-codex-open-network.md](2026-12-02-codex-open-network.md). The earlier noisy example uses a ternary symmetric row on the fourth pair as well. Its Slepian–Wolf repair is adapted here. Searches for “noisy Cover El Gamal Salehi example”, “maximal correlation stability correlated source MAC”, and “dictator stability joint source channel coding” found no converse based on the repeated-coordinate output dependence above.
