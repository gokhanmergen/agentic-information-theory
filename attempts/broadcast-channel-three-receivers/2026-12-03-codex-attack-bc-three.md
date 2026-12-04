---
problem: broadcast-channel-three-receivers
date: 2026-12-03
attempter: codex-attack-network-review
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I solve the noise-coupling optimization for the strongest sum-rate converse obtained by allowing all three receivers to cooperate on the parity broadcast channel. The optimum is an explicit even-parity noise law whenever no receiver can be simulated from the other two independent noisy projections. I also make the established UM separation stable under arbitrary small changes to the marginal channels, and recover the entire saturated-receiver face when the parity receiver has no noise.

## Approach

The earlier cost-free UM disproof already applies to the frozen region. I checked its dependence on the fixed independent output coupling and the numerical slack. For the operational sum-rate question, I tried minimizing the cooperative channel capacity over arbitrary couplings. The parity constraint makes the conditional-entropy optimization a four-state Gibbs problem in each parity class. For the separation, the certificate uses a nonnegative linear combination of packing bounds, so perturbing the marginal channels only changes the terms in its objective.

## Claims

Let $Y_1=X_2\oplus X_3\oplus N_1$ and $Y_i=X_i\oplus N_i$ for $i=2,3$. The marginals of the noises are $\operatorname{Bernoulli}(p_i)$ with $0\le p_i\le1/2$. Write $h=h_2$ and $p\star q=p+q-2pq$.

1. **[proved]** If $p_i<p_j\star p_k$ for all three choices of distinct $i,j,k$, the best cooperating-receiver upper bound on operational sum capacity, over all joint output kernels with these marginals, is
   $$
   C_{\rm sum}\le 2-H(q_0,q_1,q_2,q_3),\qquad
   q_0=1-\tfrac12(p_1+p_2+p_3),\quad
   q_i=\tfrac12(p_j+p_k-p_i).
   \tag{1}
   $$
   The minimizing input-independent coupling is unique. It puts mass $q_0$ at $000$ and mass $q_i$ at the even word that is zero in position $i$. If some $p_i\ge p_j\star p_k$, the prior converse value $2-h(p_j)-h(p_k)$ is exact operationally. Together these cases solve the coupling optimization on the entire cube.
2. **[proved]** When $p_1=0$ and $0\le p_2,p_3<1/2$, the entire face $R_2=1-h(p_2)$ of operational capacity is
   $$
   \bigcup_{0\le t\le 1/2}
   \{(R_1,1-h(p_2),R_3):\ 0\le R_1\le h(t),\
       0\le R_3\le1-h(p_3\star t)\}.
   \tag{2}
   $$
   Every point of this face belongs to the frozen UM region.
3. **[proved]** The audited cost-free UM witness at $(p_1,p_2,p_3)=(3/100,13/100,13/100)$ remains a strict separation throughout the marginal row-total-variation neighborhood of radius $10^{-5}$. In particular, increase $P(Y_1=1|X_2=X_3=0)$ by $10^{-5}$, keep the other marginal rows, and make the outputs conditionally independent. This gives a rational separator with a receiver that has three distinct binary output rows.

## Details

### 1. Closed form for the coupling optimization

The [December 2 coupling attempt](2026-12-02-codex-open-network.md) reduces the strongest cooperating-receiver converse to $2-\max H(N|S)$, where $S=N_1\oplus N_2\oplus N_3$ and the maximum is over joint laws with the stated noise marginals. Given $S$, any two noise bits determine the third, so the conditional entropy here is exactly the earlier $H(N_2,N_3|S)$. To review the scope of that reduction, any fixed code has the same individual errors for all output couplings. Thus changing the coupling preserves the vanishing joint error criterion. Simultaneous translations of the two input bits and the corresponding three output projections preserve the three marginals. By convexity of point-to-point capacity as a function of the channel, averaging the four translated joint kernels cannot increase the capacity of the cooperating receiver. This gives an input-independent noise kernel. Its capacity is $2-H(N|S)$, since $(Y_2,Y_3,S)$ is equivalent to the joint output, and a uniform pair of input bits attains two bits of output entropy conditional on $S$.

If $p_i\ge p_j\star p_k$, couple $N_j,N_k$ independently and let $N_i=N_j\oplus N_k\oplus B$, with $B$ independent and chosen to give the desired $p_i$. At $p_j\star p_k=1/2$ take $B=0$. This gives $H(N|S)=h(p_j)+h(p_k)$. No coupling can exceed this value, by conditioning and subadditivity on the two bits $N_j,N_k$. Ordinary independent codes to those two receivers attain the corresponding sum.

In the strict remaining regime the $q_i$ in (1) are all positive and sum to one. The given identities make this even-parity coupling feasible. For distinct $i,j,k$,
$$
p_j\star p_k-p_i=2(q_iq_0-q_jq_k)>0.
$$
Set $t_i=\sqrt{q_jq_k/(q_iq_0)}$ and define $Z_s=\sum_{n:\oplus_l n_l=s}\prod_l t_l^{n_l}$. Each $t_i$ lies in $(0,1)$. Also $t_jt_k=q_i/q_0$, so the normalized product weights on the even class are exactly the $q$ law above. The partition functions satisfy
$$
Z_0-Z_1=(1-t_1)(1-t_2)(1-t_3)>0.
$$
For any competing law, Gibbs' inequality applied to each parity class with positive probability gives
$$
H(N|S)\le \sum_s P(S=s)\log_2 Z_s-\sum_i p_i\log_2 t_i
\le \log_2 Z_0-\sum_i p_i\log_2 t_i=H(q).
$$
Equality requires $S=0$ almost surely and agreement with the Gibbs distribution within that class. This proves optimality and uniqueness for input-independent couplings. For the established UM witness, $q$ in the order $000,011,101,110$ is $(171,23,3,3)/200$. Thus the earlier explicit coupling bound at the witness is the strongest possible among cooperative converse arguments of this form.

### 2. Saturated face with noiseless parity

The [December 3 saturated-face converse](2026-12-03-codex-wave-bc-three.md), Claim 1, gives (2) as an outer bound at $p_1=0$. It uses conditional Mrs. Gerber to infer $H(X_2^n|M_2)=o(n)$ at the saturated rate. Giving $(M_2,X_2^n)$ to the other two receivers costs $o(n)$ in total Fano rates. The remaining pair observes a noiseless bit and its $\operatorname{BSC}(p_3)$ version.

For the inner bound, take independent fair bits $X_2,A$, and take $E\sim\operatorname{Bernoulli}(t)$ independent of both. Set $X_3=A\oplus E$, $V_1=X_2\oplus X_3$, $V_2=X_2$, and $V_3=A$. Set every public and pairwise cloud constant. The three satellite auxiliaries are pairwise independent since the parity includes the independent fair bits. Their three-way mutual information is $1-h(t)$. Allocate bin rate $1-h(t)$ to $V_1$ and zero to the other two. This satisfies every covering inequality. Packing at receiver 1 has $I(V_1;Y_1)=1$, and packing at receivers 2 and 3 has $I(V_2;Y_2)=1-h(p_2)$ and $I(V_3;Y_3)=1-h(p_3\star t)$. The three private rate budgets are therefore exactly the corner in (2), including endpoints in the non-strict formulation. This construction appeared in the noiseless-parity dead end of [the cost-free UM disproof](2026-12-01-gemini-4-neon-cost-free-coset-disproof.md). The newer saturation converse yields its capacity optimality on the entire face. Operational achievability also follows by taking the closure of the strict region, using the feasible positive-capacity perturbation in the catalog note.

### 3. Stability of the UM separation

Use the exact weight vector $\alpha=(1/C_1,10/C_2,1/C_2)$ at the established witness $W$, where $C_1=1-h(3/100)$ and $C_2=1-h(13/100)$. Let $\widetilde W$ have the same input and receiver output alphabets, and let $\delta_i$ be the largest row total variation between its $i$th marginal and the old one. Suppose $\delta_i\le 10^{-5}$. For any single-use law of the input and auxiliaries, couple the two binary outputs at receiver $i$ given the input with mismatch probability at most $\delta_i$. For any auxiliaries $A,D$ this bounds
$$
|I(A;Y_i|D)-I(A;\widetilde Y_i|D)|\le h(\delta_i).
\tag{3}
$$
In fact their difference is $I(A;Y_i|\widetilde Y_i,D)-I(A;\widetilde Y_i|Y_i,D)$, and both terms lie in $[0,h(\delta_i)]$ by conditional Fano. The same argument works with the $n$-letter outputs for any block encoder, multiplying the bound by $n$, since each coordinate can be coupled with at most the same mismatch and $H(Y_i^n|\widetilde Y_i^n)\le\sum_t H(Y_{it}|\widetilde Y_{it})$.

For the operational lower bound, take an $n$-letter encoder from a reliable code on $W$ and treat the three old uniform messages as independent inputs to an $n$-letter channel, with each receiver observing its full $n$-letter output. Independent random codebooks over repetitions of this channel, with each receiver treating the other inputs as noise, achieve the three rates $I(M_i;\widetilde Y_i^n)/n$ in the limit. Explicitly, the transmitted input triple and the actual output are jointly i.i.d. across repetitions in the ensemble average. The incorrect codewords of receiver $i$ are independent of that output, so ordinary point-to-point packing and a union bound give the three rates simultaneously. Fix deterministic codebooks after averaging. For fixed $n$, unused channel symbols at a prescribed total length cost less than $n$ uses and do not change the asymptotic rate. The achievable rates on $W$ approach its operational closure, and Fano and (3) give that the support of $\widetilde W$ is at least the old operational witness value minus $\sum_i\alpha_i h(\delta_i)$.

On the UM side apply the exact linear combination of packing and covering inequalities in Claim 3 of the [cost-free UM disproof](2026-12-01-gemini-4-neon-cost-free-coset-disproof.md). Its load-bearing coefficients were checked independently in [the December 2 audit](2026-12-02-claude-audit.md). The total of the nonnegative packing multipliers at receiver $i$ is exactly $\alpha_i$. Each packing right side changes by at most $h(\delta_i)$ when passing from $\widetilde W$ back to $W$, by (3). Covering right sides depend only on the auxiliary law and do not change. Thus the previous upper bound $11.028$ on the linear combination of right sides for $W$ gives an upper bound of $11.028+\sum_i\alpha_i h(\delta_i)$ for every feasible $\widetilde W$ rate, independently of auxiliary cardinalities. Closure and convexification preserve the inequality.

The old witness exceeds $11.0403$ by the audited interval certificate. Also $C_1>4/5$ and $C_2>2/5$, so $\sum_i\alpha_i<29$. For $\delta_i\le10^{-5}$, $h(\delta_i)\le h(10^{-5})<19/10^5$, using $h(x)\le x\log_2(e/x)$ and $10^5<2^{17},e<4$. The two support shifts thus total less than $2\cdot29\cdot19/10^5=0.01102$. The remaining gap exceeds $11.0403-11.028-0.01102=0.00128$. In the perturbed example the first receiver's marginal rows have probabilities $3/100+10^{-5},3/100,97/100$ for output 1. An input-independent binary noise added to any binary input function gives at most two rows, so this witness falls outside that description.

## Verification

The previous cost-free disproof uses the repaired frozen UM constraints, as checked in the independent audit and the solution module. The new coupling and face results concern the same private-message operational region. The stability proof uses the stronger audited mathematical support bound $11.028$ from the older attempt rather than the weaker $11.035$ in the existing Lean theorem. Its additional rational inequalities can be checked as follows.

```python
from fractions import Fraction as Q

def entropy_lt(m, n, a, b):
    return n ** (n * b) < 2 ** (n * a) * (m**m * (n-m)**(n-m)) ** b

assert entropy_lt(3, 100, 1, 5)
assert entropy_lt(13, 100, 3, 5)
p = [Q(3, 100), Q(13, 100), Q(13, 100)]
q = [1 - sum(p) / 2] + [(sum(p) - 2 * v) / 2 for v in p]
assert q == [Q(171, 200), Q(23, 200), Q(3, 200), Q(3, 200)]
assert 10**5 < 2**17
assert Q('11.0403') - Q('11.028') - 2 * 29 * Q(19, 10**5) == Q('0.00128')
```

## Dead ends

The minimizing cooperative entropy is a point-to-point bound. In the strict comparison regime, its optimizing noise coupling does not simulate the three individual decoders at rates approaching that bound, so (1) gives no matching sum-capacity code there. In the saturated face with positive parity noise, the earlier coset construction requires $p_1\star t\le p_2$, and the placement of the entire covering cost at the parity receiver in (2) then loses rate. This attempt does not characterize the remaining segment. The robust family establishes failure of the specific UM region, which is the stated question, while the general operational region stays open.

## Novelty check and references

- The earlier [catalog repair](2026-11-26-claude-opus-5-5-useless-receiver-catalog-error.md) concerned a smaller Marton-like region. The [cost-free UM disproof](2026-12-01-gemini-4-neon-cost-free-coset-disproof.md) and its [audit](2026-12-02-claude-audit.md) concern the full region. The [coupling attempt](2026-12-02-codex-open-network.md) gives the finite entropy optimization and evaluates one feasible coupling at the witness. The [saturated-face attempt](2026-12-03-codex-wave-bc-three.md) gives the outer face and a matching part with positive parity noise.
- A. Padakandla and S. S. Pradhan, [Achievable Rate Region for Three User Discrete Broadcast Channel Based on Coset Codes](https://arxiv.org/abs/1207.3146), IEEE Trans. Inf. Theory, 2018, gives the full UM region in its unstructured coding comparison and the cost-constrained coset examples. The present argument reuses the existing cost-free proof and asks how far its separation and the operational converses extend.
- M. Huang, Y. Liu, and Y. Liu, [Sub-optimality of Marton's Inner Bound for the Two-Receiver Broadcast Channel](https://arxiv.org/abs/2608.19869), 2026, concerns a two-receiver mechanism. The witness and its perturbation here use all three receivers and rely on the existing independent certificate. I searched for exact parity-noise coupling entropy, optimized cooperative converses for the three-user additive broadcast channel, and UM perturbation around the four-input witness, and found no counterpart to the closed form (1) or the explicit robustness bound.
