---
problem: multi-receiver-wiretap-channel
date: 2026-12-03
attempter: codex-attack-multi-wiretap
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a generic finite channel to Eve, the conditional independence constraint in the published Chia–El Gamal inner bound prevents both private auxiliaries from conveying input information in the same cloud. General capacity computability reduces effectively to positive rational channels with this generic property. I also obtain an exact common secrecy capacity formula for conditionally independent parallel channels with a public state at Eve, and a binary-input separation from the basic common-prefix inner bound.

## Approach

The conditional distributions of the two private auxiliaries given Eve's output are mixtures, with mixing weights equal to Eve's posterior on the input. A rank-one test on their joint kernels is a quadratic polynomial in the posterior. If the observed quadratic evaluations span the full space, independence holds for every possible prior. A line segment of rank-one probability matrices must have a common marginal on one side. Separately, for parallel subchannels I use independent private randomization across the components, conditioned on the common message and then on Eve's selector or state.

## Claims

1. **[proved]** Let \(k=|\mathcal X|\). For each Eve symbol \(z\), set \(w_z=(W_Z(z\mid x))_{x\in\mathcal X}\). Suppose the matrices \(w_z w_z^\top\) span the space of real symmetric \(k\times k\) matrices. Then in the published Chia–El Gamal Theorem 1, at every positive-mass cloud value \(u\), either \(V_1\) or \(V_2\) is independent of \(X\) conditional on \(V_0=u\). The Chia–El Gamal achievable value under this span hypothesis can be optimized using only one active private auxiliary per cloud.
2. **[proved]** The frozen rational computability question is equivalent to uniform arbitrary-precision computation on strictly positive rational channels with the quadratic span property in Claim 1. This is a reduction; it supplies no general upper algorithm for that restricted family.
3. **[proved]** Let \(X=(X_1,\ldots,X_k)\), with a full product input alphabet, and let legitimate receiver \(j\) observe a DMC on \(X_j\) only. Eve sees a fresh independent state \(S\) and a tuple \(Z_1,\ldots,Z_k\) whose conditional channel given \(S=s,X=x\) factors as \(\prod_j W_{s,j}(z_j\mid x_j)\). Then the common secrecy capacity equals the minimum of the single-receiver secrecy capacities for \(X_j\to(Y_j,(S,Z_j))\). This includes a two-receiver example with noiseless binary coordinate observations, Eve seeing one flagged coordinate drawn fairly, one-letter common-prefix bound zero, and capacity \(1/2\) bit per use.
4. **[proved]** Even with binary input and binary legitimate outputs, the one-letter common-prefix bound in the problem can be zero at a rational channel with common secrecy capacity strictly greater than \(1/125\) bit per use. For the particular complementary click channels used in this example, the stronger published Chia–El Gamal value is exactly one quarter of the single-receiver wiretap capacity with the two legitimate output channels playing the roles of Bob and Eve. This last value is positive; the binary example does not establish separation from the stronger inner bound.

## Details

### 1. Quadratic rank-one rigidity

Published Chia–El Gamal Theorem 1 uses the admissibility inequality
\[
 I(V_1,V_2;Z\mid V_0)
 \le I(V_1;Z\mid V_0)+I(V_2;Z\mid V_0)-I(V_1;V_2\mid V_0).
\]
The chain rule rewrites this exactly as \(I(V_1;V_2\mid V_0,Z)=0\). The time-sharing variable in that theorem is conditionally independent of the private variables and \(X\) given the cloud, so the same pointwise condition applies.

Fix a cloud of positive probability with input law \(p\) and put \(A_x(a,b)=P(V_1=a,V_2=b\mid X=x,V_0=u)\) on its support. For each \(z\), the unnormalized conditional matrix
\[
 \sum_x p_x w_z(x) A_x
\]
has rank at most one. Each two-by-two minor is a homogeneous quadratic in \(w_z\). Its restriction to the support of \(p\) vanishes at all the corresponding restricted \(w_z\), so it is identically zero, because their quadratic forms span by restriction from the full symmetric-matrix space. Multiplication by nonzero \(p_x\) is invertible on this space. Thus all mixtures \(\sum_x t_x A_x\) over that support have rank one, including each \(A_x\).

Write each \(A_x=a_x b_x^\top\) as the product of its probability marginals. A mixture of two such matrices with weights strictly between zero and one is a product exactly when \(a_x=a_{x'}\) or \(b_x=b_{x'}\), since its difference from the product of its mixed marginals is the weight product times \((a_x-a_{x'})(b_x-b_{x'})^\top\). If two \(a_x\) differ, their \(b_x\)'s equal some common vector. For any other \(x''\), its \(a_{x''}\) differs from at least one of that pair. Therefore its \(b_{x''}\) equals the same vector. If no two \(a_x\)'s differ, the first marginal is constant. This proves Claim 1. Conversely assigning a constant inactive variable in each cloud meets the published condition. An inactive variable independent of \(X\) conditional on the cloud contributes zero to both information terms for its receiver, so it can be replaced by a constant there without changing the rate.

For binary input, the span hypothesis just says that Eve's nonzero likelihood columns give three distinct ratios on the real projective line. Equivalently, under any full-support prior Eve gives at least three distinct posterior input probabilities. This follows because a nonzero homogeneous quadratic in two variables has at most two distinct projective zeros.

### 2. Effective restriction of the general question

The regularized common secrecy formula from the compound coding theorem gives the normalized supremum of \(\min_i I(V;Y_i^n)-I(V;Z^n)\). It applies to the operational model in the frozen question by giving the two compound states the same Eve marginal. The union bound equates the joint receiver error requirement to the two separate vanishing error requirements.

Suppose two channels on the same alphabets differ by total variation at most \(\delta\) in each input row. For a one-coordinate output alphabet of size \(m\), define
\[
 b_m(\delta)=h_2(a)+a\log_2(m-1),\quad a=\min(\delta,1-1/m)
\]
for \(m\ge2\), and \(b_1=0\). Under a fixed prefix and input law, replace the channel at one coordinate of an \(n\)-block while leaving the others fixed. Couple the affected output letter given the input so its mismatch probability is at most \(\delta\). All other letters and the prefix can be the same. The conditional entropy of the changed letter given the others, with or without the prefix, changes by at most \(b_m(\delta)\), via the chain rule and the one-letter Fano bound for the coupled pair. Therefore the normalized difference of the two secrecy expressions after changing all coordinates is at most
\[
   2\max_i b_{|\mathcal Y_i|}(\delta)+2 b_{|\mathcal Z|}(\delta).
\]
This bound is uniform in blocklength, input law and prefix. Taking suprema gives the same modulus for the capacity.

Pad the Eve alphabet with zero-probability symbols to contain \(k(k+1)/2\) designated symbols. Padding preserves capacity. Construct one rational positive channel \(W_1\) with the required span by taking Eve likelihood columns proportional to the vectors \(e_i,e_i+e_j\) for \(i<j\) and zeros in any remaining slots, and then mixing with a sufficiently small rational amount of an input-independent fully positive Eve law. Before mixing, each row sums to the same number \(k\) and the \(k(k+1)/2\) designated squared columns are linearly independent. After mixing, check their determinant by rational arithmetic. Continuity makes the check succeed for a sufficiently small positive rational mixing weight. Take both Bob outputs independent uniform in \(W_1\). For the given padded rational \(W\), the designated determinant of \((1-t)W+tW_1\) is polynomial in \(t\) and nonzero at \(t=1\). Thus testing successive sufficiently small positive dyadic \(t\) finds a strictly positive rational channel with the span. The computable uniform modulus controls the capacity error. The restricted oracle therefore gives a halting arbitrary-precision algorithm for the general instance, and the converse restriction is immediate. Bisection using gap decisions gives arbitrary precision, and comparing a sufficiently accurate estimate with the threshold gives the reverse direction in the frozen decision convention.

### 3. Parallel product with state at Eve

For any joint encoder, receiver \(j\) and the projected eavesdropper \((S,Z_j)\) see a code for the \(j\)-th single-receiver channel, with a marginal stochastic encoder for \(X_j^n\). Reliability is inherited, and leakage after Eve projection can only decrease. So the common rate is at most the minimum of those capacities.

For achievability, take one strong-secrecy code for each projected wiretap channel at a common rate below the minimum, using independent encoder randomness across \(j\) conditional on the common message. Strong secrecy for the memoryless single-receiver case is available at the classical Csiszár–Körner rate. The receiver union error tends to zero. Given \(M,S^n\), the Eve components are independent by factorization. Thus subadditivity of their entropy given \(S^n\), and additivity given \(M,S^n\), give
\[
 I(M;S^n,Z_1^n,\ldots,Z_k^n)
   \le\sum_j I(M;S^n,Z_j^n),
\]
using independence of \(M\) and \(S^n\). Every term tends to zero. This proves the formula for arbitrary component legitimate channels, including those not ordered with respect to their projected Eve.

For the two noiseless binary coordinate streams and fair selection, let \(Z_j\) be the selected coordinate symbol when \(S=j\), and an erasure otherwise. Each projected channel then has secrecy capacity \(1/2\), the noiseless versus flagged erasure case, by its conditional entropy converse and ordinary wiretap coding. Eve's mutual information for any one-letter prefix, even conditioned on a time-sharing variable, is the mean of the two legitimate values because the selector is independent. Hence their minimum minus Eve's value is nonpositive. A constant prefix attains zero. This simple channel also has an explicit two-use witness: send \(X^{(1)}=(K_1,K_2)\), \(X^{(2)}=(K_1\oplus V,K_2\oplus V)\) with independent fair \(V,K_1,K_2\). Each receiver learns \(V\). Eve learns it exactly when the two independent selectors agree and obtains no information otherwise. The resulting rate is \(1/4\) per use.

### 4. Binary-input separation and the stronger inner bound on that channel

Let \(E_j\) click with probability \(2/3\) if \(X=j\), and otherwise output no click. Bob \(i\) sees \(E_i(X)\) for \(i=0,1\). Eve sees \((J,E_J(X))\) with independent fair \(J\). Conditional independence of the three channel noises is one realization of these marginals. Again the one-letter bound is zero by the average identity.

On two uses take fair \(X_1\) independent of \(V\), \(\Pr(V=0)=3/4\), and \(X_2=1\oplus X_1\oplus V\). Compare with the unflipped second bit in the prior [compound wiretap attempt](../wiretap-channel-compound-secrecy/2026-12-03-codex-attack-compound-wiretap.md). In the unflipped case, each matched selector gives the same mutual information \(I_{\mathrm{same}}\) and each mismatched selector gives \(I_{\mathrm{mixed}}\). Flipping the second input interchanges these cases, since \(E_j(1-x)=E_{1-j}(x)\) as channel rows. Thus both Bobs get \(I_{\mathrm{mixed}}\) and Eve gets their average with \(I_{\mathrm{same}}\). The rate certificate is
\[
 \frac14(I_{\mathrm{mixed}}-I_{\mathrm{same}})
 =\frac1{144}\log_2\frac{3^{72}}{2^4 5^{30}7^{14}}>1/125,
\]
from the exact \(2\times4\) integer probability tables in the cited attempt. This finite prefix gives an achievable rate by treating two uses as a super-letter and applying the ordinary common-prefix wiretap coding theorem. No compound variation of Eve across blocks is involved.

For the stronger bound, Eve's four likelihood columns contain the two coordinate axes from the click outputs and a non-axis column from a no-click output, giving full span. In any cloud where both input symbols have positive probability, exactly one type of private layer is needed by Claim 1. Clouds with deterministic input contribute no private layer. The sum of the two cloud terms \(I(V_0;Y_i\mid Q)-I(V_0;Z\mid Q)\) is zero by the average identity. In any cloud with receiver \(i\)'s private layer active, its increment is \(\frac12[I(V_i;Y_i)-I(V_i;Y_{1-i})]\) under that conditional law. This is at most one half the classical single-receiver secrecy capacity \(C_{\rm dir}\) of \(X\to(E_i(X),E_{1-i}(X))\). The two directions have equal capacities by flipping the input. The minimum of the two Chia–El Gamal terms is at most half their sum, hence at most \(C_{\rm dir}/4\).

For the reverse direction, mix a maximizing directional prefix on a first cloud with its mirrored input-flip copy on a second cloud, using equal weights and the appropriate single active layer in each. The cloud output mutual informations at the two Bobs are equal by symmetry, hence each equals Eve's and the cloud differences are zero. Each receiver now gets the increment \(C_{\rm dir}/4\). The supremum gives the claimed equality. For example \(C_{\rm dir}>0\) because for sufficiently small input probability \(p\) of a click-eligible input in \(E_i\), \(I(X;E_i(X))\) has a positive term of order \(p\log(1/p)\) and the other output's information is only \(O(p)\).

## Verification

I checked the rank-one quadratic condition also on strict subsets of the input alphabet, the exact Chia–El Gamal time-sharing constraint in the published version, the signs of the common-prefix composition, and the transfer from the compound coding formula to the frozen receiver union criterion. The integer probability tables used in Claim 4 are replayable from the cited prior attempt. This is a mathematical result about a restricted channel family and inner bounds. It neither proves nor refutes the general computability statement.

## Dead ends

The span argument sharply simplifies the published inner bound on a dense family, but it does not force operational optimality of that bound. The binary parity code separates the basic common-prefix bound; the stronger inner bound is positive on the same example. The parallel achievability uses conditional product Eve observations, and the leakage inequality need not hold for an arbitrary Eve coupling. The effective continuity reduction gives no blocklength cutoff.

## References

- Prior [deterministic outputs and matchings](2026-12-02-codex-open-quantum.md) and [compound selector construction](../wiretap-channel-compound-secrecy/2026-12-03-codex-attack-compound-wiretap.md).
- Y.-K. Chia and A. El Gamal, “Three-receiver broadcast channels with common and confidential messages,” *IEEE Trans. Inf. Theory*, vol. 58, no. 5, pp. 2748–2765, 2012. [Published text](https://isl.stanford.edu/~abbas/papers/3-Receiver%20Broadcast%20Channels%20with%20Common%20and%20Confidential%20Messages.pdf)
- I. Bjelaković, H. Boche, and J. Sommerfeld, “Secrecy results for compound wiretap channels,” *Probl. Inf. Transm.*, 2013. [Author text](https://arxiv.org/abs/1106.2013)
- I. Csiszár and J. Körner, “Broadcast channels with confidential messages,” *IEEE Trans. Inf. Theory*, vol. 24, no. 3, pp. 339–348, 1978.
- Y. Liang, G. Kramer, H. V. Poor, and S. Shamai, “Compound wiretap channels,” *EURASIP J. Wireless Commun. Netw.*, 2009. [Published text](https://doi.org/10.1155/2009/142374)

I searched “binary input common confidential message Chia El Gamal Marton independence,” “common message wiretap broadcast parallel channels shared eavesdropper state,” and “wiretap broadcast secrecy zero single letter common prefix.” The published Chia–El Gamal example already separates their stronger inner bound from the basic prefix on a product input alphabet, so Claim 4 claims only the explicit binary-input version and the stronger bound evaluation. I did not find the quadratic-span rigidity or the consequent effective restriction in these sources.
