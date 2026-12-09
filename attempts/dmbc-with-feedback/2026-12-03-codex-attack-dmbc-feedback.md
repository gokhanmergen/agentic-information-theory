---
problem: dmbc-with-feedback
date: 2026-12-03
attempter: codex-attack-dmbc-feedback
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The feedback capacity region of the finite-group additive generalized Dueck channel has an exact single-letter formula for arbitrary joint noise laws. A common description of past noises achieves the region, and a feedback converse extracts a test description with the same rate budget from the common output and past history. The formula classifies strict sum gains, gives an exact conditional Wyner common-information threshold for attaining the cooperative sum, and supplies a uniform algorithm on this additive subclass.

## Approach

I first examined whether the existing finite-strategy formula and quantitative strong converse give a computable upper approximation to the feedback sum-capacity. Dividing a long feedback strategy into blocks introduces a message-dependent feedback history at every block boundary. Conditioning on that history changes both the private-message law and the receiver side information, so an upper bound based on the existing independent-auxiliary block formula requires an additional argument.

I then studied the additive generalized Dueck model. Both receivers learn the common noise after decoding the common component's input sequence. Delayed descriptions can use that noise as decoder side information. A sufficient statistic can retain all predictive information about the other private noise at a lower description rate than that of the private noise itself.

## Claims

Fix finite abelian groups \(G_0,G_1,G_2\), and let \(Z=(Z_0,Z_1,Z_2)\) have an arbitrary joint law, sampled independently at each use and independently of the current input. For input \((X_0,X_1,X_2)\in G_0\times G_1\times G_2\), both receivers observe \(Y_0=X_0+Z_0\) and receiver \(i\) also observes \(Y_i=X_i+Z_i\), \(i=1,2\). The transmitter has strictly causal noiseless feedback of both receivers' outputs. There are two private messages. Write, in bits,
\[
c=\log_2|G_0|-H(Z_0),\qquad B_i=\log_2|G_i|-H(Z_i\mid Z_0),\qquad J=I(Z_1;Z_2\mid Z_0).
\]
For \(b_1,b_2,d\ge0\) let \(\mathcal P(b_1,b_2,d)\) consist of nonnegative rate pairs dominated by some \((b_1+s_1,b_2+s_2)\) with \(s_1,s_2\ge0\) and \(s_1+s_2\le d\).

1. **[proved]** The no-feedback region is \(\mathcal P(B_1,B_2,c)\). The feedback region obeys the individual bounds \(R_i\le B_i+c\) and the sum bound \(R_1+R_2\le B_1+B_2+c+J\). For any finite deterministic description \(T=f(Z_0,Z_1,Z_2)\), put \(h=H(T\mid Z_0)\) and \(g_i=I(T;Z_i\mid Z_0)\). Whenever \(0\le a\le1\) and \(ah\le c\), the feedback region contains
   \[
   \mathcal P(B_1+ag_1,B_2+ag_2,c-ah).
   \]

2. **[proved]** For \(i\ne j\), let \(T_i\) be the conditional probability vector \(P_{Z_j\mid Z_i,Z_0}(\cdot\mid Z_i,Z_0)\), and \(t_i=H(T_i\mid Z_0)\). Put \(t=\min(t_1,t_2)\). If \(J>0\), then
   \[
   J\min(1,c/t)\ \le\ C_{\rm FB,sum}-C_{\rm NF,sum}\ \le\ \min(c,J).
   \]
   Consequently there is a strict gain exactly when \(c>0\) and \(J>0\). If \(c\ge t\), the cooperative sum bound is attained. If \(c\ge\max(t_1,t_2)\), the individual and cooperative sum bounds in Claim 1 give the entire feedback region.

3. **[proved]** Suppose \(K=k_1(Z_0,Z_1)=k_2(Z_0,Z_2)\) almost surely, and write \(k=H(K\mid Z_0)\). When \(c\le k\), the feedback region is the rectangle \(0\le R_i\le B_i+c\). If additionally \(Z_1,Z_2\) are conditionally independent given \((Z_0,K)\), then the cut bounds give the entire region for every \(c\), and the feedback sum gain is exactly \(\min(c,k)\).

4. **[proved]** In the binary model, let \(\Pr(Z_0=1)=1/8\). Given \(Z_0=0\), take independent fair \(Z_1,Z_2\). Given \(Z_0=1\), take a doubly symmetric binary pair with disagreement probability \(1/4\). All eight noise atoms are positive. The exact feedback region is the cut region in Claim 1, and the exact sum-capacity is \(1-h_2(1/8)+(1-h_2(1/4))/8\) bits. The no-feedback sum is \(1-h_2(1/8)\). Both joint noise entropies \(H(Z_0,Z_i)\) exceed one, so the entropy condition of Shayevitz–Wigger's binary capacity theorem fails.

5. **[proved]** For every finite stochastic test law \(P_{U|Z_0,Z_1,Z_2}\) with \(r:=I(U;Z_1,Z_2\mid Z_0)\le c\), the feedback region contains
   \[
   \mathcal P(B_1+I(U;Z_1\mid Z_0),B_2+I(U;Z_2\mid Z_0),c-r).
   \]
   In particular the cooperative sum bound is attained when
   \[
   c\ \ge\ C_{\rm W}(Z_1;Z_2\mid Z_0)
   :=\min_{U:\, Z_1\perp Z_2\mid(U,Z_0)} I(U;Z_1,Z_2\mid Z_0).
   \]
   This threshold can be strictly smaller than both deterministic thresholds in Claim 2. For binary \(Z_0\sim\mathrm{Bern}(1/8)\) independent of a doubly symmetric private-noise pair of disagreement probability \(3/8\), the feedback sum is exactly \(1-h_2(1/8)+1-h_2(3/8)\), although \(c<\min(t_1,t_2)=1\).

6. **[proved]** The union in Claim 5 is exactly the feedback capacity region for every finite-group additive generalized Dueck channel in scope. In particular,
   \[
   C_{\rm FB,sum}=B_1+B_2+c+J-
      \min_{U:\,I(U;Z_1,Z_2\mid Z_0)\le c} I(Z_1;Z_2\mid U,Z_0).
   \]
   The cooperative sum is attained if and only if \(c\ge C_{\rm W}(Z_1;Z_2\mid Z_0)\). The region and sum-capacity are uniformly computable for rational channels in this subclass.

7. **[proved]** The exact description formula extends to \(k\ge2\) receivers observing the same \(Y_0\) and respective private \(Y_i\). Let \(r=I(U;Z_1,\ldots,Z_k\mid Z_0)\), \(g_i=I(U;Z_i\mid Z_0)\), and use the same definitions of \(B_i,c\). The region is the union over tests \(r\le c\), with the nonnegative rates satisfying, for every nonempty receiver subset \(S\),
   \[
   \sum_{i\in S}R_i \le c-r+\sum_{i\in S}(B_i+g_i).
   \]
   The formula also holds for separate components \(Y_i=\phi_i(X_i,Z_i)\), including the common component, if each \(\phi_i(x_i,\cdot)\) is a bijection from the noise to the output alphabet and there is one input law per component under which \(\phi_i(X_i,z_i)\) is uniform for each noise symbol \(z_i\) in its marginal support. Use output alphabet sizes in the definitions of \(c,B_i\).

## Details

### 1. Cut bounds and causal coding with conditional descriptions

For an individual cut, Fano and the entropy chain rule bound \(nR_i\), up to \(o(n)\), by \(n(\log_2|G_0|+\log_2|G_i|-H(Z_0,Z_i))\). In the entropy conditioned on the messages, also condition on both receivers' past outputs. This determines the current channel input from the messages and the deterministic feedback encoder, leaving the fresh noise entropy exactly \(H(Z_0,Z_i)\). The cooperative sum cut uses all three observations at each use and the same reasoning, giving \(R_1+R_2\le\log_2|G_0G_1G_2|-H(Z_0,Z_1,Z_2)\). The two expressions are exactly the asserted bounds.

Without feedback, replace the joint law of the two private noises given \(Z_0\) by the product of their original conditional marginals. This preserves each receiver's channel law and each individual error probability for any no-feedback code. Vanishing joint error is equivalent to vanishing individual errors via the union bound. The cooperative cut on the modified channel bounds the original no-feedback sum by \(B_1+B_2+c\). The individual cuts are unchanged.

For achievability of the general feedback family, take a fixed number \(L\) of data blocks of length \(n\), followed by one block to deliver the last description. In each data block mark a scheduled fraction tending to \(a\) of the positions. Receiver \(i\)'s private component carries its fresh message using point-to-point codes on the marked and unmarked sets. These codes ignore feedback. The encoder learns the entire noise triple of the block from the outputs and its own inputs, using group subtraction. It compresses the marked data block's \(T\)-sequence conditional on the corresponding \(Z_0\)-sequence at rate arbitrarily close to \(ah\) per use of the original block. A typical set conditional on the side-information sequence gives a fixed-length conditional source code with probability of overflow tending to zero. The encoder and both decoders share this same side information once the latter decode the common component's input.

In the next block, a point-to-point code on the common component carries the description index along with the chosen extra parts of the two private messages, of total rate strictly below \(c\). Its maximal index error can tend to zero by expurgation at arbitrarily small rate slack. This handles the potentially nonuniform description index. The common codeword in each block is selected using messages and past noise only, so its current channel noise has the prescribed memoryless marginal. Both receivers see the identical \(Y_0\), decode that codeword and obtain the block's \(Z_0\) by subtraction. Common decoding goes first and needs neither a private decision nor a noise description. After decoding the next common codeword and receiving its description index, each receiver decompresses the preceding marked \(T\)-sequence using the preceding \(Z_0\).

On success of these operations, a private decoder can use \(Z_0\) on unmarked positions and \((Z_0,T)\) on marked positions. With such true side information \(S\), the private channel \(X_i\mapsto(Y_i,S)\) has uniform-input mutual information \(\log_2|G_i|-H(Z_i\mid S)\) by input independence of the noise. Thus its attainable private rate averaged over the two sets of positions is \(B_i+ag_i\). Error can be bounded by the sum of the private decoding errors with the true side information, the common decoding errors, and the conditional compression error probabilities. For fixed \(L\), this sum tends to zero with \(n\). The compressor can send a distinguished index on overflow without changing the fixed common alphabet. The encoder sends this index only after the corresponding data block finishes, so the construction obeys strict causality.

Taking \(L\) large absorbs the terminal-block rate loss. Strict inequalities are sufficient before closure. A side description with \(h=0\) is determined by \(Z_0\) and has \(g_i=0\); it can be omitted. If \(c=0\), use a fixed common input so that both receivers get \(Z_0\) directly, and use the two private point-to-point codes. If \(0<c=ah\), first reduce \(a\) slightly to make the source and channel slack positive and pass to the limit. For every target pair strictly inside the chosen achievable allowances, fix \(L\) with rate slack and let \(n\) tend through all integers. For an arbitrary total blocklength take \(n\) to be its length divided by \(L+1\), rounded down, and pad the remaining at most \(L\) uses. Restrict each independent message alphabet to the frozen floor-sized set. Averaging over uniformly sampled Cartesian subsets gives a restriction whose average joint error is no greater than before. Thus the argument supplies the frozen all-large-length achievability followed by closure. The case with no description, \(a=0\), also gives the no-feedback achievability.

### 2. Sufficient description threshold and strict gain

The posterior statistic \(T_i\) makes \(Z_i\) and \(Z_j\) conditionally independent given \((Z_0,T_i)\), by its definition. Since \(T_i\) is a function of \((Z_0,Z_i)\),
\[
I(T_i;Z_i\mid Z_0)=t_i,\qquad I(T_i;Z_j\mid Z_0)=J.
\]
Therefore \(J\le t_i\), and \(J>0\) permits the fraction \(a=\min(1,c/t_i)\). The total rates in Claim 1 then achieve \(B_1+B_2+c+aJ\). Choosing the smaller \(t_i\) proves the lower bound. The individual cuts bound the gain by \(c\) and the cooperative cut bounds it by \(J\). If \(J=0\) or \(c=0\), the whole no-feedback and feedback regions coincide by their matching cut polytopes.

When \(c\ge t_i\), choose \(T_i\) and \(a=1\) and allocate all remaining common rate \(c-t_i\) to user \(i\). This gives the cut-region corner \(R_i=B_i+c,\ R_j=B_j+J\). When both choices are feasible, these two corners are the endpoints of the cooperative face since \(c\ge J\). Time sharing fills the face and closing downward gives the entire cut region. For the original binary generalized Dueck model \(t_i\le H(Z_i\mid Z_0)\), and \(c\ge H(Z_i\mid Z_0)\) is equivalent to \(H(Z_0,Z_i)\le1\). Thus the sufficient-statistic condition for the two corners includes the prior condition. Using only the cheaper corner reduces the threshold for the exact sum.

### 3. Common conditional noise

The common-component assumption gives \(I(K;Z_i\mid Z_0)=k\) for both \(i\) and \(J\ge k\) by data processing. For \(0<c\le k\), take \(T=K\) and \(a=c/k\). Each receiver gains \(c\) in private rate, which fills the individual cut rectangle. The cooperative cut cannot tighten that rectangle because \(c\le J\). The case \(c=0\) follows from the preceding bounds.

Under conditional independence given \((Z_0,K)\) one has \(J=k\) by the mutual information chain rule and the fact that \(K\) is determined on each side. For \(c\ge k\), take \(T=K,a=1\) and allocate the leftover common rate. The resulting \(\mathcal P(B_1+k,B_2+k,c-k)\) is precisely the cut region. A statistic \(K\) of maximal entropy among the deterministic conditional common components can be obtained from the connected components of the bipartite support graph of the private pair for each \(Z_0\). Each conditional common component must be constant along the support edges and hence on each connected component.

### 4. Binary example and effective calculation

In Claim 4 the marginal private noise in each conditional state is fair, so \(B_i=0\). The statistics \(T_i\) are constant given \(Z_0=0\) and identify the bit \(Z_i\) given \(Z_0=1\). Therefore \(t_i=1/8\) and \(J=(1-h_2(1/4))/8>0\). Also
\[
h_2(1/8)=3/8+(7/8)\log_2(8/7)<3/8+7/32=19/32,
\]
using \((8/7)^4<2\), so \(c>13/32>t_i\). In contrast, \(H(Z_0,Z_i)=h_2(1/8)+1>1\). Claim 2 gives the stated exact rates. The conditional noise probabilities given \(Z_0=1\) are \(3/8,1/8,1/8,3/8\) in binary pair order, and the other conditional pmf is uniform.

For rational additive channel data, posterior vectors and support components can be computed by rational arithmetic. Entropies of rational laws are finite rational linear combinations of logarithms of positive rationals. The comparisons in the exact subclasses, including boundary equalities, can be decided by clearing rational denominators and comparing products of rational powers with integer exponents. Once the subclass applies, the formula supplies arbitrary precision for its sum-capacity.

### 5. Stochastic common descriptions and the Wyner threshold

For a block of length \(n\) and each possible \(z_0^n\), generate a source codebook of \(2^{n(r+\varepsilon)}\) rounded-up words independently with distribution \(\prod_k P_{U|Z_0}(\cdot\mid z_{0k})\). Given a jointly typical \(z_0^n,z_1^n,z_2^n\), the probability that a single word is jointly typical with this triple is at least \(2^{-n(r+\varepsilon/2)}\) for a sufficiently small fixed typicality tolerance and large \(n\). This is the conditional type estimate: the compatible \(u^n\)-type class has size \(2^{n(H(U|Z_0,Z_1,Z_2)-o_\varepsilon(1))}\) up to polynomial factors, and each member has conditional sampling probability at least \(2^{-n(H(U|Z_0)+o_\varepsilon(1))}\). The \(o_\varepsilon(1)\) terms tend to zero with the tolerance. Rounding the conditional counts to that class within the support gives this estimate even with zero transition probabilities. Covering and the typicality of the noise triple give a vanishing expected failure probability. Transmit the first successful index on the common component of the next block. It is decoded as in Claim 1. Along with the preceding \(z_0^n\), it determines the common test word without transmitting private source codewords or sharing runtime randomness.

For the private coding step, draw each codeword independently from the product uniform distribution on \(G_i^n\), independently of the source codebooks. Prior to sending its description, the selected \(U^n\) depends only on the independently generated noise and the fixed source codebooks, not on the current private codeword. Conditional on successful covering, the selected sequences and a true random private codeword are jointly typical with probability tending to one, by independence and concentration within each noise-and-description type class. This also gives typicality with \(Y_i^n\), a deterministic function of the private input and noise. A wrong private codeword is independent of these observations, and its joint typicality probability is at most \(2^{-n(I(X_i;Y_i,Z_0,U)-o_\varepsilon(1))}\) up to polynomial factors. This gives private rate \(\log_2|G_i|-H(Z_i\mid Z_0,U)\) by a union bound. Averaging over the finitely many codes in a fixed number of blocks and fixing a collection proves simultaneous achievability. If \(r=c>0\), thin the description with an independent Bernoulli flag, using a constant description when the flag is off. The mutual informations scale by the retention probability. Taking that probability up to one leaves slack for coding first and yields equality by closure. The case \(r=c=0\) has zero gains by data processing.

For each feasible test law, its gain over the no-feedback sum is
\[
I(U;Z_1\mid Z_0)+I(U;Z_2\mid Z_0)-r
=J-I(Z_1;Z_2\mid U,Z_0).
\]
A minimizing conditional Wyner auxiliary attains the entire cooperative advantage if its rate fits. The minimum exists with a finite alphabet. For each \(z_0\), describe the conditional private-pair law as a mixture of posteriors, preserving the joint law and the average joint and marginal entropies by Carathéodory's theorem. There are at most \(|G_1||G_2|+3\) mixture components per conditional state. The posterior constraint that each component be a product law in the Wyner minimization is closed, and the bounded mixture optimization has compact domain. The same cardinality argument applies without imposing conditional independence. In particular, within this common-description family the full cooperative sum can only be attained if its rate budget is at least \(C_{\rm W}\), since the displayed gain reaches \(J\) only when the residual conditional mutual information vanishes. A schedule of descriptions can be absorbed into the test by putting its independent schedule label into \(U\).

In the explicit example for Claim 5, realize \(Z_1,Z_2\) as \(U+E_1,U+E_2\) modulo two with \(U\) fair and \(E_1,E_2\) independent \(\mathrm{Bern}(1/4)\), all independent of \(Z_0\). The rate is \(r=1+h_2(3/8)-2h_2(1/4)\), which is strictly less than \(c=1-h_2(1/8)\) by strict concavity of \(h_2\) at the midpoint of \(1/8\) and \(3/8\). The conditional sufficient statistic for predicting the other private noise is the entire private bit, so \(t_i=1\). Both private noises are fair and \(B_1=B_2=0\). Substituting \(J=1-h_2(3/8)\) into the cooperative cut yields the formula.

### 6. Converse with the same common-description auxiliary

Consider a deterministic \(n\)-use feedback code. Write \(M=(M_1,M_2)\), \(C^n=Y_0^n\) for the common output, \(A_i^n=Y_i^n\) for the private component at receiver \(i\), and \(D_t=(M,C^{t-1},A_1^{t-1},A_2^{t-1})\) for the full pre-use encoder information. The transmitter knows the inputs at time \(t\) given \(D_t\), and the fresh noise is independent of \(D_t\). Choose \(Q\) uniform on \(\{1,\dots,n\}\) independently of the code and set
\[
U=(Q,D_Q,C^n),\qquad Z_j=Z_{j,Q}\quad(j=0,1,2).
\]
This retains the prescribed single-letter noise law. Given \(D_t\), the current \(C_t\) and the current \(Z_{0t}\) determine one another. Given \(D_t,C_t\), the current private outputs are fixed translates of their noise components. Therefore
\[
\begin{aligned}
n I(U;Z_1,Z_2\mid Z_0)
 &=n H(Z_1,Z_2\mid Z_0)
      -\sum_{t=1}^n H(A_{1t},A_{2t}\mid D_t,C^n)\\
 &=n H(Z_1,Z_2\mid Z_0)-H(A_1^n,A_2^n\mid M,C^n)\\
 &=H(C^n\mid M)-nH(Z_0).
\end{aligned}
\]
In the last equality, \(H(C^n,A_1^n,A_2^n\mid M)=nH(Z_0,Z_1,Z_2)\) by conditional entropy chain rule and the additive channel with feedback. Since \(C^n\) has at most \(|G_0|^n\) possible values, this proves \(0\le r:=I(U;Z_1,Z_2\mid Z_0)\le c\). Likewise for each \(i\),
\[
H(A_i^n\mid M_i,C^n)
 \ge \sum_{t=1}^n H(A_{it}\mid D_t,C^n)
 =nH(Z_i\mid U,Z_0).
\]
Here the inequality adds the second message and the other private output's past to the chain rule.

For any nonempty \(S\subseteq\{1,2\}\), independent messages, conditional entropy subadditivity, and separate decoding imply
\[
\begin{aligned}
\sum_{i\in S}H(M_i)
 &= I(M_S;C^n)+H(M_S\mid C^n)\\
 &\le H(C^n)-H(C^n\mid M)
    +\sum_{i\in S}\big[I(M_i;A_i^n\mid C^n)+H(M_i\mid A_i^n,C^n)\big]\\
 &\le n(c-r)+n\sum_{i\in S}\big[\log_2|G_i|-H(Z_i\mid U,Z_0)\big]
    +\sum_{i\in S}H(M_i\mid A_i^n,C^n).
\end{aligned}
\]
The first identity uses independence before conditioning. The first inequality conditions additionally on all messages in the common cost. The last step upper-bounds each output entropy by the log alphabet size and uses the previous identities. Fano bounds the last terms by \(1+P_e\log_2|\mathcal M_i|\) each. For an operational code sequence at a fixed finite rate these contribute \(o(n)\). The two singleton inequalities and the sum inequality give exactly the three upper faces of \(\mathcal P(B_1+g_1,B_2+g_2,c-r)\), with \(g_i=I(U;Z_i\mid Z_0)\).

The test alphabet of a code may grow with \(n\). The posterior support reduction of Claim 5 preserves all three quantities \(r,g_1,g_2\) with a fixed alphabet bound. The joint noise law is fixed and the kernels on that bounded alphabet range over a compact simplex. Since \(r\le c\) is closed and all the informations are continuous, pass to a convergent subsequence to remove the \(o(n)\) terms. This also proves the union closed, so every closure point of achievable rates belongs to it. Claim 5 proves every point of the union achievable. The expression for sum-capacity and the necessary and sufficient cooperative threshold follow from the gain identity in Claim 5.

For an explicit computability argument, take the bounded test alphabet above and optimize over all its conditional probability tables, using deterministic approximation on rational nets of the compact product simplex. To enforce \(r\le c\), thin a test kernel with retention \(\lambda=\min(1,c/r)\) if \(r>0\), and set \(\lambda=1\) at \(r=0\). Add the thinning flag to the description, so \(r,g_1,g_2\) become \(\lambda r,\lambda g_1,\lambda g_2\). All three scaled quantities are uniformly computable and continuous, including \(r=0\), because \(0\le g_i\le r\), so each is bounded by \(r\) and away from \(r=0\) division has an effective modulus. Even if the thinned alphabet has one extra flag value, it is an admissible test, and every bounded-alphabet feasible test already occurs with \(\lambda=1\). Finite rational nets and the continuity moduli of the three scaled functions yield certified approximations of the closed region in Hausdorff distance, or simply of the maximum sum \(B_1+B_2+c+\max_U\lambda(g_1+g_2-r)\). This is uniform when the additive groups and noise law are specified. If membership in this additive class is promised but the additive coordinates are unspecified, finitely many coordinate bijections and group tables can be tested by exact rational equality.

### 7. More receivers and permutation channels

The common-description achievability has a single common source codebook and independent private channel codebooks. It applies with \(k\) private noises and a union bound over \(k\) decoding errors. At a fixed test, a rate pair in the two-receiver proof becomes a list of rates \(R_i\) dominated by \(B_i+g_i+s_i\) for nonnegative \(s_i\) with \(\sum_i s_i\le c-r\). Equivalently \(\sum_i(R_i-B_i-g_i)^+\le c-r\), which gives exactly the subset constraints. For the converse include all \(k\) private pasts in \(D_t\) and apply the same subset Fano inequality to each nonempty subset. The common entropy identity uses the full private tuple. Support reduction preserves \(k+1\) entropies and the joint noise law per \(Z_0\) state, giving at most \(\prod_i|G_i|+k+1\) mixture components in each state. Thus the compactness and computability arguments carry over.

The permutation assumption preserves all conditioned output-entropy identities in the converse and still lets the transmitter recover the noises from the feedback and its inputs. The common codeword, once decoded, lets all receivers recover its common noise in exactly the same way. For independent \(X_i\) with the stated uniformizing law and any decoder side information \(S\) from the noises, \(Y_i\) is uniform conditional on \(S\) and
\(H(Y_i\mid X_i,S)=H(Z_i\mid S)\). Hence the required point-to-point rates remain achievable. The conditional typicality argument in Claim 5 uses the uniformizing input law in place of the uniform group input.

## Verification

The proof accounts for dependence of a common description index on prior noise, decoding the common noise before decompressing, zero rates, message-count rounding, and padding. The binary strict inequalities reduce to integer comparisons and strict concavity of binary entropy. For the stochastic case the covering index is fixed by the noise triple and the fixed codebooks, and the private error is analyzed with the true selected side information before bounding earlier decoding errors. The converse conditions on the full pre-use output history only inside entropy bounds, and the extracted auxiliary incorporates the common output sequence. The calculation counts its budget as \(H(C^n|M)-nH(Z_0)\), so it does not grant either receiver free feedback history. The result is a mathematical resolution on the additive subclass and its stated permutation extension. The general frozen statement remains open.

## Dead ends

Revealing a completed block's full feedback history to both receivers makes the next block's local channel easier but also gives information about both messages. Its entropy can be linear in the length of the completed block. Even for the binary erasure broadcast channel with independent erasure probability \(1/2\), the cooperative cut is \(3/4\), while the known feedback sum-capacity is \(3/5\). **Correction (2026-12-08):** \(3/5\) is the feedback sum-capacity of the BEBC whose receivers know all erasure events (Georgiadis–Tassiulas/Wang, as described by Wu–Wigger, arXiv:1401.6219). For the plain BEBC it is only an upper bound; see `2026-12-08-claude-opus-5-5-erasure-informed-vs-plain.md`. The dead-end argument here is unaffected, since it only needs a value below \(3/4\). Revealing joint observations thus gives no vanishing block-boundary correction argument. The existing computable lower sequence and strong converse leave the general upper approximation open. In the additive subclass, the entropy identity for the common output supplies the needed rate budget. For a general DMBC with two unrelated receiver outputs there is no such shared output sequence in the model, and this converse does not apply.

I also checked the primary source behind the earlier symmetric-BSC discussion. Kramer's Section VI-B and Figure 10 use crossovers \(0.15,0.20\), one-sided feedback and an example with the second message decoded by both receivers. The displayed sum equals the stronger receiver's no-feedback capacity. This example gives neither an equal-crossover sum gain nor a matching converse for that question. The additive class here has a separate common observed component. Without such a component, the conditional-noise description uses a portion of the same resource as the private transmissions, so the private rate accounting above is unavailable.

## References

- All prior attempts consulted: [multiletter formula and BSC window](2026-12-02-claude-opus-5-5-left-ce-and-bsc-window.md), [symmetric BSC enhancement formula](2026-12-02-codex-open-network.md), and [causal output simulation and strong converse](2026-12-03-codex-wave-dmbc-feedback.md).
- G. Dueck, “Partial feedback for two-way and broadcast channels,” Information and Control, 46(1), 1–15, 1980. The original shared-noise scheme is also recapitulated in Shayevitz–Wigger, Theorem 4. [Original article](https://doi.org/10.1016/S0019-9958(80)90464-7)
- O. Shayevitz and M. Wigger, “On the capacity of the discrete memoryless broadcast channel with feedback,” IEEE Trans. Inf. Theory, 59(3), 1329–1345, 2013, Proposition 1, Theorem 5 and Corollary 1. [Primary text](https://arxiv.org/pdf/1012.6012)
- G. Kramer, “Capacity results for the discrete memoryless network,” IEEE Trans. Inf. Theory, 49(1), 4–21, 2003, Section VI-B and Figure 10. [Published text on the author's site](https://9p.io/cm/ms/who/gkr/Papers/dmnIT03.pdf)
- Y. Wu and M. Wigger, “Coding schemes with rate-limited feedback that improve over the nofeedback capacity for a large class of broadcast channels,” IEEE Trans. Inf. Theory, 2016. [Author version](https://arxiv.org/abs/1401.6219)
- H. Kim, Y.-K. Chia and A. El Gamal, “A note on broadcast channels with stale state information at the transmitter,” for the relation between stale-state descriptions and the general feedback framework. [Primary record](https://arxiv.org/abs/1309.7437)

I looked for “generalized Dueck feedback entropy condition,” “Dueck broadcast common noise sufficient statistic,” and “generalized Dueck conditional noise common part.” Shayevitz–Wigger give the restricted binary capacity theorem and describe the delayed noise coding idea. The criteria above use conditional sufficient statistics, and the strict gain classification and low-capacity exact regime do not assume their entropy condition. I did not find these criteria or the binary example in the sources checked.

- A. D. Wyner, “The common information of two dependent random variables,” IEEE Trans. Inf. Theory, 21(2), 163–179, 1975. [Original article](https://doi.org/10.1109/TIT.1975.1055346)

For Claim 5 I also searched for “generalized Dueck Wyner common information feedback capacity” and compared the published binary evaluation in Shayevitz–Wigger with their general lossy Gray–Wyner construction. The latter already permits stochastic updates. I did not find the evaluated conditional Wyner sufficient threshold or the stated binary exact example in those sources.

The converse extends the evaluation in Shayevitz–Wigger's Theorem 5 to arbitrary noise laws in their additive model, and still requires the common output and invertible per-input additive branches. The joint entropy equality uses the entire causal code including its final use. I did not find this converse or a matching capacity-region characterization for arbitrary generalized Dueck noise laws in the primary sources checked.
