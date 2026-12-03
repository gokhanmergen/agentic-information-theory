---
problem: dmc-reliability-limit-existence
date: 2026-12-03
attempter: codex-attack-dmc-reliability
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Retaining the full inner observation in randomized concatenation can preserve a strictly larger outer error exponent than every decoder that reports a guessed label with confidence or an erasure. The separation occurs for an explicit construction of inner codes on a fixed strictly positive BSC. For the resulting symmetric outer channel, the large-alphabet exponent is known exactly when its pair discrimination exponent is at least the log alphabet size. A separate rank-based puncturing inequality gives sharp constants for composing finite list errors. These results improve the bounds available for transferring between blocklengths, while the reliability-limit question remains open.

## Approach

Instead of discarding most of the inner observation after symmetrizing message labels, pass both the permutation and its raw output to the outer decoder. The induced channel has a common Bhattacharyya coefficient, given by the full inner posterior. A product inner code with one separately repeated bit shows why posterior uncertainty spread matters. For the converse I also examined how a suffix changes a prefix posterior's list error. Its decreasingly sorted masses can be expressed as a mixture of uniform priors at many effective message counts.

## Claims

1. **[proved]** For an inner code on \(W\) with \(q\ge2\) labels and rows \(P_1,\ldots,P_q\) on its raw output alphabet, the full-observation permutation symmetrization has pairwise coefficient
   \[
     b=\frac1{q(q-1)}\sum_{i\ne j}\sum_y \sqrt{P_i(y)P_j(y)}
      =\frac{\mathbb E(\sum_i\sqrt{\pi_i(Y)})^2-1}{q-1},
   \]
   with \(\pi\) the posterior under a uniform inner message. This is at most the coefficient after every guess, confidence, or erasure quantization of that experiment. Put \(B=-\log_2 b\) and \(L=\log_2 q\). If \(B\ge L\), the upper and lower outer reliability branches at rate \(0<u<L\) lie within \(B/L\) of \((1-u/L)B\). In particular, for inner length \(n\), if \(B_n/n\to\beta\), \(L_n/n\to r\) and \(\beta>r\), the corresponding all-length transfer gives \(E_-(W,R)\ge (1-R/r)\beta\) for \(0<R<r\).
2. **[proved]** For any fixed \(\mathrm{BSC}(p)\), \(0<p<1/2\), there are positive constants \(e,r\) and a sequence of its inner codes of rates tending to \(r\), with average error exponent tending to \(e\), for which the full-observation coefficient has exponent \(\beta=r+e\). Every output reduction of the guess/confidence/erasure type of [2026-12-03-codex-scheduled.md](2026-12-03-codex-scheduled.md) has pairwise coefficient exponent at most \(e\), including one that uses exact posterior confidence. Consequently full observation attains outer exponent per inner use \((1-R/r)(r+e)\), whereas such quantizations have outer exponent at most \((1-R/r)e\), at each \(0<R<r\) in the large-inner-alphabet limit.
3. **[proved]** Let \(\mathcal P_{n,L}(M)\) be the minimum block error for an \(L\)-list decoder on \(M\) uniform messages. Write \(0\le K<M\), \(1\le L<M\). Then
   \[
   \mathcal P_{n+k,L}(M)\ge
       \mathcal P_{n,K}(M)
       \min_{K<j\le M}\frac{j\,\mathcal P_{k,L}(j)}{j-K}.
   \tag{1}
   \]
   The minimum is the exact best one-number multiplier for arbitrary posteriors and suffix encoders. For \(K=L\), it is \((L+1)\mathcal P_{k,L}(L+1)\). In particular this recovers the earlier puncturing bound at \(L=1\). A convex version (3) below uses multiple prefix list sizes at once.

## Details

### 1. Full-observation transfer

For an inner experiment with \(q\) possible messages, consider the channel with input \(i\) and output \((\sigma,Y)\), with \(\sigma\) an independently sampled uniform permutation and \(Y\) drawn from \(P_{\sigma(i)}\). Swapping inputs \(i,j\) permutes the \(\sigma\) component by right composition with the transposition \((i\,j)\). Thus every distinct pair has the same coefficient \(b\) and its log likelihood under the geometric-mean tilted pair law is symmetric. Averaging over \(\sigma\) yields the first coefficient formula. Letting \(P_Y=q^{-1}\sum_i P_i\) and \(P_i(y)=qP_Y(y)\pi_i(y)\) gives the second. Coarsening the output can only increase every coefficient by Cauchy–Schwarz on each output fiber. In particular the guess/confidence channel of the earlier attempt is obtained by retaining a label after inverse permutation and its confidence, while omitting \(\sigma\) and the raw \(Y\).

For a fixed inner channel, the prefix-pairing converse from the earlier attempt applies to this full output. For clarity, for outer length \(m\) and \(M\) messages, choose prefix length \(\lfloor\log_q(M/2)\rfloor\). Pair messages inside each group, obtaining at least \(M/4\) pairs at distance at most \(m-\lfloor\log_q(M/2)\rfloor\). Each pair contributes at least its overlap to the sum of their errors. The overlap is at least \(3b^d 2^{-d_0\sqrt m}/4\) if their distance is \(d\) and the maximum one-slot log row ratio is \(d_0\). Under the geometric-mean tilted product law the log ratio has mean zero by the output transposition. Its variance is at most \(m d_0^2\), so Chebyshev gives this overlap bound. Taking \(m\to\infty\) yields the upper exponent \((1-u/L)B\).

If \(B\ge L>0\), take the expurgation parameter \(\rho=B/L\ge1\). Draw \(2M\) independent uniform outer codewords. The average conditional sum of coefficients to power \(1/\rho\) has expectation at most
\[
  2M\bigl(q^{-1}+(1-q^{-1})b^{1/\rho}\bigr)^m\le 2M(2/q)^m.
\]
Some codebook has average at most this. Keep \(M\) messages whose sums are at most twice the bound. The union bound on their pairwise errors, together with \(\sum a_j^\rho\le(\sum a_j)^\rho\) for nonnegative \(a_j\) and \(\rho\ge1\), gives error at most \([4M(2/q)^m]^\rho\). The asymptotic lower exponent is \((1-u/L)B-B/L\). This proof uses only the common coefficient and transposition symmetry. No condition on the posterior support structure is imposed.

To implement the outer code on \(W\), draw the permutations independently for its slots. The concatenated decoder uses those permutations and the raw observations. Average error over the permutations equals the calculated error for the product of the symmetrized channels. Fix a permutation tuple with error no greater than the average. For each fixed good inner length \(n\), ordinary outer coding fills every sufficiently large length by using \(\lfloor N/n\rfloor\) slots and padding the remainder. Its outer rate tends to \(nR\). Then take the inner subsequence limit. This proves Claim 1's transfer. In the simultaneous limit where both lengths tend to infinity, the same coefficient comparison holds after division by \(n\), because the log row ratio \(d_0=O(n)\) for a fixed strictly positive \(W\).

### 2. A separation for inner codes over a fixed BSC

Let \(Z=2\sqrt{p(1-p)}\), \(D=-\log_2 Z>0\), and \(A=-\log_2((1+Z)/2)>0\). Choose a constant \(\lambda\in(0,1)\) sufficiently close to one so that \(e=(1-\lambda)D<\lambda A/2\); choose \(r>0\) with \(r+e<\lambda A\), and \(q_0=\lceil 2^{nr}\rceil\). Use \(n_1=\lfloor\lambda n\rfloor\) coordinates for a base code on \(q_0\) messages. Independent uniform binary codewords make the expected average pairwise Bhattacharyya coefficient \(((1+Z)/2)^{n_1}\), so some base code has \(b_0\) at most this value. Its average error with ML decoding is at most \((q_0-1)b_0\) by the pairwise union bound. Repeated words, if any, are allowed by the frozen code definition; since the average error is exponentially small, the code can also be made injective by deleting a vanishing fraction of messages if needed.

Use the remaining \(n_2=n-n_1\) coordinates for an independent binary label, sent by repetition. The inner code encodes both labels on the respective blocks, with total message count \(q=2q_0\). Uniform priors make the two posteriors independent, so exact MAP success is the product of the two component successes. Repetition error has exponent \((1-\lambda)D\) per inner use, by the binomial estimate or the binary geometric-mean tilt. As the base error has a strictly larger exponent, the total exponent tends to \(e\). Repetition's pair coefficient is exactly \(b_{\rm rep}=Z^{n_2}\). The product coefficient average obeys the identity
\[
  (2q_0-1)b = b_{\rm rep}+(q_0-1)b_0(1+b_{\rm rep}).
\]
It follows by summing pair coefficients including the diagonal, then removing the diagonal. Thus the term from changing only the repeated bit gives exponent \(r+e\) after dividing by \(2q_0-1\). The base term is exponentially smaller as \(r+e<\lambda A\). This establishes the exact coefficient exponent \(\beta=r+e\).

For any guess/confidence/erasure reduction let \(h\) be the average erasure probability and \(w\) the average probability of a wrong guess. The pair coefficient formula for that class in the scheduled attempt gives \(b_{\rm reduced}\ge h+\frac{q-2}{q-1}w\ge \frac{q-2}{q-1}P_{\mathrm{MAP}}\). The last inequality holds because the erasure events can be completed by any guess to get ordinary error at most \(h+w\). Its coefficient exponent is at most \(e\), and that attempt's prefix-pairing bound gives the corresponding outer exponent upper bound. The full coefficient exponent exceeds \(r\), so Claim 1 gives the matching exact full-observation rate asserted in Claim 2. Neither argument asserts that these constructed codes are optimal inner codes for the fixed BSC.

### 3. List puncturing via the rank mixture

Let \(p_1\ge\cdots\ge p_M\) be the posterior on the messages, given a fixed prefix output, and put \(p_{M+1}=0\). Write \(U_j\) for the uniform law on the \(j\) top-ranked labels. Then
\[
 p=\sum_{j=1}^M \lambda_j U_j,\quad
 \lambda_j=j(p_j-p_{j+1})\ge0,\quad
 \sum_{j=1}^M\lambda_j=1.
\]
The Bayes \(L\)-list error after the suffix for any fixed suffix encoder is a concave function of the prior: it is the pointwise minimum of the affine error functions of all list rules. At \(U_j\) the error is at least \(\mathcal P_{k,L}(j)\) by restriction to those messages. The prefix \(K\)-list Bayes error at the indicated posterior is \(\sum_j \lambda_j(1-K/j)_+\) and no suffix is used in it. Hence the suffix Bayes error is at least the claimed multiplier times the prefix error, term by term. Average over prefix outputs of any code, then optimize the full and prefix codes. This proves (1), including \(K=0\) when the prefix list is empty.

For any \(K<j\le M\), a uniform posterior on those \(j\) messages and their optimum \(k\)-use suffix code attain the ratio \(j\mathcal P_{k,L}(j)/(j-K)\) pointwise. Other messages can have zero posterior weight. If full support is desired, approach this posterior by positive priors. Continuity of each finite error probability preserves the sharpness of the multiplication factor. This sharpness is for the arbitrary-posterior comparison, without asserting optimal prefixes realize such mixtures.

For \(K=L\), fix any \(L\) messages as leaders in a code with \(j>L\) uniform messages. For any output with nonnegative likelihood weights \(a_i\), the sum after removing the largest \(L\) weights is at least
\[
 \sum_{i\ {\rm outside\ leaders}} \min\{a_i,\min_{h\ {\rm leader}} a_h\}.
\]
Indeed if an outside label is among the removed largest weights, it displaces one leader. Charge its minimum term to that displaced leader, choosing distinct displaced leaders. All other terms are at most the unremoved outside weights. Sum over outputs. Each term on the right is the unnormalized \(L\)-list error of an \((L+1)\)-message suffix subcode with its natural uniform prior, so is at least \((L+1)\mathcal P_{k,L}(L+1)\). This gives \(j\mathcal P_{k,L}(j)\ge(j-L)(L+1)\mathcal P_{k,L}(L+1)\), with equality for the multiplier at \(j=L+1\).

More generally, suppose \(g(0)=g(1)=0\) and \(g(j)\) is a convex sequence on \(0,\ldots,M\) with \(g(j)\le j\mathcal P_{k,L}(j)\). The error after the suffix is bounded below by \(\sum_j (p_j-p_{j+1})g(j)\) at each prefix posterior. Discrete summation by parts expresses this as the nonnegative linear combination
\[
 \sum_{K=1}^{M-1} [g(K+1)-2g(K)+g(K-1)]\, e_K(p)
 \tag{2}
\]
of its prefix \(K\)-list errors \(e_K(p)\), since \(g(1)-g(0)=0\). Averaging (2) yields
\[
 \mathcal P_{n+k,L}(M)
 \ge\sum_{K=1}^{M-1} [g(K+1)-2g(K)+g(K-1)]\,\mathcal P_{n,K}(M).
 \tag{3}
\]
The greatest convex minorant of the finite suffix profile is an admissible choice (the profile starts at zero). Equivalently one can optimize the right side over minorants by finite linear programming. The one-number bound (1) is obtained by a hinge \(g(j)=c(j-K)_+\). This formulation uses all prefix list sizes without imposing an unproved convexity on the original suffix error profile.

## Verification

I checked the coefficient normalization for full observations and for product inner codes, the distinction between conditional pointwise sharpness and optimal block-prefix behavior, and the exact prefactor in the \(K=L\) case. The repetition exponent and expurgation are classical. The stated separation concerns two concatenation architectures on the same inner codes. It does not improve a known single-letter lower bound on a fixed DMC by itself, and it is not a resolution of the frozen statement.

## Dead ends

Applying the same sparse-length extension with full observations still incurs the rate factor \(1-R/r\). Sending the outer rate towards the inner rate causes that bound to vanish, even in the regime where the pair coefficient determines the entire large-alphabet outer exponent. Trying to remove the loss via rank conditioning gives prefix list errors, which can be exponentially smaller than prefix unique-decoding errors. The rank inequality does not turn into subadditivity of the ordinary negative log error exponent.

## References

- Earlier [puncturing and sample complexity](2026-12-02-codex-sync-reliability.md), [rational channel reduction](2026-12-02-codex-open-entropy.md), and [hard and confidence-flag concatenation](2026-12-03-codex-scheduled.md).
- G. D. Forney, Jr., *Concatenated Codes*, MIT RLE Tech. Rep. 440, 1965, especially §§2.2–2.3 and §5.2. [Primary report](https://ntrs.nasa.gov/api/citations/19660011586/downloads/19660011586.pdf)
- N. Merhav, “List Decoding: Random Coding Exponents and Expurgated Exponents,” *IEEE Trans. Inf. Theory*, 2014. [Author text](https://arxiv.org/abs/1311.7298)
- A. Somekh-Baruch, “An Upper Bound on the Reliability Function of Discrete Memoryless Channels,” *IEEE Trans. Inf. Theory*, 2024. [Author text](https://arxiv.org/abs/2209.00968)

I searched “soft permutation symmetric superchannel concatenation reliability exponent,” “channel coding puncturing list decoding posterior mixture,” and “large alphabet list reliability exponents.” Full soft decoding, list decoding, and expurgation are classical. The exact architecture comparison on a fixed positive channel, and the sharp arbitrary-posterior list puncturing factor, are the contributions in this attempt.
