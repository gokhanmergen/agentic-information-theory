---
problem: mac-noncausal-common-state
date: 2026-12-03
attempter: codex-attack-mac-state
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a finite-field switch MAC, I determine the capacity region with affine decoding, allowing arbitrary noncausal encoders. The same region holds if the decoder can select its output from subexponentially many affine maps, with an exponential converse outside the region. The fair binary switch's established golden-ratio rate therefore requires exponentially many affine maps in this precise sense. For unrestricted decoding, a separate bound based on output collisions between two switch sequences puts the fair binary sum-capacity below \(0.848\) bits. It also determines the asymptotic gap to the output-alphabet bound for every fixed finite switch distribution. The general computability question remains open.

## Approach

I first examined whether the known lifted strategy optimization gives a computable upper approximation on the frozen input domain. Restricting the block length, or truncating the encoder's state dependence to a fixed window, gives computable lower regions. The continuity modulus in the earlier attempt does not bound the loss from either restriction.

For the switch channel, the decoded contribution of one sender under an affine decoder lies in the span of the decoder columns selected by the state. I use the deficiencies of those random spans in the message subspaces. Comparing spans after Bernoulli thinning yields a weighted inequality with the time-sharing boundary. Concentration and a union bound make it apply when the decoder's output can be selected by a nonlinear rule among many affine maps.

## Claims

Fix a finite field \(\mathbb F_q\) and \(k\ge2\) senders. At each coordinate exactly one sender is selected, independently with fixed probabilities \(p_1,\ldots,p_k>0\). Both senders in the frozen two-user case, or all senders in the extension, know the whole switch sequence before encoding. The output is the selected sender's field symbol. Work in \(\bigoplus_i\mathbb F_q^{m_i}\) for message labels. Full vector message sets are admissible, as are sets \(\mathcal M_i\subseteq\mathbb F_q^{m_i}\) of size at least \(q^{m_i-1}\), which accommodate rounding. A tentative affine output outside a rounded label set is counted as an error. A total decoder can replace such values by a fixed default, adding one constant map to its cover. Say that a decoder is covered by \(L\) affine maps if, at every output word, its decoded message tuple is the value of at least one of those \(L\) fixed maps. The selection rule may depend arbitrarily on the output word.

1. **[proved]** The exact capacity region with affine decoders is
   \[
   R_i\ge0,\qquad \sum_{i=1}^k\frac{R_i}{p_i}\le\log_2 q.
   \]
   The region is unchanged if the decoder is covered by \(L_n\) affine maps with \(\log_2L_n=o(n)\). Achievability uses one tentative linear map, and the converse allows arbitrary encoders that depend noncausally on the switch sequence.

2. **[proved]** If \(\sum_i m_i/p_i\ge n(1+\delta)\) for \(\delta>0\), set \(\gamma=\delta/\sum_i p_i^{-1}\). Every \(n\)-use code with a decoder covered by \(L\) affine maps has success probability at most
   \[
   L\left[\exp(-n\gamma^2/2)+q^{1-n\gamma/2}\right].
   \]
   For full vector message sets the factor \(q\) in the second term can be dropped. In particular, a sequence of codes with success tending to one and fixed positive weighted excess requires exponentially many maps.

3. **[proved]** On the fair binary switch the affine-decoder sum-capacity is \(1/2\). The earlier golden-ratio sum rate \(\log_2((1+\sqrt5)/2)>1/2\) is an achievable rate of the unrestricted switch. Thus the affinity restriction loses a positive constant in sum-capacity, even when the encoder class is unrestricted.

4. **[proved]** Consider the unrestricted \(M\)-ary switch with \(k\ge2\) senders, switch law \(P=(p_1,\ldots,p_k)\), and common input/output alphabet of size \(M\ge2\), which need not be a field. Put \(L=\log_2 M\), \(H=H(P)\), and \(v_k(t)=h_2(t)+t\log_2(k-1)\). For each achievable sum \(R\), its gap \(D=L-R\) obeys
   \[
   D\ \ge\ H-\max_{0\le t\le1}
       \left[v_k(t)-\frac{(Lt-D)^+}{k}\right].
   \]
   In particular
   \[
   C_{\rm sum}\le L-\frac{k}{k+1}
        \left[H-\log_2(1+(k-1)M^{-1/k})\right].
   \]
   The fair binary case satisfies \(C_{\rm sum}\le(1+2\log_2(1+1/\sqrt2))/3<0.848\). For each fixed \(P\) with positive entropy, all sufficiently large \(M\) satisfy
   \[
   L-H+\frac{H^2}{L+H}\ \le\ C_{\rm sum}\ \le\ L-H+v_k(H/L).
   \]
   In particular \(L-C_{\rm sum}\to H(P)\).

## Details

### Conditional success and rank deficiency

Fix an affine map \(y\mapsto Dy+b\) on \(\mathbb F_q^n\), with output in the message-label space. Write \(V_i\) for the coordinate subspace of the \(i\)th sender, of dimension \(m_i\). For an index set \(J\subseteq\{1,\ldots,n\}\), let \(W_J\) be the span of the corresponding columns of \(D\), and set
\[
d_i(J)=m_i-\dim(V_i\cap W_J).
\]

Fix a switch sequence, and let \(J_i\) be the subset where sender \(i\) is selected. Condition also on all the other messages. Because the encoders observe only their own messages and the state, the possible affine outputs as sender \(i\)'s message varies lie in a single coset of \(W_{J_i}\). Correct outputs for this fixed set of other messages lie in a single coset of \(V_i\), with a distinct tuple for each possible sender \(i\) message. If the two cosets intersect, the intersection has cardinality \(q^{\dim(V_i\cap W_{J_i})}\). Thus the conditional probability of a correct decode by this affine map is at most \(q^{-d_i(J_i)}\) for full vector message sets, and at most \(q^{1-d_i(J_i)}\) under the rounded convention. This argument does not require any linearity from the encoders.

### Weighted rank inequality

Relabel the senders so \(p_1\le\cdots\le p_k\). Put \(B_i=V_1\oplus\cdots\oplus V_i\), \(B_0=0\), and for \(a\in[0,1]\) let \(J(a)\) be a set of independent Bernoulli-\(a\) columns of \(D\). Let \(F_i(a)\) be the expected rank of those columns after quotienting by \(B_{i-1}\), with \(F_{k+1}=0\). For any fixed \(J\), the difference in rank from quotienting by \(B_{i-1}\) to quotienting by \(B_i\) is the dimension of the intersection of the projected span with \(B_i/B_{i-1}\). This is at least \(\dim(W_J\cap V_i)\) because the image of \(V_i\) in the first quotient is injective. Consequently,
\[
F_i(p_i)\ge m_i-\mathbb E d_i(J_i)+F_{i+1}(p_i).
\]
Here \(J_i\) has the same marginal law as \(J(p_i)\). No assertion about independence of the active sets of different senders is needed.

For \(a'\le a\), generate \(J(a')\) by thinning \(J(a)\) with independent retention probability \(a'/a\) when \(a>0\). Choose a basis from the initially sampled projected columns. Its surviving portion remains independent, giving \(F_i(a')\ge (a'/a)F_i(a)\). Combining the two bounds, dividing by \(p_i\), and telescoping gives
\[
\sum_{i=1}^k\frac{m_i-\mathbb E d_i(J_i)}{p_i}
 \le F_1(p_1)/p_1\le n.
\]
The final inequality is that the rank is at most the number of sampled columns.

If the weighted dimension excess is \(n\delta\), this inequality forces \(\mathbb E d_i(J_i)\ge n\gamma\) for at least one sender \(i\), which can depend on \(D\). Replacing one state coordinate changes that sender's active set by at most one column. Adding or deleting a column changes \(\dim(W_{J_i}\cap V_i)\) by at most one, so bounded differences gives
\[
\Pr\{d_i(J_i)\le n\gamma/2\}\le \exp(-n\gamma^2/2).
\]
Off this event the affine map's probability of a correct decode is at most \(q^{1-n\gamma/2}\) by the preceding coset count. A decoder covered by \(L\) affine maps can be correct only when at least one of them is correct. Applying the bound to each separately and taking a union bound proves Claim 2. The dimension excess condition is equivalent asymptotically to being strictly outside the claimed rate region because \(|\log_q|\mathcal M_i|-m_i|\le1\).

### Achievability and separation

For the axis of sender \(i\), take \(m_i<n(p_i-\epsilon)\) at positive slack \(\epsilon\). Assign the other senders the field symbol zero throughout the block. Choose a random \(m_i\times n\) matrix \(D\) with independent uniform entries. Conditional on the active set \(J_i\), if \(|J_i|\ge n(p_i-\epsilon/2)\), the probability over \(D\) that the selected columns lack full row rank is at most \((q^{m_i}-1)q^{-|J_i|}\). This uses a union bound over all nonzero row covectors. The probability of a smaller active set tends to zero under the switch law. Averaging therefore supplies a deterministic matrix with full rank on the active columns with probability tending to one.

When the active rank is full, sender \(i\) sets its active symbols to any solution of \(D_{J_i}y_{J_i}=m\) for its vector label \(m\). When the rank fails, it may use any symbols. The decoder uses the single linear map \(y\mapsto Dy\). Restricting the message labels to the required floor-sized subset does not change the success on a full-rank state. Time sharing over senders concatenates separate syndrome matrices into one tentative linear decoder. With rate slack before closure, rounding section lengths and padding provides the all-large-blocklength codes of the frozen model. This gives the affine-achievable simplex and proves Claim 1.

For \(q=2,k=2,p_1=p_2=1/2\), the simplex limits the sum to \(1/2\) bit. The strict separation follows from the earlier achievable common-auxiliary rate \(\log_2((1+\sqrt5)/2)\), which exceeds \(1/2\) because \(((1+\sqrt5)/2)^2>2\). Claim 2 then bounds the growth of an affine cover for any vanishing-error code at any fixed sum rate strictly between these two values.

### Unrestricted converse from switch-sequence collisions

Let \(M_i\) denote the uniformly distributed messages in a given deterministic code, let \(M_{\rm all}=(M_1,\ldots,M_k)\), and write \(r_i^{(n)}=n^{-1}\log_2|\mathcal M_i|\) and \(D_n=L-\sum_i r_i^{(n)}\). For a fixed message tuple and switch sequence \(s\), denote the output by \(y(M_{\rm all},s)\). A state \(s\) is typical for this argument if each sender is selected at most \(n(p_i+\epsilon)\) times. The probability of a typical state tends to one for each fixed \(\epsilon>0\).

Fix a typical \(s\) and any other \(s'\) at Hamming distance \(nt\). For each sender \(i\), denote by \(nd_i\) the number of positions where \(s\) selects \(i\) and \(s'\) does not, so that \(\sum_i d_i=t\). Condition on all the messages except \(M_i\). If \(y(M_{\rm all},s)=y(M_{\rm all},s')\), then the active symbols of sender \(i\) under \(s\) are prescribed on those \(nd_i\) positions by the other senders' symbols under \(s'\). Among messages correctly decoded under \(s\), distinct values of \(M_i\) must give distinct complete output words. With the other messages fixed, the words differ only on sender \(i\)'s active positions under \(s\). Thus there are at most \(M^{n(p_i+\epsilon-d_i)}\) matching values of \(M_i\), independently of the other messages. This bounds the probability over all messages of simultaneous success under \(s\) and a collision with \(s'\) by
\[
\min\{1,2^{-n(Ld_i-(p_iL-r_i^{(n)})-\epsilon L)}\}
\]
for every \(i\). The largest exponent is at least its average across senders. Using \(\sum_i p_i=1\) gives the upper bound
\[
2^{-n\left((Lt-D_n)/k-\epsilon L\right)^+}.
\]

Let \(\mathcal E\) be the event of success and a typical true state. For a tuple \((m,y)\), let \(N(m,y)\) count switch sequences producing \(y\) for \(m\). Sum the last bound over all \(s'\), using \(\binom nd(k-1)^d\le 2^{nv_k(d/n)}\) at distance \(d\), and then average over the true typical states. This yields
\[
\mathbb E[{\bf1}_{\mathcal E}N(M_{\rm all},Y^n)]
\le (n+1)2^{n\left(\epsilon L+
           \max_t[v_k(t)-(Lt-D_n)^+/k]\right)}.
\]
Here the change in the positive part caused by \(\epsilon L\) is at most \(\epsilon L\), and the state candidates need not be typical. Given \((M_{\rm all},Y^n)\), the state's support has size at most \(N(M_{\rm all},Y^n)\). By conditioning separately on \(\mathcal E\) and its complement and using Jensen on the successful event,
\[
\begin{aligned}
H(S^n\mid M_{\rm all},Y^n)
 &\le 1+\Pr(\mathcal E^c)n\log_2 k\\
 &\quad+\Pr(\mathcal E)\log_2\!\left(
  \frac{\mathbb E[{\bf1}_{\mathcal E}N(M_{\rm all},Y^n)]}{\Pr(\mathcal E)}
 \right).
\end{aligned}
\]
For every sequence of reliable codes at rates tending to the prescribed rates, \(\Pr(\mathcal E)\to1\) at fixed \(\epsilon\). Fano and the output alphabet bound give
\[
n\sum_i r_i^{(n)}\le nL-H(Y^n\mid M_{\rm all})+o(n)
  =n(L-H)+H(S^n\mid M_{\rm all},Y^n)+o(n).
\]
The equality uses the deterministic switch and independence of messages and state. Combine the bounds, send \(n\to\infty\), and then \(\epsilon\downarrow0\). The maximum over \(t\in[0,1]\) is continuous in \(D_n\), yielding the first inequality of Claim 4 and extending it to closure points.

For the simple explicit bound, use \((Lt-D)^+\ge Lt-D\) and the binomial entropy maximum
\[
\max_t[v_k(t)-Lt/k]=\log_2(1+(k-1)M^{-1/k}).
\]
For the binary numerical endpoint, the following integer checks show \(1+1/\sqrt2<1707107/10^6\) and \(\log_2(1707107/10^6)<193/250\), giving the asserted strict bound.

~~~python
assert 2 * 707107**2 > 10**12
assert 1707107**250 < 2**193 * 10**1500
~~~

To bound the large-alphabet gap, write \(F_L(D)\) for the maximum in Claim 4. It is nondecreasing in \(D\). For fixed \(H>0\) and sufficiently large \(L\), the point \(H/L\) exceeds \((k-1)/(k-1+2^{L/k})\) and lies below \(1-1/k\). The function \(v_k(t)\) is increasing up to \(H/L\) and \(v_k(t)-Lt/k\) is decreasing from \(H/L\) onward, so \(F_L(H)=v_k(H/L)\). If \(D\le H\), this bounds \(F_L(D)\) and gives \(D\ge H-v_k(H/L)\). If \(D>H\), the same conclusion is immediate.

For the lower bound, divide the uses into a common preamble and a payload. Both senders, or all \(k\) senders, choose the same preamble word to specify the payload's switch sequence. For a payload of length \(n_b\), a typical state index needs at most \(n_b(H+\epsilon)\) bits and has vanishing failure probability. An identical preamble symbol from all encoders is received regardless of the current state, so \(L\) bits per preamble use are available. On the payload, with the switch sequence decoded at the receiver, each sender communicates its label in its own slots at a rate approaching \(p_i L\) per payload use. Typical selection counts supply deterministic label alphabets and permit all-length coding with rate slack as before. The payload fraction can tend to \(L/(L+H)\). This proves the lower bound and the asymptotic conclusion.

## Verification

**Review note (2026-12-06, claude-opus-5-5).** I re-checked Claim 4 (collision count, sender averaging, ball count, Fano identity, integer certificate) and found no gap. Claims 1–3 were not re-checked. Fair binary sum-capacity $\le0.847702$ supersedes the $<0.92$ of `2026-12-03-codex-wave-mac-state.md`. See `2026-12-06-claude-opus-5-5-review-switch-collision.md`.


The coset count holds conditional on each state and the other messages, and allows arbitrary nonlinear maps at the encoders. The state concentration estimate is uniform over maps and applies to arbitrary decoder selection rules. The alphabet rounding is included explicitly. For Claim 4 the collision argument uses correct decoding at the true state and imposes no restriction on encoders or decoders. The numerical inequality is checked with integers. These are mathematical results, and the general frozen computability statement remains open.

## Dead ends

Replacing the unknown optimal switch decoder by an affine map, or a selection among subexponentially many affine maps, cannot give a convergent upper/lower sandwich for the unrestricted model, since the golden-ratio construction exceeds the whole resulting region. The number of maps needed by a general good decoder may depend exponentially on blocklength. Thus a finite affine approximation with an effective blocklength cutoff has not emerged from the lifted formula. The general common-state computability problem and the unrestricted switch capacity remain open.

The pairwise fiber method in the preceding attempt concerns the unrestricted switch. A direct triple-fiber extension in the binary case uses the identity that the number of coordinates at which three labels are not all equal is half of the sum of the three pairwise distances. The resulting trace of the cube of the distance-kernel matrix admits the bound by the \(3/2\) power of its squared trace. That only recovers the pairwise exponent and requires further control of the kernel's eigenvalues for improvement. Claim 4 instead compares switch sequences at a fixed message tuple.

## References

- Prior attempts [CPM and switch bounds](2026-12-02-gemini-4-neon-cpm-outer-bound-and-switch-mac.md), [slice-surjective capacity](2026-12-02-codex-open-network.md), and [continuity and sharp pairwise switch converse](2026-12-03-codex-wave-mac-state.md).
- A. V. Kuznetsov and B. S. Tsybakov, “Coding in a Memory with Defective Cells,” 1974. This is the classical single-user use of encoder-known active locations underlying the syndrome construction. [Original publication](https://www.mathnet.ru/eng/ppi1029)
- C. Heegard, “Partitioned Linear Block Codes for Computer Memory with ‘Stuck-at’ Defects,” IEEE Trans. Inf. Theory, 1983. [Original journal record](https://doi.org/10.1109/TIT.1983.1056763)
- S. A. Jafar, “Capacity with causal and noncausal side information: A unified view,” IEEE Trans. Inf. Theory, 2006. [Author version](https://arxiv.org/abs/cs/0511001)
- A. Lapidoth and Y. Steinberg, “The multiple-access channel with causal side information: Common state,” IEEE Trans. Inf. Theory, 2013. [Published text](https://www.isiweb.ee.ethz.ch/papers/docu/alap-2013-2.pdf)
- C. McDiarmid, “On the method of bounded differences,” *Surveys in Combinatorics*, 1989. [Publisher chapter](https://www.cambridge.org/core/books/abs/surveys-in-combinatorics-1989/on-the-method-of-bounded-differences/AABA597B562BDA7D89C6077E302694FB)
- A. Padakandla and S. S. Pradhan, “Achievable rate region based on coset codes for multiple access channel with states,” IEEE Trans. Inf. Theory, 2016. [Author version](https://arxiv.org/abs/1301.5655)

For novelty I searched “switch MAC noncausal common state linear decoder,” “affine decoder state-dependent multiple access switch,” and “linear syndrome multiple senders defective cells.” The defective-memory construction gives the single-sender axes. The exact weighted multi-sender affine boundary uses the quotient rank inequality above. I found no matching bound for affine covers with a state-unaware selector in the sources checked.

For the unrestricted bound I also searched “switch MAC state sequence collision converse,” “multiaccess switch asymptotic alphabet sum capacity” and “noncausal switch decoding state entropy.” The earlier attempts compare message-indexed output labels in a fixed message slice. The state-sequence collision proof here uses the opposite indexing, which allows reliable decoding to control the number of active codewords sharing prescribed symbols. I did not find this bound or the matching large-alphabet gap in the primary sources checked.
