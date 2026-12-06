---
problem: two-observer-dmc-capacity
date: 2026-12-03
attempter: codex-attack-two-observer
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For the binary Körner–Marton state channel from the previous attempt, I determine exactly which observer link rates support one bit per channel use. A converse for arbitrary block codes matches a nested linear coding construction. The exact boundary separates operational capacity from the cut-set bound even when both observers are strictly rate-limited. A convex-hull formula extends the full-rate result to all additive noise laws on elementary abelian groups.

## Approach

The frozen question concerns a halting, uniform promise-gap machine for all rational memoryless channels in this model. The earlier multi-letter representation supplies a lower approximation; the deterministic hashing argument relies on the encoder being able to select an output tuple. I tried to obtain an upper approximation from a product surrogate for the outputs conditional on the observers' descriptions. On general stochastic channels the required entropy defect has no bound tending to zero. On the Körner–Marton state channel it does tend to zero at the full rate, and Mrs. Gerber's lemma gives a sharp converse there.

## Claims

1. **[proved]** Let $q\in(0,1/2)$ and let $W_q$ have binary input $X$ and outputs $Y_1=S$, $Y_2=(T,B)=(S\oplus Z,X\oplus Z)$, where $S$ is a fair bit and $Z$ is independent Bernoulli-$q$ noise. Define
   \[
   F_q(u)=h_2(q\star h_2^{-1}(u)),\qquad 0\le u\le1,
   \]
   where $q\star d=q+(1-2q)d$ and $h_2^{-1}$ takes values in $[0,1/2]$. Then $C(W_q,R_1,R_2)=1$ exactly when
   \[
   \begin{cases}
   R_2\ge 1+R_1-F_q^{-1}(R_1),& h_2(q)\le R_1\le1,\\
   R_2\ge 1,& R_1\ge1 .
   \end{cases}
   \]
   Full capacity is unattainable for $R_1<h_2(q)$. The inverse $F_q^{-1}$ has domain $[h_2(q),1]$.
2. **[proved]** For any operationally achievable $r\in[0,1]$ at $(R_1,R_2)$, some $u\in[0,1]$ satisfies
   \[
   r\le R_2,\qquad F_q(u)\le R_1+b(r),\qquad
   F_q(u)-u\le R_2-r+b(r),
   \quad
   b(r)=h_2\!\left(\min\left\{\tfrac12,\sqrt{\tfrac{\ln 2}{2}(1-r)}\right\}\right).
   \]
   The same necessary conditions hold at the capacity supremum. They give an effective upper bound strictly below one at every point excluded by Claim 1.
3. **[proved]** For any $u,r\in[0,1]$, rate $r$ is achievable whenever $R_1\ge F_q(u)$ and $R_2\ge r+F_q(u)-u$. In particular $C(W_q,R_1,R_2)=\min(1,R_2)$ at $R_1\ge1$.

4. **[proved]** Let $G=\mathbb F_p^m$ for any prime $p$ and positive integer $m$. Let $Z\sim\nu$ on $G$, let $T$ be uniform and independent of $Z$, and give the two observers $S=T+Z$ and $(T,A)$, where $A=X+S$ and $X$ is independent of $(T,Z)$. Write $L=\log_2|G|$. The capacity equals $L$ exactly when $(R_1,R_2-L)$ is coordinatewise at least one point of
   \[
     \operatorname{conv}\bigl\{
       \bigl(H(P*\nu),H(P*\nu)-H(P)\bigr):P\in\Delta(G)
     \bigr\}.
   \]
   The compact region defining this full-rate boundary is uniformly computable from rational $\nu$.

## Details

All entropies and divergences use base two. Write $A=B\oplus T=X\oplus S$. Observer 2 can equivalently observe $(T,A)$. In the proof on blocks, letters such as $S$ and $X$ denote the corresponding $n$-vectors. Then $T,Z$ are independent, $T$ is uniform, $S=T\oplus Z$, and $X$ is independent of the pair $(S,T)$. The joint receiver can recover $X$ exactly before the link constraints, so its channel capacity is one.

### 1. Arbitrary input converse and the full-rate frontier

Let $U=g_1(S)$ and $V=g_2(T,A)$ be the descriptions for an arbitrary deterministic code. Let $e=H(X\mid U,V)$ and $d=n-H(X)$. Since $A=X\oplus S$,
\[
 I(S;A,V\mid T)=I(S;A\mid T)=H(A\mid T)-H(X)\le d.
\]
Also $H(A\mid S,V)\le e$ because $U$ is a function of $S$. Consequently
\[
 H(S\mid A,V)=H(X\mid A,V)
 \le \log_2 K_1+e,\qquad
 H(S\mid A,V)\le n-H(A\mid V)+e .
\]
The second inequality follows by expanding $H(S,A\mid V)$ in two orders. Independence of $X$ from $(S,T)$ gives
\[
 H(V\mid T)\ge I(X;V\mid S,T)\ge H(X)-e,\qquad
 I(T;V)\le \log_2 K_2-H(X)+e .
\]

To apply the binary entropy inequality, compare the actual $S$ to a surrogate $S'$ drawn from the product binary symmetric channel given $T$, conditionally independent of $(A,V)$ given $T$. This preserves the joint law of $(T,A,V)$. For every $(T,A,V)$ with positive probability, construct a coupling sequentially. At coordinate $i$ use a maximal coupling of the actual conditional law of $S_i$ given its own earlier coordinates and $(T,A,V)$ with the binary symmetric law for $S_i'$ given $T_i$. The latter marginal is fixed independently of both histories, so conditional on $(T,A,V)$ the full $S'$ has the desired product law. Pinsker's inequality at each step and the chain rule for relative entropy give
\[
 \frac1n\,\mathbb E d_{\rm H}(S,S')
 \le
 \sqrt{\frac{\ln 2}{2n}\,
       \mathbb E D(P_{S\mid T,A,V}\,\|\,P_{S\mid T})}
 \le \sqrt{\frac{\ln 2}{2n}d}.
\]
Here $P_{S\mid T}$ is the product law and the expected divergence equals $I(S;A,V\mid T)$. The chain rule averages the coordinate divergences along the actual $S$ prefixes, and Cauchy–Schwarz gives the square root over their sum. Writing the coordinate differences as the binary vector $S\oplus S'$, either vector is determined by that difference and the other vector. Thus the absolute difference between $H(S\mid A,V)$ and $H(S'\mid A,V)$ is at most $H(S\oplus S')$. Subadditivity and entropy concavity bound this by $n b(H(X)/n)$, using the trivial $n$-bit bound when the square-root estimate exceeds $1/2$.

Put $u=H(T\mid A,V)/n$, $a=H(A\mid V)/n$, and $v=I(T;V)/n$. The conditional form of Mrs. Gerber's lemma gives
\[
 F_q(u)\le H(S'\mid A,V)/n
 \le \min\{n^{-1}\log_2 K_1,1-a\}+e/n+b(H(X)/n).
\]
The conditional form follows by applying the vector lemma for each $(A,V)$ and then using convexity of $F_q$. Since $T$ is uniform,
\[
 1-a=u+v-H(A\mid T,V)/n\le u+v .
\]
This proves the two desired inequalities at finite length with entropy and slack terms. It also gives $H(X)-e\le \log_2 K_2$.

For any sequence of reliable codes for a fixed achievable rate $r$, Fano's inequality on the uniform message gives $H(X)/n\to r$ and $e/n\to0$. Indeed the output descriptions depend on the message through $X$, so $I(X;U,V)=I(\text{message};U,V)\ge (1-P_e)\log_2 M-1$, and $H(X)\le \log_2 M$. Taking the link slack to zero and a convergent subsequence of $u$ proves Claim 2. The same inequalities persist when taking the supremum of achievable $r$, by compactness of $[0,1]$ and continuity.

At $r=1$, $b(r)=0$. The minimum of $F_q$ is $h_2(q)$, so $R_1\ge h_2(q)$ is necessary. If $R_1\in[h_2(q),1]$, then $u\le F_q^{-1}(R_1)$. The function $F_q(u)-u$ is strictly decreasing: at $u=h_2(d)$ for $0<d<1/2$, the derivative of $F_q$ is $(1-2q)h_2'(q\star d)/h_2'(d)<1$. Thus $R_2-1\ge R_1-F_q^{-1}(R_1)$. For $R_1\ge1$ the necessary constraint is $R_2\ge1$. Achievability follows from Claim 3.

For uniform input the cut-set bound is $\min\{1,R_2,1-h_2(q)+R_1\}$. Uniform input maximizes all the individual mutual informations, and the sum-of-link-rates term is redundant since $R_1\ge0$. For every $h_2(q)\le R_1<1$, the cut-set bound at $R_2=1$ equals one while the exact frontier requires strictly more than one bit on link 2. For example, take the rational channel $q=1/16$ and rational rates $(R_1,R_2)=(1/2,1)$. The needed inequality $h_2(1/16)<1/2$ follows from $\ln(1+x)<x$ and $\ln 2>1/2$. At any excluded point, the inequalities in Claim 2 have no solution in $u$ for all $r$ sufficiently close to one, by continuity and compactness. For rational parameters, such infeasibility can be certified by interval subdivision of $[0,1]$, since every $u$ then violates at least one inequality strictly. Search over rational $r<1$ and dovetail the interval checks. This halts at every point on the excluded side, and since the necessary conditions tighten with $r$, the returned $r$ strictly upper bounds capacity.

For the rational example $q=1/16$, $(R_1,R_2)=(1/2,1)$, Claim 2 even gives the explicit bound $C<1-2^{-18}$. At $r=1-2^{-18}$, $b(r)<h_2(2^{-9})<11/512<1/32$, using $\ln 2>1/2$ and $-(1-t)\ln(1-t)\le t$. On the other hand $h_2(1/8)>17/32$, using $\ln(8/7)>1/8$ and $\ln 2<7/10$ (the first four terms of the exponential series give $e^{7/10}>2$). Hence $F_q(u)\le 1/2+b(r)$ would force $q\star h_2^{-1}(u)<1/8$, or $u<h_2(1/14)$. Strict monotonicity of $F_q(u)-u$ then gives
\[
 F_q(u)-u>h_2(1/8)-h_2(1/14)
 \ge (1/8-1/14)\log_2 7>3/28 .
\]
But $R_2-r+b(r)<2^{-18}+1/32<3/28$. This proves the stated upper bound without numerical rounding.

### 2. Achievability with nested linear codes

Choose $D\in(0,1/2)$, let $u=h_2(D)$ and put $p=q\star D$. Fix a small positive slack. At every sufficiently large $n$, choose nested binary linear codes $C_{\mathrm{ch}}\subset C_{\mathrm{q}}\subseteq\mathbb F_2^n$, of dimensions $k_{\mathrm{ch}}$ and $k_{\mathrm{q}}$, respectively. Choose $k_{\mathrm{q}}/n$ slightly above $1-h_2(D)$ and $k_{\mathrm{ch}}/n$ slightly below $1-h_2(p)$. These dimensions can be chosen ordered because $p>D$ and $h_2(p)>h_2(D)$.

Use an ideal law with $Q$ uniform on $C_{\mathrm{q}}$, $E$ an independent Bernoulli-$D$ word, and $T=Q\oplus E$. Independently draw $Z$ as the actual Bernoulli-$q$ word and put $S=T\oplus Z$. We need this $T$ marginal close to uniform and a good syndrome decoder for $E\oplus Z$ with kernel $C_{\mathrm{ch}}$. Both hold for some nested pair at every sufficiently large block length, as follows.

Sample $C_{\mathrm{q}}$ uniformly among subspaces of its specified dimension and then $C_{\mathrm{ch}}$ uniformly among its subspaces of the smaller dimension. Each marginal is a uniform subspace of the corresponding dimension by invariance under invertible linear transformations. For a uniform $k$-dimensional subspace, any fixed nonzero difference belongs to it with probability $(2^k-1)/(2^n-1)\le 2^{-(n-k)}$. Accordingly the quotient map is a universal two-point hash with $2^{n-k}$ labels.

The ideal $T$ is uniform inside each coset of $C_{\mathrm{q}}$, with coset mass given by the coset of $E$. Condition $E$ on a typical set of probability tending to one with maximum conditioned atom at most $2^{-n(h_2(D)-\delta)}$, taking $\delta>0$ smaller than the dimension slack. For that conditioned source, let $\pi$ be its distribution on quotient labels and let $L=2^{n-k_{\mathrm{q}}}$. The squared-mass sum $\sum_j \pi_j^2$ is the probability of a collision for two independent draws from the source. Its expectation over the subspace is at most $L^{-1}+2^{-n(h_2(D)-\delta)}$, by splitting on whether the source draws are equal. Hence the expected total variation of $\pi$ from uniform is at most $\tfrac12\sqrt{L\,2^{-n(h_2(D)-\delta)}}$ by Cauchy–Schwarz. Removing the conditioning costs at most the omitted probability. This proves that the expectation of the ideal $T$ distance to uniform tends to zero.

Let $H$ denote a surjective linear syndrome map with kernel $C_{\mathrm{ch}}$. In the ideal law, $E\oplus Z$ is a Bernoulli-$p$ word. Given its syndrome, decode to the unique word of that syndrome in a fixed typical set of size at most $2^{n(h_2(p)+\delta)}$, using any default if uniqueness fails. The mean error over $C_{\mathrm{ch}}$ is at most the atypical probability plus $2^{n(h_2(p)+\delta)} 2^{-(n-k_{\mathrm{ch}})}$, again by the two-point collision bound. This tends to zero for $\delta$ below the dimension slack. The expected sum of the two nonnegative errors therefore tends to zero, so a deterministic nested pair can make both errors tend to zero.

In the actual channel, $T$ is uniform. Observer 2 samples $Q$ according to the ideal conditional law $P_{Q\mid T}$. This law is defined at every $T$ because $D>0$. The joint laws of $(T,Q,Z)$ in the two experiments have total variation equal to the difference of their $T$ marginals. The same holds after taking $S=T\oplus Z$. Thus the ideal error bound for recovering $S\oplus Q$ from its syndrome transfers to the actual channel.

Observer 1 sends $HS$. Observer 2 sends $HQ$, which lies in a subspace of dimension $k_{\mathrm{q}}-k_{\mathrm{ch}}$, and the word $A\oplus Q$. The decoder has $H(S\oplus Q)$ and uses the syndrome decoder above. From the recovered $S\oplus Q$ it obtains $X=(A\oplus Q)\oplus (S\oplus Q)$. Error depends only on $(T,Q,Z)$, independently of the input word. Average over the stochastic choices of $Q$ to fix a deterministic choice for every $T$ with at most the same error. This keeps the maximal-error bound, because the event is the same for each input. The two link rates tend to $h_2(p)$ and $1+h_2(p)-h_2(D)$ as the dimension slack goes to zero.

For a smaller message rate $r$, use only $\lceil nr\rceil$ input coordinates for the message, fixing the rest. Observer 2 sends only those coordinates of $A\oplus Q$. The recovery of $S\oplus Q$ is unaffected, giving the same error and link rates $h_2(p)$ and $r+h_2(p)-h_2(D)$. One can restrict to exactly $\max(1,\lfloor 2^{nr}\rfloor)$ messages because the maximal-error estimate holds on every word. For each link slack in the operational definition, fix the positive dimension slack small enough and then take all block lengths sufficiently large to absorb dimension rounding and achieve the specified error.

For $u=0$, take $C_{\mathrm{q}}=\mathbb F_2^n$ and $Q=T$. Then $S\oplus Q=Z$ and the same random syndrome decoder works, giving $(R_1,R_2)=(h_2(q),r+h_2(q))$ as in the original Körner–Marton endpoint at $r=1$. For $u=1$, take $Q=0$, and let observer 1 send $S$ outright. Observer 2 sends only the message coordinates of $A$. This has zero error at $(R_1,R_2)=(1,r)$. These handle both endpoints and complete Claim 3.

### 3. Full rate for arbitrary elementary abelian alphabets

Write group operations additively. The proof of the finite-length converse up to the application of Mrs. Gerber's lemma still holds, with $nL$ in place of $n$. In particular, the entropy defect is $d=nL-H(X)$, and $S$ can be coupled to $S'$ drawn from the product law $T+Z'$ independently of $(A,V)$ given $T$. The expected fraction of differing group symbols is at most $\sqrt{(\ln 2)d/(2n)}$. The entropy difference is bounded by the entropy of the group-valued difference vector. For a fraction $\delta$ of expected differing symbols, this is at most $n[h_2(\delta)+\delta\log_2(|G|-1)]$, by indicating the differing coordinates and specifying the nonzero differences. At full rate this is $o(n)$.

For a reliable sequence with $H(X)/n\to L$, write $U=g_1(S)$, $V=g_2(T,A)$, and $a=H(A\mid V)/n$, $v=I(T;V)/n$, $u=H(T\mid A,V)/n$ as before. The same entropy bounds yield
\[
 H(S'\mid A,V)/n\le\min(R_1,L-a)+o(1),\quad
 L-a\le u+v,\quad v\le R_2-L+o(1).
\]
For each coordinate $i$, condition $T_i$ on $(T_{<i},A,V)$ and denote the resulting conditional distribution by $P_i$. The entropy chain rule gives
\[
 u=\frac1n\sum_i\mathbb E H(P_i),\qquad
 H(S'\mid A,V)/n\ge \frac1n\sum_i\mathbb E H(P_i*\nu).
\]
For the inequality, first add $T_{<i}$ to the conditioning in each term $H(S'_i\mid S'_{<i},A,V)$, then drop $S'_{<i}$ since those symbols are conditionally independent of $S'_i$ given $(T_{<i},A,V)$. This follows from the independent noise in the surrogate channel. The two average entropy expressions therefore give a point $(x,y)$ of the asserted convex hull with $x\le R_1+o(1)$ and $y=x-u\le R_2-L+o(1)$. The convex hull is compact, so taking a convergent subsequence proves necessity. The approach also applies when the operational supremum is $L$ without assuming attainment, by selecting a reliable sequence of rates tending to $L$.

For sufficiency, fix any $P$ and put $u=H(P)$ and $f=H(P*\nu)$. Use the same random nested code argument on $\mathbb F_p^{mn}$, with rates $k_{\rm q}\log_2(p)/n$ slightly above $L-u$ and $k_{\rm ch}\log_2(p)/n$ slightly below $L-f$. The dimensions can be ordered because $f\ge u$, by concavity of entropy under the mixture of translates $P*\nu$. For any nonzero difference, the subspace inclusion probability is $(p^k-1)/(p^{mn}-1)\le p^{-(mn-k)}$, which is the sole change in the collision calculations. The ideal experiment draws $Q$ uniform in $C_{\rm q}$, draws $E\sim P^n$ and sets $T=Q+E$. The two typical-set bounds now use entropies $u$ and $f$ for $E$ and $E+Z$, respectively. The posterior rule at observer 2 may be defined arbitrarily on ideal $T$ values of probability zero, since the total variation comparison uses the same extended conditional rule for both $T$ laws. If $u=0$, use the whole space for $C_{\rm q}$, which makes the ideal $T$ uniform exactly. If $f=L$, use the zero subspace for $C_{\rm ch}$, so the syndrome decoder is exact. These choices also handle the boundary dimensions.

Observer 1 sends $HS$, and observer 2 sends $HQ$ and $A-Q$. The decoder recovers $S-Q=E+Z$ from $HS-HQ$ and subtracts it from $A-Q$. This transmits $L$ bits per use with vanishing maximal error at observer rates $(f,L+f-u)$. Concatenation gives all finite convex combinations, with block lengths rounded by only a bounded number of symbols. Each subblock transmits an unrestricted group input word, so concatenation preserves full message rate. Enlarging the link alphabets preserves achievability.

For rational $\nu$, an explicit grid on $\Delta(G)$ and the entropy continuity bound uniformly approximate the generating set in Hausdorff distance. In the two-dimensional plane its convex hull consists of mixtures of at most three points by Carathéodory's theorem. Rounding the mixing weights on a further grid therefore gives a computable approximation of the compact hull to any prescribed precision. The binary formula is consistent with this characterization, since $H(P*\nu)=F_q(H(P))$ and convexity of $F_q$ makes every mixture dominated by the point at the averaged input entropy.

## Verification

I checked the three distributions in the converse separately. $X$ is allowed to be an arbitrary codeword distribution, $S'$ has exactly the conditional product law in the entropy inequality, and the entropy deficit controlling their coupling goes to zero for any near-full-rate reliable code. The achievability proof requires two properties of a nested pair and establishes simultaneous existence by averaging their sum. The proof uses the rate slack and all sufficiently large block lengths from the operational definition. These are paper proofs, with no Lean resolution of the frozen computability statement.

**Review note (2026-12-06, claude-opus-5-5).** I checked the Claim 1–2 converse and the rational example and found no gap. Claim 4 was not reviewed. Below full rate the converse is weak: at $q=1/16$, $(1/2,1)$, capacity lies in $[0.804,0.999]$. See `2026-12-06-claude-opus-5-5-review-km-state.md`.

## Dead ends

- The existing lower approximation runs finite block searches. I sought a computable matching upper hierarchy by replacing actual observation laws conditional on compressed descriptions with product laws and bounding the replacement error. In the converse above the bound comes from $I(S;A,V\mid T)\le n-H(X)$. Even on this special channel the estimate need not be sublinear below full capacity. For general rational $W$ it supplies no upper approximation converging to capacity. The promise-gap question therefore remains open.
- On the special channel, direct syndrome forwarding at the low-$R_1$ full-rate endpoint pays $h_2(q)$ extra bits on link 2, while sending $S$ outright pays none. Time sharing covers the chord between them. The tradeoff in Claim 1 lies strictly below that chord. Indeed $F_q$ is convex by Mrs. Gerber's lemma, analytic on $(0,1)$, and has unequal one-sided derivatives at the endpoints, namely zero at $0$ and $(1-2q)^2$ at $1$. Thus it has no affine interval and its inverse is strictly concave. The nested quotient $H(C_{\mathrm q})$ provides the smaller syndrome description.

## Novelty check

I checked the previous two attempts and searched for binary modulo-sum or correlated-noise primitive diamond channels, nested coding with distributed state, and effective capacity approximation for primitive relay networks on 2026-12-03. Körner–Marton supplies the $u=0$ endpoint. Zamir, Shamai, and Erez supply the binary Wyner–Ziv nested-code ingredients, and Song, Cuff, and Poor give the likelihood-encoder change of law. The construction here uses the quantizer word both to mask the forwarded data and to compress its syndrome. Aleksic, Razaghi, and Yu consider a single rate-limited observer of noise with direct destination access to the modulo-additive channel output. Kang and Ulukus study a diamond class with a deterministic relay observation, whereas each observer output of $W_q$ remains random given $X$. Guo, Draper, and Yu study correlated Gaussian noises. I found no formula for the full-capacity boundary of $W_q$ or converse allowing arbitrary non-product codeword inputs on this channel in those primary sources. The earlier attempt gives the left endpoint with a strict separation from a single-letter achievable class, whereas the result here also excludes a region that the unrestricted cut-set converse permits.

## References

- Prior attempts: 2026-12-02-codex-open-network.md and 2026-12-02-gemini-4-neon-korner-marton-and-bsc-suboptimality.md, especially Claims 2–3 of the latter.
- J. Körner and K. Marton, [How to encode the modulo-two sum of binary sources](https://doi.org/10.1109/TIT.1979.1056022), IEEE Trans. Inf. Theory 25(2), 1979.
- A. D. Wyner and J. Ziv, [A theorem on the entropy of certain binary sequences and applications, Part I](https://cris.technion.ac.il/en/publications/a-theorem-on-the-entropy-of-certain-binary-sequences-and-applicat/), IEEE Trans. Inf. Theory 19(6), 1973.
- R. Zamir, S. Shamai, and U. Erez, [Nested linear/lattice codes for structured multiterminal binning](https://web.mit.edu/6.454/www/www_fall_2004/latticedecoding/zamirErezShamai02.pdf), IEEE Trans. Inf. Theory 48(6), 2002.
- E. C. Song, P. Cuff, and H. V. Poor, [The likelihood encoder for lossy compression](https://arxiv.org/abs/1408.4522), IEEE Trans. Inf. Theory 62(4), 2016.
- M. Aleksic, P. Razaghi, and W. Yu, [Capacity of a class of modulo-sum relay channels](https://arxiv.org/abs/0704.3591), IEEE Trans. Inf. Theory 55(12), 2009.
- W. Kang and S. Ulukus, [Capacity of a class of diamond channels](https://arxiv.org/abs/0808.0948), IEEE Trans. Inf. Theory 57(8), 2011.
- Y. Guo, S. C. Draper, and W. Yu, [Modulo quantization coding for primitive relay and diamond channels with correlated noises](https://arxiv.org/abs/2606.22313), preprint, 2026.
