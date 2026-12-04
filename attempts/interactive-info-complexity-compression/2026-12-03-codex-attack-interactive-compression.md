---
problem: interactive-info-complexity-compression
date: 2026-12-03
attempter: codex-attack-interactive-compression
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

There are finite correlated inputs with less than $3.17$ bits of mutual information and an explicit product-mixture variable revealing only $2\log_2 k+O(1)$ bits about the pair. Sampling a common component label for any product decomposition of these inputs requires $\Omega(k)$ communication and $\Omega(k)$ external information. Both orders are attained for the explicit mixture, giving a sharp exponential overhead in either party's information about its label. The color of the planted intersection gives a Boolean candidate for separating communication from external information. Its two costs are both $\Theta(k)$ at the catalog's error thresholds.

## Approach

I tested whether a hard common element could yield a Boolean function with a private-coin protocol of sublinear external information. The common element has logarithmic information about the inputs, and its color has at most one bit. A planted intersection gives a lower bound on computing its color by applying Razborov's rectangle inequality to two copies. To evaluate the source protocol requirement, I prove an information lower bound by applying the inequality to a modified protocol whose per-party likelihood ratios have a uniform cap. The same argument tests the product-mixture method in *2026-12-03-codex-wave-interactive.md*.

Use bits throughout. For each positive integer $k$, use two disjoint color classes of size $N=16k^2$ each. Each input consists of a $k$-subset in each color. Choose $Z$ uniformly in the union of the two classes. Independently on each side, choose a uniform input subject to containing $Z$. Write $\mu$ for the law of the input pair, $K=|X\cap Y|$, and $C(Z)$ for the bit indicating red. All shared outputs below are determined by the public seed and the transcript.

## Claims

1. **[proved]** The planted variable satisfies
   $$
   X\perp Y\mid Z,\qquad I(X;Z)=I(Y;Z)=\log_2(16k),\qquad
   I(X,Y;Z)=2\log_2 k+O(1).
   $$
   The marginal dependence satisfies $I(X;Y)\le 3+\log_2(9/8)<3.17$.
2. **[proved]** Let $W$ be any finite variable extending $\mu$ such that each positive-probability conditional law $(X,Y)\mid W=w$ has rectangular support. Any finite protocol with common output $\widehat W$ and
   $\|P_{XY\widehat W}-P_{XYW}\|_{\rm TV}\le 1/3$ has external information $\Omega(k)$ under $\mu$, and hence communication $\Omega(k)$. This includes every exact product decomposition and every component whose law has a finite two-sided multiplicative density bound relative to a product law. For $W=Z$, an $O_\eta(k)$-bit protocol achieves any fixed joint variation error $\eta>0$.
3. **[proved]** The total Boolean function $f(x,y)=\mathbf1\{x\cap y\text{ contains red}\}$ has external information $\Omega(k)$ at error $1/3$ under $\mu$, and communication $O(k)$ at error $1/10$, in the frozen protocol model. The same external-information lower bound holds for a common output $\widehat B$ satisfying $\|P_{XY\widehat B}-P_{XY,C(Z)}\|_{\rm TV}\le1/3$. A protocol can attain any fixed joint variation error for this bit using $O_\eta(k)$ communication.

4. **[proved]** Suppose $\lambda_0,\lambda_1$ are supported on opposite Boolean labels, and there is a law $\rho$ such that $\lambda_i(D)\ge a\rho(D)-\epsilon$ for every input rectangle $D$ and $i=0,1$, where $0<a\le1$ and $0<\epsilon\le1$. Under the equal mixture of $\lambda_0,\lambda_1$, error at most $a/4$ forces external information $\Omega_a(\log_2(1/\epsilon))-O_a(1)$.

## Details

### 1. The planted law

Under the product $\mu_X\mu_Y$, both sides are independently uniform on the color-constrained inputs. Given $Z=z$, each side's density relative to its own marginal is $(N/k)\mathbf1\{z\in x\}$. Averaging the product of the densities over $z$ gives
$$
\frac{d\mu}{d(\mu_X\mu_Y)}(x,y)=\frac{N}{2k^2}|x\cap y|=8|x\cap y|.
$$
The posterior of $Z$ given the two inputs is uniform on their intersection. Given a single input, it is uniform on that party's $2k$ elements. These facts give the claimed information identities because $H(Z)=\log_2(2N)$ and
$$
\mathbb E_\mu K=1+\frac{(k-1)^2}{N-1}+\frac{k^2}{N}\le \frac98.
$$
In particular, $\mathbb E_\mu\log_2 K\le\log_2(9/8)$. The marginal dependence follows by averaging $\log_2(8K)$. Let $q=\mu(K=1)$. Since $K\ge1$ almost surely, $q\ge7/8$.

### 2. Rectangles and external information

In a single color, write $\xi_j$ for the uniform distribution on pairs of $k$-subsets with intersection size $j$, for $j=0,1$. Razborov's Main Lemma on a universe of size $4k-1$ implies that for absolute $a>0$ and $\epsilon_k=2^{-\Omega(k)}$, every rectangle $D$ satisfies
$$
\xi_1(D)\ge a\xi_0(D)-\epsilon_k.
$$
For our larger universe, choose a uniformly random injection from a $4k-1$ element universe into the color class. The preimage of $D$ stays a rectangle and the image law of the uniform pair of type $j$ is uniform of type $j$ in the larger class. Averaging gives the displayed bound with the same constants. Define $\lambda_{ij}=\xi_i^{\rm red}\otimes\xi_j^{\rm blue}$, viewing the two color inputs of each party as that party's complete input. Fixing the blue pair leaves a red rectangle and fixing the red pair leaves a blue rectangle. Integration therefore gives
$$
\lambda_{10}(D)\ge a\lambda_{00}(D)-\epsilon_k,\qquad
\lambda_{01}(D)\ge a\lambda_{00}(D)-\epsilon_k.                 \tag{1}
$$
By the planted density formula, $\nu=\mu(\cdot\mid K=1)$ is the equal mixture of $\lambda_{10}$ and $\lambda_{01}$.

Here is the likelihood cap used to extend (1) to low-external-information protocols. For any finite protocol of external information $J$ under an input law $\nu$, and any fixed $0<\delta<1$, there is a modified protocol that preserves its joint law of inputs and shared output within variation $\delta$. For each public seed $r$, its transcript probability kernel has the form
$$
P(t\mid x,y,r)=u_{r,t}(x)v_{r,t}(y),\qquad
\|u_{r,t}\|_\infty\|v_{r,t}\|_\infty
 \le 2^{O_\delta(J+1)}Q_r(t),                                  \tag{2}
$$
where $Q_r$ is a probability law on transcripts. This is the upper-likelihood half of the Braverman–Minzer universal-external-information construction. The following proof uses only the upper cap and preserves the joint law of a common output with an arbitrary finite alphabet.

For a fixed seed $r$, write each original message probability conditional on history using the speaking party's input. Such local kernels exist because the tapes consistent with a fixed transcript history form a Cartesian product. Simulate the original protocol by drawing each transmitted bit from its local conditional law and choosing arbitrary legal laws at histories with a zero local denominator. To smooth this protocol, encode each intended bit by repeated independent randomized response with probability $2/3$ of transmitting that bit. The sender and receiver use majority decoding in the subsequent local kernels and in the output rule. The sender draws the intended bit once per block using independent private randomness. The probability that any decoded bit differs from the intended one is at most $\zeta$ for any prescribed $\zeta>0$ by choosing a sufficiently large odd block length. The other side can send deterministic padding to fit the alternating convention. Suppress these padding positions throughout this argument.

For comparison, take the original transcript and pass each of its bits independently through the same response channel. This comparison raw transcript has external information at most $J$ by data processing. Coupling corresponding response blocks makes the raw transcripts of the smoothed and comparison protocols agree whenever each original bit decodes correctly. Let $E$ be their disagreement indicator and $U=(X,Y)$. Conditioning on $E$ in each conditional entropy $H(U\mid R,\text{raw transcript})$ changes it by a number between zero and $H(E)$. The two conditioned entropies agree on $E=0$ and differ by at most $\log_2|\mathcal X\times\mathcal Y|$ on $E=1$. Thus the information cost of the smoothed protocol is at most $J+h_2(\zeta)+\zeta\log_2|\mathcal X\times\mathcal Y|$ for $\zeta<1/2$, which can be made at most $J+1$ with variation loss at most $\delta/2$.

Use the actual transcript marginal of the smoothed protocol under $\nu$, conditional on the seed, for $Q_r$. Both the actual and reference one-step conditional probabilities for either bit lie in $[1/3,2/3]$, because each conditional response is a mixture over the intended bit. Along an actual path, let $A_i$ be the product, over Alice's transmitted bits through time $i$, of her local conditional probability divided by that under $Q_r$. Define $B_i$ analogously. Given the input pair, seed and history, the expected increment of either log ratio is nonnegative by the KL divergence identity on the corresponding turns. Their positive log parts are therefore nonnegative submartingales. Also $1/A_i$ and $1/B_i$ are nonnegative martingales with initial value one, by summing the reference one-step probabilities. The terminal negative part of each log has expectation at most $1/\ln 2$, using $\Pr(-\log_2 A_L>s)\le 2^{-s}$ and its Bob analogue. The sum of the expected positive terminal log parts is at most $J+1+2/\ln 2$, because $\log_2 A_L+\log_2 B_L$ is the smoothed information density. Stopping at the first positive log exceeding $M$ and using the submartingale property gives
$$
\Pr\{\max_i\log_2 A_i>M\text{ or }\max_i\log_2 B_i>M\}
\le (J+1+2/\ln 2)/M .
$$
All expectations include the public seed.

In the modified protocol, each party permanently switches to drawing from $Q_r$'s predictive probabilities on their own turns if their log ratio exceeds $M=2(J+1+2/\ln 2)/\delta$. Each party can check its own ratio from its input, the seed and the visible history. Crossing the threshold multiplies a party's ratio by at most two, and all subsequent predictive draws keep that party's ratio constant. The joint probability of any transcript factors into the two local products with ratios at most $2^{M+1}$ uniformly over inputs. This proves (2). The modification couples to the smoothed protocol until a threshold crossing, at total additional variation cost at most $\delta/2$. There are finitely many histories and all random draws in the construction can be realized by finite random tapes. The original output rule receives the majority bits of the resulting raw transcript.

If probability measures $\lambda,\rho$ obey $\lambda(D)\ge a\rho(D)-\epsilon$ for all rectangles, layer-cake integration gives
$$
\mathbb E_\lambda[u(X)v(Y)]
\ge a\mathbb E_\rho[u(X)v(Y)]-\epsilon\|u\|_\infty\|v\|_\infty
$$
for each bounded nonnegative product kernel, by integrating over the rectangular superlevel sets. Applying this to a selected set of transcripts and summing (2), the total additive loss is at most $\epsilon\,2^{O_\delta(J+1)}$, independent of transcript length. The same bound holds if a constant number $d$ of deterministic local verification bits are appended to the modified protocol. In (2), extend the reference by $d$ independent fair bits and enlarge the factor by $2^d$.

For the general comparison in Claim 4, apply the cap with $\delta=a/8$. For each transcript predicting $1-i$, use $\lambda_i$ in the integrated rectangle inequality. The resulting error under the equal mixture is at least $(a-\epsilon\,2^{2(M+1)})/2$, because the $\rho$-transcript probabilities sum to one. The same error is at most $a/4+a/8$, so $2(M+1)\ge\log_2(a/(4\epsilon))$. Substituting the choice of $M$ proves the claim.

Two operations preserve the external-information estimates. First, $\mu\ge q\nu$ gives $I_\nu\le I_\mu/q$ for any fixed protocol. For each seed, compare the same conditional transcript channel $V_{x,y}$ to the marginal $V_\mu$. Its average divergence under $\nu$ is at most $1/q$ times its value under $\mu$, and is at least the information under $\nu$. Second, the group of within-color permutations and a possible swap of the two colors acts transitively on the support of $\nu$ and preserves $\nu$. Applying an independent uniform public element of this group to the inputs leaves information under $\nu$ unchanged and makes the transformed pair uniform in that support for any fixed unique-intersection input. For $m$ repetitions on independently transformed inputs with fresh coins, the total cost under $\nu$ is at most $m$ times the original cost under $\nu$. This follows from conditional independence of the transcript copies given inputs and public randomness, and subadditivity of their joint entropy given public randomness.

### 3. Lower bound for any product-component label

Write the positive-probability conditional support for label $w$ as $D_w=A_w\times B_w$. Each $D_w$ lies in $\{K\ge1\}$, because $\mu$ is a nonnegative mixture of these conditionals. Outside the label support, take $D_w$ empty. The parties can test whether an actual input pair is in $D_{\widehat W}$ with two local bits after observing the same $\widehat W$. Under the target joint law this test always succeeds. A sampler at joint variation error at most $1/3$ has rejection probability at most $1/3$ under $\mu$, and at most $1/(3q)\le8/21$ under $\nu$. All tests fail on every disjoint input pair, irrespective of the sampler's behavior there.

Repeat the sampler $m$ times after independent public permutations and color swaps. For each trial use the membership test on its transformed inputs and accept if any trial passes. For each original unique-intersection pair, the chance that all tests fail is at most $(8/21)^m$. Choose fixed $m$ so this is less than $a/4$. Apply (2) to the combined sampler transcript, calibrating it under $\nu$, with variation $\delta<a/4$. The information used for this cap is $J\le m I_\mu/q$, where $I_\mu$ is the external information of the original sampler. After capping, the parties read the simulated label for each trial and append the $2m$ genuine membership bits. The resulting rejection probability is less than $a/2$ under $\nu$, and equals one under $\lambda_{00}$. By averaging (1), $\nu(D)\ge a\lambda_{00}(D)-\epsilon_k$ for rectangles. Applying the integrated inequality to all reject transcripts gives
$$
\Pr_\nu(\mathrm{reject})\ge a-\epsilon_k\,2^{O(I_\mu+1)}.
$$
Consequently $I_\mu=\Omega(k)$. A fixed-length binary transcript has information at most its length, proving the communication lower bound.

### 4. The Boolean problem and the planted color bit

For either a function protocol at error at most $1/3$ under $\mu$ or the approximate color sampler in Claim 3, the probability of giving the wrong unique-intersection color under $\nu$ is at most $1/(3q)$. For the sampler, test the joint law on the event that $K=1$ and the output differs from that deterministic color. Symmetrize using the same group as above and flip the returned bit whenever the public transformation swaps colors. On every unique-intersection pair, the resulting error is at most $8/21<1/2$. A fixed number of independent copies followed by majority brings it below $a/8$, with external information under $\nu$ at most a constant times $I_\mu$. Apply (2) with $\delta<a/8$ to obtain an error under $\nu$ below $a/4$.

For a leaf predicting blue apply (1) with $\lambda_{10}$, and for a leaf predicting red use $\lambda_{01}$. Under $\nu$ each class has weight $1/2$. For each seed the transcript weights under $\lambda_{00}$ sum to one, yielding for the modified protocol
$$
\Pr_\nu(\mathrm{error})\ge \tfrac12\bigl[a-\epsilon_k\,2^{O(I_\mu+1)}\bigr].
$$
The error below $a/4$ forces $I_\mu=\Omega(k)$.

### 5. Matching protocol for the planted representation

A sparse-intersection protocol using the random-set filtering idea of Håstad and Wigderson suffices. Maintain subsets $A\subseteq X$, $B\subseteq Y$ containing $X\cap Y$, initially $A=X,B=Y$. A fresh public list contains independent masks, each keeping each universe element with probability $1/2$. Alice transmits the first index $j\ge1$ whose mask contains $A$, and Bob intersects $B$ with this mask. The geometric index has mean $2^{|A|}$. A binary Elias gamma code uses at most $2\log_2 j+1$ bits, so Jensen's inequality gives expected length at most $2|A|+1$. The chosen mask is a uniform mask conditional on containing $A$. Every element of $B$ outside the true intersection lies outside $A$ and survives with probability $1/2$. Use a fresh list for Bob to send an analogous index and shrink $A$. The same argument applies conditionally on either current pair of subsets.

After $j$ complete cycles the expected size of each set, conditional on the original inputs, is $K+(2k-K)2^{-j}$. Use $\lceil\log_2(2k)\rceil$ cycles. Since $\mathbb E K\le9/8$, the expected communication of the indices under $\mu$ is $O(k)$, including per-cycle overhead. Alice sends her remaining set using a fixed-length element index and a size field, at expected cost $O(\log(k+1))$. Bob intersects that set with $B$ to recover the true intersection. He can send its red-existence bit for $f$, or send the first intersection element in an independent uniform public permutation of the universe. That element has the exact conditional law $P(Z\mid x,y)$. Its color gives the exact conditional color law in the uncapped protocol.

Stop within a deterministic budget $O(k/\eta)$ and declare an arbitrary common output on abort. The probability of abort under $\mu$ is at most $\eta$ by Markov's inequality, so coupling to the untruncated run gives the function and joint-law error bounds. Dummy bits give the deterministic alternating schedule and fixed length at constant overhead. On finite alphabets the capped protocol induces a probability distribution over finitely many deterministic communication trees with transcript-determined outputs, giving finite public randomness.

## Verification

The bounds concern transcript external information with the public seed conditioned on. They are uniform over protocol length, round count and private tape sizes. The conditional-law bounds use $q\ge7/8$, so amplification starts from a strict error margin at the $1/3$ threshold. The membership checks in Claim 2 are applied after the likelihood cap to retain exact rejection of disjoint pairs. The argument uses analytic inequalities and the cited Razborov lemma.

## Dead ends

The colored-intersection construction has large communication cost even though its natural Boolean output carries at most one bit. To refute the conjecture this way would require a source protocol with $o(k)$ external information. Claim 3 rules out that route for this family, including attempts to hide unsuccessful intersection probes with private coins. The general Boolean conjecture remains open. The known Ganor–Kol–Raz search separation and the Braverman–Kol compression bound depending on the original length leave the frozen Boolean question open. The product-mixture result leaves open reductions that use the conditional product laws analytically without sampling a shared component label.

## Novelty check

I read both earlier attempts and searched for “interactive compression mixture of product distributions,” “Wyner common information sampling latent product decomposition set intersection exponential communication posterior,” and “distributed sampling product mixture posterior common information sparse set intersection communication complexity rectangle cover.” Razborov proves the needed rectangle inequality, and Gavinsky transfers it to sparse intersection. Oshman and Roth study communication bounds for finding intersections, including an obstruction on correlated inputs. Braverman and Minzer bound external information using relative discrepancy, and their universal-external-information construction motivates (2). The present application needs only a fixed positive one-sided rectangle comparison after amplification. I did not find a prior external-information lower bound for sampling every product decomposition of this same law or for its one-bit projection. The matching $O(k)$ protocol uses existing sparse filtering ideas.

## References

- Prior attempts *2026-12-02-codex-open-network.md* and *2026-12-03-codex-wave-interactive.md*.
- A. A. Razborov, [On the distributional complexity of disjointness](https://people.cs.uchicago.edu/~razborov/files/dis.pdf), *Theoret. Comput. Sci.*, 1992, Main Lemma.
- D. Gavinsky, [Classical interaction cannot replace a quantum message](https://eccc.weizmann.ac.il/report/2007/058/), ECCC TR07-058, §5.
- J. Håstad and A. Wigderson, [The randomized communication complexity of set disjointness](https://theoryofcomputing.org/articles/v003a011/), *Theory Comput.*, 2007.
- D. Huang, S. Pettie, Y. Zhang, and Z. Zhang, [The communication complexity of set intersection and multiple equality testing](https://arxiv.org/abs/1908.11825), version 2, 2020.
- R. Oshman and T. Roth, [The communication complexity of set intersection under product distributions](https://doi.org/10.4230/LIPIcs.ICALP.2023.95), *ICALP*, 2023.
- M. Braverman and D. Minzer, [New separations results for external information](https://doi.org/10.1145/3406325.3451044), *STOC*, 2021. [Full proof version](https://arxiv.org/abs/2103.04049), Definition 3.6 and Lemma 3.8.
- M. Braverman and G. Kol, [Interactive compression to external information](https://doi.org/10.1145/3188745.3188956), *STOC*, 2018.
- A. Ganor, G. Kol, and R. Raz, [Exponential separation of communication and external information](https://doi.org/10.1137/16M1096293), *SIAM J. Comput.*, search separation.
- A. A. Sherstov, [Compressing interactive communication under product distributions](https://doi.org/10.1137/16M109380X), *SIAM J. Comput.*, 2018.
- [A note on exact external information complexity](https://arxiv.org/abs/2611.11488), 2026, studies the prior-free zero-error Boolean objective.
