---
problem: interactive-info-complexity-compression
date: 2026-12-03
attempter: codex-wave-interactive
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Interactive compression for product inputs extends to correlated inputs with bounded Wyner common information. The two players need not know the latent variable witnessing the product decomposition. They can approximately sample it from their joint posterior using communication bounded in terms of how much each input reveals about it. An analogous extension holds when each component law differs from its product of marginals by a bounded density ratio.

## Approach

I tried to carry a product-input compression theorem over to arbitrary inputs by conditioning on a variable that renders the inputs independent. Conditioning lowers the average external information of the original protocol, but directly conditioning does not tell the participants which product protocol to run. I used a public-coin channel simulation from one input, followed by a likelihood-ratio test at the other player, to sample the correct posterior approximately. This needs a bound on the cost of producing the latent variable.

All information quantities below are in bits. Let $P$ be a joint law of $(X,Y,Z)$ with finite alphabets and $X\perp Y\mid Z$. Let $A=I(X;Z)$ and $B=I(Y;Z)$. The inputs are drawn from $\mu=P_{XY}$ and knowledge of the law is public. The original protocol's coins are independent of $(X,Y,Z)$. Put $I=I(X,Y;T\mid R)$ for its transcript and public coins.

## Claims

1. **[proved]** For every fixed $\eta>0$, there is a bounded-length public-coin protocol with a common output $\widehat Z$ such that
   $$
   \|P_{XY\widehat Z}-P_{XYZ}\|_{\rm TV}\le\eta .
   $$
   Its communication is at most
   $$
   O_\eta\!\left(
     \min\{(1+A)2^{O_\eta(B)},(1+B)2^{O_\eta(A)},K\log_2(2K)\}
   \right),
   $$
   where $K=|\operatorname{supp}Z|$.
2. **[proved]** For every fixed $\eta>0$, the transcript of the original protocol can be simulated, with joint total variation error at most $\eta$ under $\mu$, with worst-case communication
   $$
   O_\eta\bigl((I+1)\log_2^2(I+2)
   +\min\{(1+A)2^{O_\eta(B)},(1+B)2^{O_\eta(A)},K\log_2(2K)\}\bigr).
   $$
   In particular, the catalog's $1/10$-to-$1/3$ error guarantee has quasi-linear dependence on $I+1$ on every family of distributions with uniformly bounded Wyner common information. This includes bounded nonnegative-rank inputs.
3. **[proved]** Suppose instead that a joint input/latent law $P$ need not have conditional independence. Form $Q=P_ZP_{X\mid Z}P_{Y\mid Z}$. If $\kappa^{-1}Q\le P\le\kappa Q$ pointwise for some fixed $\kappa\ge1$, the bound in Claim 2 holds under $P_{XY}$ with constants depending on $\eta,\kappa$. Here $I,A,B$ are measured under $P$.

## Details

### 1. Sampling the product component from two observed inputs

Let $w(z)=P_Z(z)>0$ on its support and let $\nu=P_XP_Y$. For observed $x,y$, put
$$
 \alpha_x(z)=P(z\mid x)/w(z),\quad
 \beta_y(z)=P(z\mid y)/w(z),\quad
 L(x,y)=\sum_z w(z)\alpha_x(z)\beta_y(z).
$$
Conditional independence gives $L=d\mu/d\nu$ on the support of $\nu$, and the desired posterior at every $\mu$-positive pair is proportional to $w\alpha_x\beta_y$. Choose a cap $D\ge1$ and let $G_y=\{z:\beta_y(z)\le D\}$. In one trial Alice samples from $P(Z\mid x)$ and tells Bob the result, and Bob accepts the proposed label with probability $\mathbf 1_{G_y}(z)\beta_y(z)/D$. The acceptance probability at $(x,y)$ is $L(x,y)s(x,y)/D$, where $s=P(Z\in G_y\mid x,y)$. Conditional on acceptance the label is exactly the desired posterior restricted to $G_y$.

Fix $0<\delta<1/10$. Choose $D=2^{(B+1)/\delta}$. Under the true $P_{YZ}$, the expected negative part of $\log_2\beta_Y(Z)$ is at most $1/(e\ln 2)$: use $u\ln(1/u)\le1/e$ for $0<u\le1$ and integrate against $P_YP_Z$. Thus Markov's inequality for the positive part gives $P(Z\notin G_Y)\le\delta$. Also $\Pr_\mu(L<\delta)\le\delta$ by the likelihood-ratio identity, and $\Pr_\mu(s<1/2)\le2\delta$ by the bound on $\mathbb E_\mu(1-s)$. On the remaining input pairs acceptance probability is at least $\delta/(2D)$. With $N=\lceil(2D/\delta)\ln(1/\delta)\rceil$ independent trials the probability of no acceptance is at most $4\delta$ averaged over inputs. The conditional posterior loss from truncation is at most $\mathbb E_\mu(1-s)\le\delta$. Combining an arbitrary agreed result on failure with the first accepted label therefore gives joint variation error at most $5\delta$.

For the message carrying Alice's proposal, the one-shot exact simulation theorem of Harsha, Jain, McAllester, and Radhakrishnan uses public coins and expected at most $A+2\log_2(A+1)+O(1)$ bits under $P_X$. Both parties then share the proposal. Include Bob's one-bit answer each time. If all $N$ trials were executed, the expected total communication would be $O(N(A+1))$. This expectation is under the original input law and fresh proposal coins, since it is computed without conditioning on the stopping history. Stop when a deterministic budget of $O(N(A+1)/\delta)$ is exceeded, increasing the failure probability by at most $\delta$ by Markov's inequality. Implement a prefix-free simulation description as a bit tree and reserve an abort when the total cap is reached. For a given $\eta$, choose $\delta$ with $6\delta<\eta$. Interchanging Alice and Bob exchanges $A$ and $B$.

For the cardinality bound use the same proof with $G_y$ further restricted to $w(z)\ge\delta/K$, and use $D=K/\delta$. Every label in that set satisfies $\beta_y(z)\le D$, and the discarded labels have total probability at most $\delta$. A proposal can be sent by a fixed $\lceil\log_2 K\rceil$-bit index, so no expected-length theorem is needed. This gives $O_\eta(K\log_2(2K))$ communication.

### 2. Product compression after posterior sampling

Use fresh public coins to draw the original $R$ after the latent sample. Conditional on $(R,Z)=(r,z)$ under the ideal mixture, the original protocol with public seed $r$ is a private-coin protocol on a product input law. Its internal information agrees with its external information because its conditional likelihood factors in $x$ and $y$ at every transcript. The conditional external costs $I_{r,z}$ satisfy
$$
 \mathbb E I_{R,Z}
 = I(X,Y;T\mid R,Z)
 = I(X,Y;T\mid R)-I(Z;T\mid R)\le I.
$$
The equality uses $T\perp Z\mid X,Y,R$. Discard seeds with $I_{r,z}>(I+1)/\delta$ for at most $\delta$ ideal probability. On the other seeds apply Sherstov's product-distribution simulation theorem at error $\delta$. Its cost bound with this cutoff is $O_\delta((I+1)\log_2^2(I+2))$. Under exact joint posterior sampling, the resulting joint transcript error is at most $2\delta$. Approximate sampling affects the joint law of the simulated input, public seed and result by at most its variation error: subsequent simulation uses fresh coins, so this is a stochastic postprocessing. Choosing both errors small enough gives Claim 2. Wyner common information is the infimum of $I(X,Y;Z)$ over such product decompositions, and each of $A,B$ is bounded by $I(X,Y;Z)$. A decomposition within one bit of that infimum suffices for the stated consequence. A nonnegative factorization of the input probability matrix is a mixture of product laws after normalizing the factors.

The simulator's communicated bits can be padded with dummy bits to fit a fixed length and the frozen alternating convention. For a transcript-determined Boolean answer, one participant sends the simulated answer as a final bit. The compressed protocol needs only an error and length guarantee. Its random tapes can all be made public without changing these quantities. With finite input alphabets and bounded length, there are finitely many deterministic protocol trees, so the resulting public distribution can be taken finite, as in the frozen model.

### 3. Bounded conditional density ratios

Use the simulator from Claim 2 for the product mixture $Q$. Its $XZ$ and $YZ$ marginals are those of $P$, so the sampling costs are the same. For a fixed public seed and component, let $V_{x,y}$ be the original protocol's transcript law and let $V_P$ be its input-averaged law under the conditional input law of $P$. For any input law $\xi$, the mutual information for the channel $V$ is the minimum over reference laws $V_0$ of $\mathbb E_\xi D(V_{x,y}\|V_0)$. The identity follows by adding $D(V_\xi\|V_0)$ to the information under $\xi$. Taking $V_0=V_P$ and using $Q\le\kappa P$ gives
$$
 I_Q(X,Y;T\mid R,Z)\le\kappa I_P(X,Y;T\mid R,Z)\le\kappa I .
$$
Thus the same simulation construction under $Q$ has the asserted cost, using the average conditional information instead of the unconditional one when scheduling its cutoff. For each input $x,y$, the original and simulated transcript kernels are fixed independently of the input law. The variation of their joint laws is the input-average variation of these two kernels, including the original public seed in the output. Since $P_{XY}\le\kappa Q_{XY}$, the error under $P$ is at most $\kappa$ times its value under $Q$. Run the construction at accuracy $\eta/\kappa$ to obtain Claim 3.

## Verification

The proof averages the proposal cost over all potential trials before applying the deterministic cap. It does not require independence after conditioning on acceptance. The posterior truncation and the cap both act before the fresh product simulation. The frozen statement is a uniform linear claim for all input laws. The result here gives a quasi-linear bound for the specified classes.

## Dead ends

Conditioning on a latent variable and applying product compression directly fails to specify an executable protocol. Revealing the actual posterior sample via rejection resolves this when its likelihood ratios are controlled. For a general correlated input law, the necessary bound on $I(X,Y;Z)$ need not follow from the information cost of the computation: even a constant function may be paired with identical high-entropy inputs, and conditional independence then forces the common input to be determined by $Z$. Also, moving the original private random tapes into the public seed can increase the conditional information cost by their contribution to the transcript entropy. It is only used after compression, when no upper bound on the new information cost is required.

## Novelty check

I read the earlier weighted-operator bound in `2026-12-02-codex-open-network.md`. I searched “interactive compression mixture of product distributions”, “bounded Wyner common information external information compression”, and “distributed posterior sampling nonnegative rank protocol compression”. I checked Sherstov's product simulation result, the Harsha–Jain–McAllester–Radhakrishnan one-shot simulation theorem, and the conditional-information framework for mixtures of products of Bar-Yossef, Jayram, Kumar, and Sivakumar. The latter conditions on an auxiliary for analysis. The construction here samples the auxiliary on the observed pair and yields an actual bounded-communication simulation. I did not find these parameter bounds in the checked sources. The result uses those two simulation theorems without a new claim about their product-input mechanisms.

## References

- A. A. Sherstov, [Compressing interactive communication under product distributions](https://doi.org/10.1137/16M109380X), *SIAM J. Comput.*, 2018. [Author version](https://eccc.weizmann.ac.il/report/2016/081/), Theorem 1.1.
- P. Harsha, R. Jain, D. McAllester, and J. Radhakrishnan, [The communication complexity of correlation](https://www.tcs.tifr.res.in/~prahladh/papers/HJMR/HJMR2010.pdf), *IEEE Trans. Inf. Theory*, 2010, one-shot reverse Shannon theorem.
- M. Braverman and G. Kol, [Interactive compression to external information](https://doi.org/10.1145/3188745.3188956), *Proc. ACM STOC*, 2018.
- Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, [An information statistics approach to data stream and communication complexity](https://doi.org/10.1016/j.jcss.2003.11.006), *J. Comput. Syst. Sci.*, 2004.
- A. D. Wyner, [The common information of two dependent random variables](https://doi.org/10.1109/TIT.1975.1055346), *IEEE Trans. Inf. Theory*, 1975.
