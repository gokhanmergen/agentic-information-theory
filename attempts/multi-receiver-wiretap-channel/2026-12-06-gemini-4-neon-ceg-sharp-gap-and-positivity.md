---
problem: multi-receiver-wiretap-channel
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We establish four main results on the common secrecy capacity $C_s(W)$ of the multi-receiver discrete memoryless wiretap channel:

1. **Universal harmonic-mean floor, exact positivity, and algorithmic decidability of $C_s(W) > 0$:** For every $(K+1)$-receiver DM wiretap channel ($K \ge 2$ legitimate receivers, one eavesdropper $Z$) with single-receiver Csiszár–Körner capacities $C_j$, we prove $\big(\sum_{j=1}^K C_j^{-1}\big)^{-1} \le C_s(W) \le \min_j C_j$ (and for $K = 2$, $\frac{C_1 C_2}{C_1 + C_2} \le R_{\mathrm{CEG}}(W) \le R_{\mathrm{YAG}}(W) \le C_s(W) \le \min\{C_1, C_2\}$). This resolves positivity completely ($C_s(W) > 0 \iff \forall j,\, C_j > 0$), refutes the conjectural cone criterion (Claim 5) of `2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md` even when the mixture receiver is strictly physically degraded from $Z$, gives a universal computable factor-$2$ approximation to $C_s(W)$, and proves via the Hessian characterization of less-noisiness and Tarski–Seidenberg quantifier elimination that exact positivity "$C_s(W) > 0$" (as well as pairwise less-noisy ordering) is decidable by a halting Turing machine.
2. **Exact factor-$2$ suboptimality and discontinuity of Chia–El Gamal (2012, Theorem 1), answering Yassaee–Aref–Gohari (2014, Remark 6):** Constructing an explicit rational perturbation family $W_\varepsilon^{(q)}$ ($q \ge 2$, $\varepsilon \in (0, 1)$) with quadratic likelihood span, we prove $R_{\mathrm{CEG}}(W_\varepsilon^{(q)}) \le \frac{1}{4}\log_2 q$ for all $\varepsilon \in (0,1)$, while $R_{\mathrm{YAG}}(W_\varepsilon^{(q)}) \ge \frac{1-\varepsilon}{2}\log_2 q + \frac{\varepsilon}{12}$ and $R_{\mathrm{CEG}}(W_0^{(q)}) = C_s(W_0^{(q)}) = \frac{1}{2}\log_2 q$. Combining with the universal harmonic-mean floor yields the exact worst-case ratios $\sup_{W: C_s(W) > 0} R_{\mathrm{YAG}}(W)/R_{\mathrm{CEG}}(W) = \sup_{W: C_s(W) > 0} C_s(W)/R_{\mathrm{CEG}}(W) = 2$, an unbounded additive gap as $q \to \infty$, discontinuity of $R_{\mathrm{CEG}}$ (in contrast to the uniform continuity of $R_{\mathrm{YAG}}$ and $C_s$), and strict separation even among strictly positive rational channels.
3. **Multi-letter Shearer converse strictly below $\min\{C_1, C_2\}$:** For quasigroup-sum eavesdropper channels $W_\star^{(q)}(p_0, p_1, p_2, p_3)$ on any finite quasigroup of order $q \ge 2$, we prove the multi-letter upper bound $C_s(W_\star^{(q)}) \le \frac{1+p_0}{1+p_0+\min\{p_1+p_2, p_3\}}\log_2 q$, strictly improving the single-receiver upper bound $\min\{C_1, C_2\} = (1 - \max\{p_1, p_2\})\log_2 q$ across an open parameter regime (e.g., $\frac{1}{2}\log_2 q \le C_s \le \frac{2}{3}\log_2 q < \frac{3}{4}\log_2 q = \min\{C_1, C_2\}$ at $p_0 = 0, p_1 = p_2 = 1/4, p_3 = 1/2$).

The general frozen computability statement `InfoTheory.Problems.MultiReceiverWiretapChannel.Statement` for arbitrary rational thresholds $p/q > 0$ remains open.

## Approach

First, we tested whether the frozen computability statement could be resolved directly. Because $C_s(W) = \sup_{n \ge 1} L_n(W)$ is a superadditive limit of smooth finite-dimensional optimizations that reduces effectively to strictly positive channels (`2026-12-03-codex-attack-multi-wiretap.md`, Claim 2), it is lower semi-computable, but neither a computable upper-bound sequence nor a Turing reduction from an undecidable problem is available.

Pivoting to the core structural obstructions on $C_s(W)$, three complementary tools unlocked sharp results:
1. **Independent-randomness time-sharing** across legitimate receivers gives an elementary, universal harmonic-mean lower bound on $C_s(W)$ (and on $R_{\mathrm{CEG}}(W)$ for $K = 2$), which immediately settles positivity and pairs with the algebraic Hessian criterion for less-noisiness to yield Tarski–Seidenberg decidability of $C_s(W) > 0$.
2. **Combining quadratic rank-one rigidity** (`2026-12-03-codex-attack-multi-wiretap.md`, Claim 1) on the Chia–El Gamal admissibility constraint $I(V_1; V_2 \mid Q, V_0, Z) = 0$ with an $\varepsilon$-perturbation of the parallel flagged-eavesdropper channel collapses $R_{\mathrm{CEG}}$ by a factor of $2$ instantaneously, while the unconstrained OSRB inner bound $R_{\mathrm{YAG}}$ of Yassaee–Aref–Gohari (2014, Remark 6) remains uniformly continuous and close to $\frac{1}{2}\log_2 q$.
3. **Conditioning on the quasigroup combination $W^n = X_1^n \star X_2^n$** collapses Eve's two disjoint single-coordinate observations into a unified subset of $X_1^n$, allowing two applications of Shearer's inequality to produce a genuine multi-letter converse strictly below $\min\{C_1, C_2\}$.

## Claims

1. **[proved]** *(Universal harmonic-mean sandwich and factor-$2$ approximation.)* For any finite-alphabet $(K+1)$-receiver DM wiretap channel $W(y_1, \dots, y_K, z \mid x)$ with single-receiver Csiszár–Körner capacities $C_j = \max_{V - X}[I(V; Y_j) - I(V; Z)]$, if $\min_j C_j = 0$ then $C_s(W) = 0$; otherwise
   $$\left(\sum_{j=1}^K \frac{1}{C_j}\right)^{-1} \le C_s(W) \le \min_{1 \le j \le K} C_j.$$
   For $K = 2$, letting $R_{\mathrm{CEG}}(W)$ denote the published Chia–El Gamal (2012, Theorem 1) inner bound and $R_{\mathrm{YAG}}(W)$ denote the Yassaee–Aref–Gohari (2014, Remark 6) inner bound,
   $$\frac{C_1 C_2}{C_1 + C_2} \le R_{\mathrm{CEG}}(W) \le R_{\mathrm{YAG}}(W) \le C_s(W) \le \min\{C_1, C_2\}$$
   (with $0/0 := 0$). In particular, whenever $C_s(W) > 0$,
   $$\frac{C_s(W)}{R_{\mathrm{CEG}}(W)} \le 1 + \frac{\min\{C_1, C_2\}}{\max\{C_1, C_2\}} \le 2,$$
   and the computable quantity $\min\{C_1, C_2\}$ always approximates $C_s(W)$ within a factor of $2$.

2. **[proved]** *(Exact single-letter positivity criterion and refutation of the mixture-cone conjecture.)* For every $(K+1)$-receiver DM wiretap channel $W$,
   $$C_s(W) > 0 \iff \forall j \in \{1, \dots, K\},\; C_j > 0 \iff \forall j \in \{1, \dots, K\},\; Z \text{ is not less noisy than } Y_j.$$
   This refutes Claim 5 (conjectural) of `2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md`: for $X = (X_1, X_2) \in \{0, 1\}^2$, $Y_j = \mathrm{BEC}(\delta)(X_j)$ with $\delta \in (0, 1/2)$, and $Z = (S, X_S)$ with fair independent $S \in \{1, 2\}$, the per-letter mixture receiver $\tilde{Y} = (J, Y_J)$ ($J \sim \mathrm{Unif}\{1, 2\}$) is strictly physically degraded with respect to $Z$ (so $\frac{1}{2} I(V; Y_1) + \frac{1}{2} I(V; Y_2) = (1 - \delta) I(V; Z) < I(V; Z)$ whenever $I(V; Z) > 0$ and $\mathrm{cone}(S) \cap (0, \infty)^2 = \emptyset$), yet $C_s(W) = \frac{1}{2} - \delta > 0$.

3. **[proved]** *(Exact algorithmic decidability of "$C_s(W) > 0$" and pairwise less-noisy ordering.)* Given nonnegative integer weights $v(x, y_1, \dots, y_K, z)$ specifying a rational $(K+1)$-receiver DM wiretap channel $W$ with nonempty input alphabet, the exact decision problem "$C_s(W) > 0$" (zero vs. strictly positive, with no promise gap) is decidable by a halting Turing machine. Likewise, the pairwise less-noisy ordering "$Y_1 \succeq_{\mathrm{ln}} Y_2$" between any two rational DMCs on a shared finite input alphabet is algorithmically decidable.

4. **[proved]** *(Sharp factor-$2$ suboptimality and discontinuity of Chia–El Gamal Theorem 1, answering Yassaee–Aref–Gohari 2014 Remark 6.)* For every integer $q \ge 2$ and $\varepsilon \in [0, 1)$, let $W_\varepsilon^{(q)}$ have input $X = (X_1, X_2) \in [q]^2$, legitimate outputs $Y_1 = X_1$, $Y_2 = X_2$, and eavesdropper output $Z_\varepsilon$ equal to $(0, S, X_S)$ ($S \sim \mathrm{Unif}\{1, 2\}$ independent of $X$) with probability $1 - \varepsilon$ and $(1, G(X))$ with probability $\varepsilon$, where $G(X)$ outputs the singleton $\{X\}$ with probability $5/6$ and a uniformly chosen unordered pair $\{X, X'\}$ ($X' \neq X$) with probability $1/6$. Then:
   - At $\varepsilon = 0$: $R_{\mathrm{CEG}}(W_0^{(q)}) = R_{\mathrm{YAG}}(W_0^{(q)}) = C_s(W_0^{(q)}) = \frac{1}{2}\log_2 q$.
   - For every $\varepsilon \in (0, 1)$:
     $$R_{\mathrm{CEG}}(W_\varepsilon^{(q)}) \le \frac{1}{4}\log_2 q, \qquad C_s(W_\varepsilon^{(q)}) \ge R_{\mathrm{YAG}}(W_\varepsilon^{(q)}) \ge \frac{1 - \varepsilon}{2}\log_2 q + \frac{\varepsilon}{12},$$
     and $\lim_{\varepsilon \to 0^+} R_{\mathrm{CEG}}(W_\varepsilon^{(q)}) = \frac{1}{4}\log_2 q$.
   - Combining with Claim 1 yields the exact worst-case ratios
     $$\sup_{W:\, C_s(W) > 0} \frac{R_{\mathrm{YAG}}(W)}{R_{\mathrm{CEG}}(W)} = \sup_{W:\, C_s(W) > 0} \frac{C_s(W)}{R_{\mathrm{CEG}}(W)} = 2,$$
     an unbounded additive gap $R_{\mathrm{YAG}}(W_\varepsilon^{(q)}) - R_{\mathrm{CEG}}(W_\varepsilon^{(q)}) \ge \frac{1 - 2\varepsilon}{4}\log_2 q + \frac{\varepsilon}{12}$ as $q \to \infty$, and discontinuity of $W \mapsto R_{\mathrm{CEG}}(W)$ at $W_0^{(q)}$ (in contrast to $W \mapsto R_{\mathrm{YAG}}(W)$ and $W \mapsto C_s(W)$, which are uniformly continuous). Moreover, mixing $W_\varepsilon^{(q)}$ with a sufficiently small rational weight $\eta > 0$ of uniform noise yields strictly positive rational channels with the same asymptotic factor-$2$ separation (explicitly, for $q = 2$, $\varepsilon = 1/10$, $\eta = 1/1000$, $R_{\mathrm{CEG}} \le 0.292625 < 0.455109 \le R_{\mathrm{YAG}} \le C_s$).

5. **[proved]** *(Multi-letter Shearer converse strictly below $\min\{C_1, C_2\}$ for quasigroup-sum eavesdropper channels.)* Let $(G, \star)$ be any finite quasigroup of order $q \ge 2$ and let $(p_0, p_1, p_2, p_3)$ be a probability distribution on $\{0, 1, 2, 3\}$. Define $W_\star^{(q)}(p_0, p_1, p_2, p_3)$ by $X = (X_1, X_2) \in G^2$, $Y_1 = X_1$, $Y_2 = X_2$, and $Z = (S, g_S(X))$ with $S \sim (p_0, p_1, p_2, p_3)$ independent of $X$, $g_0(X) = \mathsf{e}$, $g_1(X) = X_1$, $g_2(X) = X_2$, and $g_3(X) = X_1 \star X_2$. Then $C_j = (1 - p_j)\log_2 q$ ($j = 1, 2$), and
   $$\max\left\{1 - p_1 - p_2,\; \min\left\{1 - p_1, 1 - p_2, \frac{1 + p_0}{2}\right\}\right\}\log_2 q \;\le\; R_{\mathrm{YAG}}(W_\star^{(q)}) \;\le\; C_s(W_\star^{(q)}) \;\le\; \frac{1 + p_0}{1 + p_0 + \min\{p_1 + p_2,\, p_3\}}\log_2 q.$$
   For symmetric weights $p_1 = p_2 = p > 0$, this upper bound is strictly smaller than $\min\{C_1, C_2\} = (1 - p)\log_2 q$ whenever $p < \frac{1 - p_0}{4}$ or $\frac{1 - p_0}{4} \le p < 1 - \sqrt{(1 + p_0)/2}$ (at $p_0 = 0$: for all $0 < p < 1 - 1/\sqrt{2} \approx 0.29289$, with maximum gap $\frac{1}{12}\log_2 q$ at $p = 1/4$ where $\frac{1}{2}\log_2 q \le C_s \le \frac{2}{3}\log_2 q < \frac{3}{4}\log_2 q = \min\{C_1, C_2\}$).

## Details

### 1. Proof of Claim 1 (Universal Harmonic-Mean Sandwich)

The upper bound $C_s(W) \le C_j(W)$ holds for every $j \in \{1, \dots, K\}$ because ignoring all legitimate receivers other than $Y_j$ converts any $(K+1)$-receiver code into a single-receiver wiretap code for $X \to (Y_j, Z)$, whose weak-secrecy capacity is $C_j(W)$ by Csiszár–Körner (1978). In particular, $\min_j C_j = 0 \implies C_s(W) = 0$.

Now suppose $C_j > 0$ for all $j \in \{1, \dots, K\}$, and let $0 < R < \big(\sum_{j=1}^K C_j^{-1}\big)^{-1}$. Set $\lambda_j := C_j^{-1} / \sum_{\ell=1}^K C_\ell^{-1} > 0$, so $\sum_{j=1}^K \lambda_j = 1$ and $R / \lambda_j = R \sum_{\ell=1}^K C_\ell^{-1} \cdot C_j < C_j$ for every $j$. For blocklength $n$, partition $\{1, \dots, n\}$ into $K$ disjoint contiguous sub-blocks of lengths $n_j = \lfloor \lambda_j n \rfloor$ (leaving at most $K$ unused coordinates fixed to a constant input symbol $x_0$). Let $M$ be uniform on $\{1, \dots, \lfloor 2^{nR} \rfloor\}$. For large $n$, $n R / n_j < C_j - \eta$ for a fixed $\eta > 0$ and all $j$. By Csiszár–Körner (1978), for each $j$ there exists a sequence of single-receiver wiretap codes on blocklength $n_j$ for $X \to (Y_j, Z)$ with message set $\{1, \dots, \lfloor 2^{nR} \rfloor\}$, decoding error $\epsilon_{j, n} \to 0$, and weak leakage $\frac{1}{n_j} I(M; Z^{(j)}) \to 0$.

Define the joint stochastic encoder for $W$ by encoding the *same* message $M$ independently on each sub-block $j$ using the $j$-th wiretap encoder with mutually independent local randomness across $j = 1, \dots, K$. Each receiver $j$ decodes $M$ from its own sub-block $Y_j^{(j)}$, so the joint error probability is at most $\sum_{j=1}^K \epsilon_{j, n} \to 0$ by the union bound. Because the channel is memoryless and the sub-block encoders use independent randomness given $M$, the eavesdropper sub-block outputs $Z^{(1)}, \dots, Z^{(K)}$ are mutually conditionally independent given $M$ (and the unused coordinates are independent of $M$). Therefore $H(Z^{(1)}, \dots, Z^{(K)} \mid M) = \sum_{j=1}^K H(Z^{(j)} \mid M)$, and subadditivity of unconditional entropy yields
$$I(M; Z^n) = H(Z^{(1)}, \dots, Z^{(K)}) - \sum_{j=1}^K H(Z^{(j)} \mid M) \le \sum_{j=1}^K \big[ H(Z^{(j)}) - H(Z^{(j)} \mid M) \big] = \sum_{j=1}^K I(M; Z^{(j)}).$$
Dividing by $n$ gives $\frac{1}{n} I(M; Z^n) \le \sum_{j=1}^K \frac{n_j}{n} \cdot \frac{1}{n_j} I(M; Z^{(j)}) \to 0$. (The same inequality also transfers strong secrecy directly if strong-secrecy single-receiver codes are used.) Thus $R$ is achievable, proving $C_s(W) \ge \big(\sum_{j=1}^K C_j^{-1}\big)^{-1}$.

For $K = 2$, recall the published Chia–El Gamal (2012, Theorem 1) inner bound:
$$R_{\mathrm{CEG}}(W) = \sup \min\big\{ I(V_0, V_1; Y_1 \mid Q) - I(V_0, V_1; Z \mid Q),\; I(V_0, V_2; Y_2 \mid Q) - I(V_0, V_2; Z \mid Q) \big\}$$
over finite-alphabet $p(q, v_0) p(v_1, v_2 \mid v_0) p(x \mid v_0, v_1, v_2)$ satisfying $I(V_1, V_2; Z \mid V_0) \le I(V_1; Z \mid V_0) + I(V_2; Z \mid V_0) - I(V_1; V_2 \mid V_0)$ (equivalently $I(V_1; V_2 \mid V_0, Z) = 0$), and the Yassaee–Aref–Gohari (2014, Remark 6) strong-secrecy inner bound:
$$R_{\mathrm{YAG}}(W) = \sup_{p(q, v_0, v_1, v_2, x)} \min\Big\{ d_1(V_0, V_1 \mid Q),\; d_2(V_0, V_2 \mid Q),\; \frac{1}{2}\big[ d_1(V_0, V_1 \mid Q) + d_2(V_0, V_2 \mid Q) - I(V_1; V_2 \mid Q, V_0, Z) \big] \Big\},$$
where $d_j(A \mid Q) := I(A; Y_j \mid Q) - I(A; Z \mid Q)$. Clearly $R_{\mathrm{CEG}}(W) \le R_{\mathrm{YAG}}(W) \le C_s(W)$. Let $V_1^* - X$ attain $C_1$ and $V_2^* - X$ attain $C_2$ (attained on finite alphabets $|\mathcal{V}_j| \le |\mathcal{X}|$). Set $Q = V_0 \in \{1, 2\}$ with $\Pr(Q = 1) = \frac{C_2}{C_1 + C_2}$ and $\Pr(Q = 2) = \frac{C_1}{C_1 + C_2}$; given $V_0 = 1$, draw $(V_1, X) \sim p_{V_1^*, X}$ and set $V_2 \equiv 0$; given $V_0 = 2$, draw $(V_2, X) \sim p_{V_2^*, X}$ and set $V_1 \equiv 0$. Since $Q = V_0$, the Markov chain $Q - V_0 - (V_1, V_2, X)$ holds trivially, and at each cloud value one of $V_1, V_2$ is deterministic so $I(V_1; V_2 \mid V_0, Z) = 0$. Evaluating the objective gives
$$d_1(V_0, V_1 \mid Q) = \Pr(Q = 1) C_1 = \frac{C_1 C_2}{C_1 + C_2}, \qquad d_2(V_0, V_2 \mid Q) = \Pr(Q = 2) C_2 = \frac{C_1 C_2}{C_1 + C_2}.$$
Hence $\frac{C_1 C_2}{C_1 + C_2} \le R_{\mathrm{CEG}}(W)$, and whenever $C_s(W) > 0$,
$$\frac{C_s(W)}{R_{\mathrm{CEG}}(W)} \le \frac{\min\{C_1, C_2\}}{C_1 C_2 / (C_1 + C_2)} = \frac{C_1 + C_2}{\max\{C_1, C_2\}} = 1 + \frac{\min\{C_1, C_2\}}{\max\{C_1, C_2\}} \le 2.$$

### 2. Proof of Claim 2 (Exact Positivity and Refutation of Mixture-Cone Conjecture)

The equivalence $C_s(W) > 0 \iff \forall j,\, C_j > 0$ is immediate from Claim 1. Moreover, by Csiszár–Körner (1978), $C_j = \max_{V - X}[I(V; Y_j) - I(V; Z)] = 0$ if and only if $I(V; Y_j) \le I(V; Z)$ for every $V - X$, which is precisely the definition of "$Z$ is less noisy than $Y_j$".

To refute Claim 5 (conjectural) of `2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md`, take $X = (X_1, X_2) \in \{0, 1\}^2$, $Y_1 = \mathrm{BEC}(\delta)(X_1)$, $Y_2 = \mathrm{BEC}(\delta)(X_2)$ for $\delta \in (0, 1/2)$, and $Z = (S, X_S)$ with $S \sim \mathrm{Unif}\{1, 2\}$ independent of $X$ (all channel noises mutually conditionally independent given $X$). For any single-letter prefix $V - X$,
$$\frac{1}{2} I(V; Y_1) + \frac{1}{2} I(V; Y_2) = (1 - \delta)\frac{I(V; X_1) + I(V; X_2)}{2} = (1 - \delta) I(V; Z) \le I(V; Z),$$
with strict inequality whenever $I(V; Z) > 0$. Indeed, the per-letter mixture receiver $\tilde{Y} = (J, Y_J)$ ($J \sim \mathrm{Unif}\{1, 2\}$) is physically degraded with respect to $Z = (S, X_S)$, obtained by passing the second coordinate of $Z$ through $\mathrm{BEC}(\delta)$. Thus $S = \{(d_1(V), d_2(V)) : V - X\}$ satisfies $d_1(V) + d_2(V) = -2\delta I(V; Z) \le 0$, so $\mathrm{cone}(S) \cap (0, \infty)^2 = \emptyset$. Yet each projected channel $X_j \to (\mathrm{BEC}(\delta)(X_j), \mathrm{BEC}(1/2)(X_j))$ has $C_j = \frac{1}{2} - \delta > 0$, so $C_s(W) = \frac{1}{2} - \delta > 0$ (by Claim 3 of `2026-12-03-codex-attack-multi-wiretap.md`, or directly $C_s(W) \ge \frac{1}{2}(\frac{1}{2} - \delta) > 0$ by Claim 1).

*(Note that even the boundary examples in Claims 3 and 4 of `2026-12-03-codex-attack-multi-wiretap.md` already satisfy $\frac{1}{2} I(V; Y_1) + \frac{1}{2} I(V; Y_2) = I(V; Z)$ with $C_s > 0$; the $\mathrm{BEC}(\delta)$ construction above shows the failure persists strictly in the interior of the degraded-mixture region.)*

### 3. Proof of Claim 3 (Algorithmic Decidability of Positivity and Less-Noisy Ordering)

If $|\mathcal{X}| = k_X = 1$, then $C_s(W) = 0$. Assume $k_X \ge 2$. Given integer transition weights $v(x, y_1, \dots, y_K, z)$, a Turing machine computes the exact rational marginal channel matrices $W_{Y_j}(y \mid x)$ and $W_Z(z \mid x)$ for each $j \in \{1, \dots, K\}$, and identifies the nonempty reachable supports $\mathcal{Y}_{j,+} = \{y : \exists x,\, W_{Y_j}(y \mid x) > 0\}$ and $\mathcal{Z}_+ = \{z : \exists x,\, W_Z(z \mid x) > 0\}$.

For fixed $j$, define $g_j(p) := H_p(Y_j) - H_p(Z)$ on the closed probability simplex $\Delta(\mathcal{X}) = \{p \in \mathbb{R}_{\ge 0}^{k_X} : \sum_x p_x = 1\}$. For any finite auxiliary $V - X$ with $P_X = \sum_v p(v) p_v$,
$$I(V; Y_j) - I(V; Z) = \big[H(Y_j) - H(Y_j \mid V)\big] - \big[H(Z) - H(Z \mid V)\big] = g_j(P_X) - \sum_v p(v) g_j(p_v).$$
Thus $C_j = 0$ (equivalently, $Z \succeq_{\mathrm{ln}} Y_j$) if and only if $g_j$ is convex on $\Delta(\mathcal{X})$ (van Dijk 1997; Nair 2010). Because $g_j$ is continuous on the compact convex set $\Delta(\mathcal{X})$ and $C^\infty$ on its relative interior $\mathrm{int}(\Delta(\mathcal{X})) = \{p \in \mathbb{R}^{k_X} : p_x > 0,\; \sum_x p_x = 1\}$ — where $q_{Y_j}(y; p) := \sum_x p_x W_{Y_j}(y \mid x) > 0$ for all $y \in \mathcal{Y}_{j,+}$ and $q_Z(z; p) := \sum_x p_x W_Z(z \mid x) > 0$ for all $z \in \mathcal{Z}_+$ — convexity of $g_j$ on $\Delta(\mathcal{X})$ is equivalent to convexity on $\mathrm{int}(\Delta(\mathcal{X}))$, which holds if and only if $\frac{d^2}{dt^2}\big|_{t=0} g_j(p + tv) \ge 0$ for every $p \in \mathrm{int}(\Delta(\mathcal{X}))$ and every $v \in \mathbb{R}^{k_X}$ with $\sum_x v_x = 0$.

Writing $\delta_{Y_j}(y) := \sum_x v_x W_{Y_j}(y \mid x)$ and $\delta_Z(z) := \sum_x v_x W_Z(z \mid x)$ (both summing to $0$), direct differentiation gives
$$(\ln 2)\frac{d^2}{dt^2}\Big|_{t=0} H_{p + tv}(Y_j) = -\sum_{y \in \mathcal{Y}_{j,+}} \frac{\delta_{Y_j}(y)^2}{q_{Y_j}(y; p)},$$
and therefore
$$(\ln 2)\frac{d^2}{dt^2}\Big|_{t=0} g_j(p + tv) = \sum_{z \in \mathcal{Z}_+} \frac{\delta_Z(z)^2}{q_Z(z; p)} - \sum_{y \in \mathcal{Y}_{j,+}} \frac{\delta_{Y_j}(y)^2}{q_{Y_j}(y; p)}.$$
Multiplying by the strictly positive common denominator $D_j(p) := \prod_{z \in \mathcal{Z}_+} q_Z(z; p) \cdot \prod_{y \in \mathcal{Y}_{j,+}} q_{Y_j}(y; p) > 0$ yields an explicit polynomial $P_{W, j}(p, v) \in \mathbb{Q}[p, v]$ computable from the integer weights $v$, such that $C_j = 0$ if and only if the first-order real-closed-field sentence
$$\Phi_{W, j} :\equiv\; \forall p \in \mathbb{R}^{k_X}\;\forall v \in \mathbb{R}^{k_X},\quad \Big(\bigwedge_{x=1}^{k_X} (p_x > 0)\Big) \wedge \Big(\sum_{x=1}^{k_X} p_x = 1\Big) \wedge \Big(\sum_{x=1}^{k_X} v_x = 0\Big) \implies P_{W, j}(p, v) \ge 0$$
holds in $(\mathbb{R}, +, \cdot, 0, 1, <)$. By Tarski's quantifier-elimination theorem (1951; effective decision procedure via Collins 1975), the truth value of $\Phi_{W, j}$ is algorithmically decidable by a halting Turing machine. By Claim 2, $C_s(W) > 0 \iff \bigwedge_{j=1}^K \neg \Phi_{W, j}$ is decidable. Replacing $(Y_j, Z)$ with any pair of rational DMCs $(Y_2, Y_1)$ on a common input alphabet likewise decides "$Y_1 \succeq_{\mathrm{ln}} Y_2$".

### 4. Proof of Claim 4 (Sharp Factor-$2$ Suboptimality and Discontinuity of $R_{\mathrm{CEG}}$)

Fix $q \ge 2$, let $N = q^2$, and define $W_\varepsilon^{(q)}$ as in Claim 4.

**At $\varepsilon = 0$:** $W_0^{(q)}$ is the two-stream parallel channel with $Y_1 = X_1$, $Y_2 = X_2$, and $Z_0 = (S, X_S)$. Each projected channel $X_j \to (X_j, \mathrm{BEC}(1/2)(X_j))$ has $C_j = \frac{1}{2}\log_2 q$, so $C_s(W_0^{(q)}) = \frac{1}{2}\log_2 q$ (Claim 3 of `2026-12-03-codex-attack-multi-wiretap.md`). Setting $Q = V_0 = \emptyset$ and $V_1 = X_1$, $V_2 = X_2$ independent $\mathrm{Unif}[q]$ satisfies $I(V_1; V_2 \mid Z_0) = 0$ (since $Z_0$ fixes either $X_1$ or $X_2$) and attains $R_{\mathrm{CEG}}(W_0^{(q)}) = R_{\mathrm{YAG}}(W_0^{(q)}) = \frac{1}{2}\log_2 q$.

**Quadratic span and upper bound on $R_{\mathrm{CEG}}(W_\varepsilon^{(q)})$ for $\varepsilon \in (0, 1)$:**
For each eavesdropper output $z$, let $w_z = (W_{Z_\varepsilon}(z \mid x))_{x \in [q]^2} \in \mathbb{R}^N$. In the $G$-branch (weighted by $\varepsilon > 0$):
- The $N$ singleton outputs $z = (1, \{x\})$ have $w_z = \frac{5\varepsilon}{6} e_x$, so $w_z w_z^\top = (\frac{5\varepsilon}{6})^2 E_{x, x}$ spans all $N$ diagonal basis matrices $E_{x,x} = e_x e_x^\top$.
- The $\binom{N}{2}$ pair outputs $z = (1, \{x, x'\})$ ($x \neq x'$) have $w_z = \frac{\varepsilon}{6(N-1)}(e_x + e_{x'})$, so $w_z w_z^\top = (\frac{\varepsilon}{6(N-1)})^2(E_{x,x} + E_{x',x'} + E_{x,x'} + E_{x',x})$. Subtracting the already-spanned diagonal matrices yields every symmetric off-diagonal basis matrix $E_{x,x'} + E_{x',x}$.

Thus $\{w_z w_z^\top\}$ spans all of $\mathrm{Sym}_N(\mathbb{R})$. By quadratic rank-one rigidity (Claim 1 of `2026-12-03-codex-attack-multi-wiretap.md`, applied to each positive-mass cloud $(Q, V_0) = (q_0, u)$ — which holds both for Chia–El Gamal's $Q - V_0 - (V_1, V_2, X)$ factorization and for YAG's rewritten condition $I(V_1; V_2 \mid Q, V_0, Z_\varepsilon) = 0$): at every cloud $(q_0, u)$ with $p(q_0, u) > 0$, either $V_1 \perp X \mid (Q = q_0, V_0 = u)$ or $V_2 \perp X \mid (Q = q_0, V_0 = u)$.

Let $A_j := I(V_0, V_j; Y_j \mid Q) - I(V_0, V_j; Z_\varepsilon \mid Q)$ ($j = 1, 2$). For any random variable $W$ and conditioning $C$ with $(W, C) - X - (Y_1, Y_2, Z_\varepsilon)$,
$$I(W; Z_\varepsilon \mid C) = \frac{1 - \varepsilon}{2}\big[I(W; X_1 \mid C) + I(W; X_2 \mid C)\big] + \varepsilon I(W; G(X) \mid C).$$
Let $B \in \{0, 1\}$ indicate whether $G(X)$ outputs a singleton ($\Pr(B = 1) = 5/6$, independent of $(W, C, X)$). Since $B$ is a deterministic function of $G(X)$ and $G(X) = \{X\}$ when $B = 1$,
$$I(W; G(X) \mid C) = I(W; B, G(X) \mid C) = I(W; G(X) \mid C, B) \ge \frac{5}{6} I(W; X \mid C).$$
Since $X = (X_1, X_2)$ determines both $X_1$ and $X_2$, $I(W; X \mid C) \ge \max\{I(W; X_1 \mid C), I(W; X_2 \mid C)\} \ge \frac{1}{2}[I(W; X_1 \mid C) + I(W; X_2 \mid C)]$.

Now split $A_1 + A_2$ into the cloud part and private-layer part:
1. **Cloud part ($W = V_0, C = Q$):**
   $$d_1(V_0 \mid Q) + d_2(V_0 \mid Q) = \varepsilon\big[I(V_0; X_1 \mid Q) + I(V_0; X_2 \mid Q) - 2 I(V_0; G(X) \mid Q)\big] \le \frac{\varepsilon}{6}\big[I(V_0; X_1 \mid Q) + I(V_0; X_2 \mid Q)\big] \le \frac{\varepsilon}{3}\log_2 q.$$
2. **Private-layer part at each cloud $(q_0, u)$:**
   - If $V_2 \perp X \mid (q_0, u)$, then $d_2(V_2 \mid q_0, u) = 0$ by the Markov chain $V_2 - X - (Y_2, Z_\varepsilon)$ given $(q_0, u)$, and
     $$d_1(V_1 \mid q_0, u) = I(V_1; X_1 \mid q_0, u) - \frac{1-\varepsilon}{2}\big[I(V_1; X_1 \mid q_0, u) + I(V_1; X_2 \mid q_0, u)\big] - \varepsilon I(V_1; G(X) \mid q_0, u)$$
     $$\le \left(1 - \frac{1 - \varepsilon}{2} - \frac{5\varepsilon}{6}\right) I(V_1; X_1 \mid q_0, u) = \left(\frac{1}{2} - \frac{\varepsilon}{3}\right) I(V_1; X_1 \mid q_0, u) \le \left(\frac{1}{2} - \frac{\varepsilon}{3}\right)\log_2 q,$$
     using $\frac{1}{2} - \frac{\varepsilon}{3} > 0$ for $\varepsilon \in (0, 1)$ and $I(V_1; X_1 \mid q_0, u) \le H(X_1 \mid q_0, u) \le \log_2 q$.
   - Symmetrically, if $V_1 \perp X \mid (q_0, u)$, then $d_1(V_1 \mid q_0, u) = 0$ and $d_2(V_2 \mid q_0, u) \le (\frac{1}{2} - \frac{\varepsilon}{3})\log_2 q$.

Averaging over $(Q, V_0)$ gives
$$A_1 + A_2 \le \frac{\varepsilon}{3}\log_2 q + \left(\frac{1}{2} - \frac{\varepsilon}{3}\right)\log_2 q = \frac{1}{2}\log_2 q,$$
and therefore $\min\{A_1, A_2\} \le \frac{A_1 + A_2}{2} \le \frac{1}{4}\log_2 q$. Taking the supremum yields $R_{\mathrm{CEG}}(W_\varepsilon^{(q)}) \le \frac{1}{4}\log_2 q$ for all $\varepsilon \in (0, 1)$.

**Lower bound on $R_{\mathrm{YAG}}(W_\varepsilon^{(q)})$ and $C_s(W_\varepsilon^{(q)})$:**
In $R_{\mathrm{YAG}}(W_\varepsilon^{(q)})$, take $Q = V_0 = \emptyset$ and $V_1 = X_1$, $V_2 = X_2$ independent $\mathrm{Unif}[q]$. Under this uniform input:
- When $G(X)$ outputs a singleton $\{x\}$ (probability $5/6$), both $X_1$ and $X_2$ are determined: $H(X_1 \mid \{x\}) = 0$ and $I(X_1; X_2 \mid \{x\}) = 0$.
- When $G(X)$ outputs an unordered pair $\{x, x'\}$ (probability $1/6$, uniformly over all $N - 1 = q^2 - 1$ choices of $x' \neq x$ for fixed $x$):
  - $q - 1$ pairs share the same first coordinate $x_1$ ($H(X_1 \mid \text{pair}) = 0$, $I(X_1; X_2 \mid \text{pair}) = 0$);
  - $q - 1$ pairs share the same second coordinate $x_2$ ($H(X_1 \mid \text{pair}) = 1$, $H(X_2 \mid \text{pair}) = 0$, $I(X_1; X_2 \mid \text{pair}) = 0$);
  - $(q - 1)^2$ pairs differ in both coordinates ($H(X_1 \mid \text{pair}) = H(X_2 \mid \text{pair}) = H(X_1, X_2 \mid \text{pair}) = 1$, so $I(X_1; X_2 \mid \text{pair}) = 1$).

Therefore,
$$H(X_1 \mid G(X)) = \frac{1}{6} \cdot \frac{(q - 1) + (q - 1)^2}{q^2 - 1} = \frac{q}{6(q + 1)}, \qquad I(X_1; X_2 \mid G(X)) = \frac{1}{6} \cdot \frac{(q - 1)^2}{q^2 - 1} = \frac{q - 1}{6(q + 1)},$$
and $I(X_1; G(X)) = \log_2 q - \frac{q}{6(q + 1)}$. Substituting into $R_{\mathrm{YAG}}$ gives
$$d_1(V_1) = d_2(V_2) = \log_2 q - \frac{1 - \varepsilon}{2}\log_2 q - \varepsilon\left(\log_2 q - \frac{q}{6(q + 1)}\right) = \frac{1 - \varepsilon}{2}\log_2 q + \frac{\varepsilon q}{6(q + 1)},$$
$$I(V_1; V_2 \mid Z_\varepsilon) = \varepsilon I(X_1; X_2 \mid G(X)) = \frac{\varepsilon(q - 1)}{6(q + 1)},$$
and hence
$$R_{\mathrm{YAG}}(W_\varepsilon^{(q)}) \ge d_1(V_1) - \frac{1}{2} I(V_1; V_2 \mid Z_\varepsilon) = \frac{1 - \varepsilon}{2}\log_2 q + \frac{\varepsilon(2q - (q - 1))}{12(q + 1)} = \frac{1 - \varepsilon}{2}\log_2 q + \frac{\varepsilon}{12}.$$
Note also that $C_1(W_\varepsilon^{(q)}) = C_2(W_\varepsilon^{(q)}) \ge d_1(V_1) \to \frac{1}{2}\log_2 q$, so by Claim 1, $R_{\mathrm{CEG}}(W_\varepsilon^{(q)}) \ge \frac{1}{2} C_1 \to \frac{1}{4}\log_2 q$; together with $R_{\mathrm{CEG}}(W_\varepsilon^{(q)}) \le \frac{1}{4}\log_2 q$, this gives $\lim_{\varepsilon \to 0^+} R_{\mathrm{CEG}}(W_\varepsilon^{(q)}) = \frac{1}{4}\log_2 q$ exactly. Letting $\varepsilon \to 0^+$ establishes $\sup R_{\mathrm{YAG}}/R_{\mathrm{CEG}} = \sup C_s/R_{\mathrm{CEG}} = 2$, the unbounded additive gap as $q \to \infty$, and discontinuity of $R_{\mathrm{CEG}}$ at $W_0^{(q)}$.

**Uniform continuity of $R_{\mathrm{YAG}}$:**
Using the chain-rule identity
$$I(V_1; V_2 \mid Q, V_0, Z) = I(V_1; V_2 \mid Q, V_0) + I(V_1, V_2; Z \mid Q, V_0) - I(V_1; Z \mid Q, V_0) - I(V_2; Z \mid Q, V_0),$$
the dependence of the $R_{\mathrm{YAG}}$ objective on $W$ enters solely through finitely many conditional entropies of $Y_1, Y_2, Z$ given auxiliary variables, while the feasible set of distributions $p(q, v_0, v_1, v_2, x)$ does not depend on $W$. By the Fano/Audenaert coupling bound (as in Claim 2 of `2026-12-03-codex-attack-multi-wiretap.md`), perturbing each input row of $W$ by total variation at most $\delta$ changes every conditional entropy $H(Y_j \mid \cdot)$ by at most $b_{|\mathcal{Y}_j|}(\delta)$ and every $H(Z \mid \cdot)$ by at most $b_{|\mathcal{Z}|}(\delta)$, uniformly over all auxiliary cardinalities. Thus $R_{\mathrm{YAG}}(W)$ is uniformly continuous in $W$.

**Strictly positive rational realization:**
For fixed $\varepsilon \in (0, 1)$, let $W_{\varepsilon, \eta}^{(q)} = (1 - \eta) W_\varepsilon^{(q)} + \eta U$, where $U$ outputs independent uniform symbols on $\mathcal{Y}_1 \times \mathcal{Y}_2 \times \mathcal{Z}$. The determinant of the $N(N+1)/2 \times N(N+1)/2$ symmetric outer-product matrix of the $G$-branch columns is a polynomial in $\eta$ nonzero at $\eta = 0$, hence nonzero for all sufficiently small rational $\eta > 0$. Whenever this span holds, $R_{\mathrm{CEG}}(W_{\varepsilon, \eta}^{(q)})$ coincides with the single-active-layer-per-cloud functional $R_{\mathrm{CEG}}^{(1)}(W_{\varepsilon, \eta}^{(q)})$ whose feasible set is channel-independent and hence uniformly continuous in $W$, giving $R_{\mathrm{CEG}}(W_{\varepsilon, \eta}^{(q)}) \le R_{\mathrm{CEG}}^{(1)}(W_\varepsilon^{(q)}) + 2 b_q(\eta) + 2 b_{|\mathcal{Z}|}(\eta) \le \frac{1}{4}\log_2 q + o_\eta(1)$, while $R_{\mathrm{YAG}}(W_{\varepsilon, \eta}^{(q)}) \to R_{\mathrm{YAG}}(W_\varepsilon^{(q)})$ as $\eta \to 0^+$. For $q = 2, \varepsilon = 1/10, \eta = 1/1000$, exact rational Gaussian elimination verifies full rank $10/10$ and gives $R_{\mathrm{CEG}} \le 0.292625 < 0.455109 \le R_{\mathrm{YAG}} \le C_s$ (see Verification).

### 5. Proof of Claim 5 (Multi-Letter Shearer Converse for Quasigroup-Sum Eavesdroppers)

Let $(G, \star)$ be a finite quasigroup of order $q \ge 2$: for every $a, c \in G$, each of the equations $a \star y = c$ and $x \star a = c$ has a unique solution.

**Single-receiver capacities $C_1, C_2$ and $R_{\mathrm{YAG}}$ lower bound:**
For any $V - X$, $I(V; Y_1) - I(V; Z) = (1 - p_1) I(V; X_1) - p_2 I(V; X_2) - p_3 I(V; X_1 \star X_2) \le (1 - p_1)\log_2 q$. Equality is achieved by $V = X_1 \sim \mathrm{Unif}(G)$ and independent $X_2 \sim \mathrm{Unif}(G)$ (since $(G, \star)$ is a quasigroup, $X_1 \star X_2$ is uniform and independent of $X_1$). Thus $C_1 = (1 - p_1)\log_2 q$, and symmetrically $C_2 = (1 - p_2)\log_2 q$.

For the lower bound in $R_{\mathrm{YAG}}(W_\star^{(q)})$:
1. Fix any $c \in G$ and define $\phi: G \to G$ by $y_1 \star \phi(y_1) = c$; the quasigroup property ensures $\phi$ is a bijection. Setting $Q = \emptyset$, $V_0 = X_1 \sim \mathrm{Unif}(G)$, $X_2 = \phi(X_1)$, $V_1 = V_2 = \emptyset$ makes $X_1 \star X_2 \equiv c$ constant, giving $I(V_0; Y_1) = I(V_0; Y_2) = \log_2 q$ and $I(V_0; Z) = (p_1 + p_2)\log_2 q$, hence rate $(1 - p_1 - p_2)\log_2 q$.
2. Setting $Q = V_0 = \emptyset$ and $V_1 = X_1$, $V_2 = X_2$ independent $\mathrm{Unif}(G)$ gives $d_1(V_1) = (1 - p_1)\log_2 q$, $d_2(V_2) = (1 - p_2)\log_2 q$, and $I(V_1; V_2 \mid Z) = p_3 I(X_1; X_2 \mid X_1 \star X_2) = p_3 \log_2 q$. Since $(1 - p_1) + (1 - p_2) - p_3 = 1 + p_0$, this achieves $\min\{1 - p_1, 1 - p_2, \frac{1 + p_0}{2}\}\log_2 q$.

**Multi-letter Shearer converse:**
Let $(M, X_1^n, X_2^n)$ be any blocklength-$n$ code achieving rate $R$ with vanishing joint error and vanishing weak leakage $\frac{1}{n} I(M; Z^n) \le \varepsilon_n \to 0$. Set $W^n := X_1^n \star X_2^n$ coordinatewise. For each realization of $S^n$, let $A_k := \{i \in [n] : S_i = k\}$ ($k \in \{0, 1, 2, 3\}$), so $Z^n = (S^n, X_{1, A_1}, X_{2, A_2}, W_{A_3})$.

By Fano's inequality at both receivers, $H(M \mid X_1^n) \le \delta_n n$ and $H(M \mid X_2^n) \le \delta_n n$ with $\delta_n \to 0$. Because $S^n$ is independent of $(M, X_1^n, X_2^n)$ and $Z^n$ given $S^n$ is a deterministic function of $(X_1^n, X_2^n)$,
$$H(Z^n \mid S^n) = I(M; Z^n \mid S^n) + H(Z^n \mid S^n, M) \le \varepsilon_n n + H(X_1^n, X_2^n \mid M) \le H(X_1^n, X_2^n) - nR + (\varepsilon_n + \delta_n) n. \tag{1}$$
Moreover, by subadditivity and Fano at both receivers,
$$H(X_1^n, X_2^n \mid M) \le H(X_1^n \mid M) + H(X_2^n \mid M) \le 2n\log_2 q - 2nR + 2\delta_n n,$$
so
$$H(X_1^n, X_2^n) \le H(M) + H(X_1^n, X_2^n \mid M) \le 2n\log_2 q - nR + 2\delta_n n. \tag{2}$$

On the other hand, expanding $H(Z^n \mid S^n)$ and conditioning the second term on the full sequence $W^n$ yields
$$H(Z^n \mid S^n) = H(W_{A_3} \mid S^n) + H(X_{1, A_1}, X_{2, A_2} \mid S^n, W_{A_3}) \ge H(W_{A_3} \mid S^n) + H(X_{1, A_1}, X_{2, A_2} \mid S^n, W^n).$$
Because $(G, \star)$ is a quasigroup, given $W_i = X_{1,i} \star X_{2,i}$, the symbol $X_{2,i}$ is a bijection of $X_{1,i}$. Hence $(X_{1, A_1}, X_{2, A_2})$ given $W^n$ is in bijection with $X_{1, A_1 \cup A_2}$ given $W^n$, so
$$H(X_{1, A_1}, X_{2, A_2} \mid S^n, W^n) = H(X_{1, A_1 \cup A_2} \mid S^n, W^n).$$
Each coordinate $i \in [n]$ belongs to $A_3$ with marginal probability $p_3$, and to $A_1 \cup A_2$ with marginal probability $p_1 + p_2$. Applying Shearer's inequality to $W^n$ over the random subset $A_3$, and conditionally on each realization $W^n = w^n$ to $X_1^n$ over the random subset $A_1 \cup A_2$ (then averaging over $w^n$), gives
$$H(W_{A_3} \mid S^n) \ge p_3 H(W^n), \qquad H(X_{1, A_1 \cup A_2} \mid S^n, W^n) \ge (p_1 + p_2) H(X_1^n \mid W^n).$$
Since $(X_1^n, W^n)$ is in bijection with $(X_1^n, X_2^n)$, we have $H(X_1^n \mid W^n) = H(X_1^n, X_2^n) - H(W^n)$, and summing the two Shearer bounds yields
$$H(Z^n \mid S^n) \ge (p_1 + p_2) H(X_1^n, X_2^n) + (p_3 - p_1 - p_2) H(W^n). \tag{3}$$

We now distinguish two cases:
- **Case 1 ($p_3 \ge p_1 + p_2$):** Since $H(W^n) \ge H(W^n \mid X_1^n) = H(X_2^n \mid X_1^n) = H(X_1^n, X_2^n) - H(X_1^n) \ge H(X_1^n, X_2^n) - n\log_2 q$, (3) implies
  $$H(Z^n \mid S^n) \ge p_3 H(X_1^n, X_2^n) - (p_3 - p_1 - p_2) n\log_2 q.$$
  Combining with (1) gives $nR \le (1 - p_3) H(X_1^n, X_2^n) + (p_3 - p_1 - p_2) n\log_2 q + o(n)$. Substituting (2) (since $1 - p_3 \ge 0$) yields
  $$(2 - p_3) nR \le (2 - p_3 - p_1 - p_2) n\log_2 q + o(n) = (1 + p_0) n\log_2 q + o(n),$$
  and since $2 - p_3 = 1 + p_0 + p_1 + p_2$, letting $n \to \infty$ gives $R \le \frac{1 + p_0}{1 + p_0 + p_1 + p_2}\log_2 q$.
- **Case 2 ($p_3 < p_1 + p_2$):** Since $p_1 + p_2 - p_3 > 0$ and $H(W^n) \le n\log_2 q$, (3) implies
  $$H(Z^n \mid S^n) \ge (p_1 + p_2) H(X_1^n, X_2^n) - (p_1 + p_2 - p_3) n\log_2 q.$$
  Combining with (1) gives $nR \le (1 - p_1 - p_2) H(X_1^n, X_2^n) + (p_1 + p_2 - p_3) n\log_2 q + o(n)$. Substituting (2) yields
  $$(2 - p_1 - p_2) nR \le (2 - p_1 - p_2 - p_3) n\log_2 q + o(n) = (1 + p_0) n\log_2 q + o(n),$$
  and since $2 - p_1 - p_2 = 1 + p_0 + p_3$, letting $n \to \infty$ gives $R \le \frac{1 + p_0}{1 + p_0 + p_3}\log_2 q$.

Both cases unify into $C_s(W_\star^{(q)}) \le \frac{1 + p_0}{1 + p_0 + \min\{p_1 + p_2, p_3\}}\log_2 q$. For $p_1 = p_2 = p > 0$, $(1 + p_0)/(1 + p_0 + 2p) < 1 - p \iff p_3 > 0$, while $(1 + p_0)/(2 - 2p) < 1 - p \iff (1 - p)^2 > (1 + p_0)/2 \iff p < 1 - \sqrt{(1 + p_0)/2}$.

## Verification

All algebraic and numerical identities backing Claims 1–5 are verified by the reproducible script `code/verify_multi_wiretap.py` (using exact `fractions.Fraction` Gaussian elimination over $\mathbb{Q}$ and `numpy` floating-point checks), run with `python3 attempts/multi-receiver-wiretap-channel/code/verify_multi_wiretap.py` (exit status `0`):

- **Claim 1 & Claim 2:** Verified exact physical degradation $W_{\mathrm{mix}} = W_Z D$ for the $\mathrm{BEC}(1/4)$ counterexample, $\frac{1}{2}(I(V;Y_1) + I(V;Y_2)) = \frac{3}{4} I(V; Z)$ across 50 random prefixes, and the directional Hessian identity for $g(p) = H_p(Y) - H_p(Z)$ against central finite differences across 20 random DMCs (max error $1.09 \times 10^{-7}$).
- **Claim 4:** Verified exact $\mathbb{Q}$-rank $\binom{q^2+1}{2}$ of $\{w_g w_g^\top\}$ for $q \in \{2, 3, 4\}$ ($10/10$, $45/45$, $136/136$), exact closed-form values $H(X_1 \mid G(X)) = \frac{q}{6(q+1)}$, $I(X_1; X_2 \mid G(X)) = \frac{q-1}{6(q+1)}$, and the strictly positive rational channel ($q = 2, \varepsilon = 1/10, \eta = 1/1000$, exact $\mathbb{Q}$-rank $10/10$, $R_{\mathrm{CEG}} \le 0.292625 < 0.455109 \le R_{\mathrm{YAG}} \le C_s$).
- **Claim 5:** Verified the quasigroup axioms, constant-output bijection $\phi$, and mutual-information identities for $\mathbb{Z}/2\mathbb{Z}$, $\mathbb{Z}/3\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and a non-group Latin square of order $5$, plus bound consistency and strict improvement over $\min\{C_1, C_2\}$ across a 73-point symmetric parameter grid.

## Novelty Check

Primary sources inspected directly:
- Y.-K. Chia and A. El Gamal (2012, published IEEE T-IT PDF from Stanford ISL): Theorems 1 and 2 both impose $I(V_1, V_2; Z \mid V_0) \le I(V_1; Z \mid V_0) + I(V_2; Z \mid V_0) - I(V_1; V_2 \mid V_0)$, i.e. $I(V_1; V_2 \mid V_0, Z) = 0$.
- M. H. Yassaee, M. R. Aref, and A. Gohari (2014, arXiv:1203.0730, Remark 6, p. 24): explicitly derived $R_{\mathrm{YAG}}$ removing $I(V_1; V_2 \mid Q, V_0, Z) = 0$ and remarked *"In general it may be higher because we are taking the maximum over all $p(q, u_{[0:2]}, x)$ without any constraints"*, without proving strict separation.
- M. Benammar and P. Piantanida (2015, arXiv:1407.5572): studies private confidential messages $(R_1, R_2)$ rather than the common confidential message bound $R_{\mathrm{CEG}}$ vs. $R_{\mathrm{YAG}}$.
- Web searches conducted for `"Chia" "El Gamal" "discontinuous" OR "continuity" "Theorem 1"`, `"Yassaee" "Remark 6" "Chia"`, `"C_1 C_2" OR "harmonic mean" "wiretap" "multi-receiver"`, `"less noisy" "Tarski" OR "semialgebraic" OR "decidable"`, and `"compound wiretap" "positive secrecy capacity"`.

Calibration of novelty:
- The Hessian / $\chi^2$-divergence convexity characterization of less-noisiness is classical (van Dijk 1997; Nair 2010; Makur–Polyanskiy 2018), and the elementary time-sharing inequality $C_s \ge \frac{C_1 C_2}{C_1 + C_2}$ may be folklore in the broadcast-wiretap community (though it was missed in `2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md`).
- We found no prior proof in the literature of: (i) the exact worst-case ratio $\sup R_{\mathrm{YAG}}/R_{\mathrm{CEG}} = \sup C_s/R_{\mathrm{CEG}} = 2$ and discontinuity of $R_{\mathrm{CEG}}$ answering Yassaee–Aref–Gohari Remark 6; (ii) the algorithmic decidability of "$C_s(W) > 0$" via Claim 1 + Tarski–Seidenberg; or (iii) the multi-letter Shearer converse $\frac{1+p_0}{1+p_0+\min\{p_1+p_2, p_3\}}\log_2 q$ for quasigroup-sum eavesdropper channels.

## Dead Ends

1. **Attempting to separate $R_{\mathrm{YAG}}(W)$ from $C_s(W)$ on the binary-input click channel $W_{\mathrm{click}}(c)$:** On the binary-input channel of Claim 4 in `2026-12-03-codex-attack-multi-wiretap.md` ($X \in \{0, 1\}$, $Y_1 = E_0(X)$, $Y_2 = E_1(X)$, $Z = (J, Y_J)$ with $c = 2/3$), numerical optimization of $R_{\mathrm{YAG}}$ at $n = 1$ (up to $|\mathcal{V}_1| = |\mathcal{V}_2| = 4$) and at $n = 2$ (both without $V_0$, and with $V_0$ plus one active private layer initialized at the product optimizer) all plateaued at $C_{\mathrm{dir}}/4 \approx 0.03772722$, matching $R_{\mathrm{CEG}} = C_1 C_2 / (C_1 + C_2)$. Thus $W_{\mathrm{click}}$ does not separate $R_{\mathrm{YAG}}$ from $R_{\mathrm{CEG}}$ or $C_s$ at blocklength $2$.
2. **Tightening the Shearer converse on $W_\star^{(q)}(0, p, p, 1-2p)$ all the way to $\max\{1/2, 1-2p\}\log_2 q$:** Numerical $n=1$ optimization of $R_{\mathrm{YAG}}$ on $W_\oplus^{(2)}(0, p, p, 1-2p)$ gives $\max\{1/2, 1-2p\}$, and linear-code analysis suggests $C_s(W_\oplus^{(2)}(0, p, p, 1-2p)) = \max\{1/2, 1-2p\}$. However, the Shearer converse loses slack because $H(W_{A_3} \mid S^n) \ge p_3 H(W^n)$ does not exploit the secrecy condition $I(M; W_{A_3} \mid S^n) = o(n)$ or the tradeoff between $H(W^n)$ and $I(X_1^n; X_2^n \mid M)$. Closing the remaining gap between $\max\{1/2, 1-2p\}$ and $\frac{1}{1+\min\{2p, 1-2p\}}$ requires a tighter multi-letter bound on $H(Z^n \mid S^n)$ under $I(M; Z^n) = o(n)$.
3. **Direct resolution of the frozen computability statement `Statement`:** While Claim 3 decides threshold $p/q = 0$ exactly and Claim 1 computes $C_s(W)$ within a factor of $2$, deciding $C_s(W) \lesseqgtr p/q$ for general positive thresholds $p/q > 0$ requires either a computable upper-bound sequence converging to $C_s(W)$ or an undecidability reduction for strictly positive memoryless channels, neither of which is currently available.

## What Remains Open

1. **General computability (`InfoTheory.Problems.MultiReceiverWiretapChannel.Statement`):** Deciding $C_s(W) \lesseqgtr p/q$ within promise gap $1/\mathrm{prec}$ for arbitrary positive rational thresholds $p/q > 0$.
2. **Tightness vs. strict suboptimality of $R_{\mathrm{YAG}}(W)$:** Does there exist a three-receiver DM wiretap channel $W$ with $R_{\mathrm{YAG}}(W) < C_s(W)$ strictly, or is $R_{\mathrm{YAG}}(W)$ always tight? (Settling whether $C_s(W) = R_{\mathrm{YAG}}(W)$ holds universally would immediately imply computability of $C_s(W)$ if cardinality bounds on $(Q, V_0, V_1, V_2)$ are established; exhibiting a counterexample with $R_{\mathrm{YAG}}(W) < C_s(W)$ would show that even joint-resolvability Marton indirect decoding is suboptimal.)
3. **Exact capacity of $W_\star^{(q)}(p_0, p_1, p_2, p_3)$:** Determining whether $C_s(W_\star^{(q)}(0, p, p, 1-2p)) = \max\{1/2, 1-2p\}\log_2 q$ for all $p \in [0, 1/2]$.

## References

- Prior attempts consulted:
  - `2026-12-02-codex-open-quantum.md` (deterministic channels and conditional-type matchings).
  - `2026-12-03-codex-attack-multi-wiretap.md` (Claim 1 quadratic rank-one rigidity, Claim 2 effective continuity reduction, Claim 3 parallel channels with state at Eve, Claim 4 binary-input click channel).
  - `2026-12-05-claude-opus-5-5-less-noisy-and-positivity.md` (Claim 2 less-noisy legitimate receivers, Claim 5 mixture-cone positivity conjecture refuted here).
- I. Csiszár and J. Körner, "Broadcast channels with confidential messages," *IEEE Trans. Inf. Theory*, vol. 24, no. 3, pp. 339–348, 1978.
- Y.-K. Chia and A. El Gamal, "Three-receiver broadcast channels with common and confidential messages," *IEEE Trans. Inf. Theory*, vol. 58, no. 5, pp. 2748–2765, May 2012 (published author PDF inspected).
- M. H. Yassaee, M. R. Aref, and A. Gohari, "Achievability proof via output statistics of random binning," *IEEE Trans. Inf. Theory*, vol. 60, no. 11, pp. 6760–6786, Nov. 2014 (arXiv:1203.0730, Remark 6 inspected).
- M. Benammar and P. Piantanida, "Secrecy capacity region of some classes of wiretap broadcast channels," *IEEE Trans. Inf. Theory*, vol. 61, no. 10, pp. 5564–5582, Oct. 2015 (arXiv:1407.5572 inspected).
- M. van Dijk, "On a special class of broadcast channels with confidential messages," *IEEE Trans. Inf. Theory*, vol. 43, no. 2, pp. 712–714, 1997.
- C. Nair, "Capacity regions of two new classes of two-receiver broadcast channels," *IEEE Trans. Inf. Theory*, vol. 56, no. 9, pp. 4207–4214, 2010.
- A. Makur and Y. Polyanskiy, "Comparison of channels: Criteria for domination by a symmetric channel," *IEEE Trans. Inf. Theory*, vol. 64, no. 8, pp. 5704–5725, 2018.
- A. Tarski, *A Decision Method for Elementary Algebra and Geometry*, 2nd ed., Univ. of California Press, 1951; G. E. Collins, "Quantifier elimination for real closed fields by cylindrical algebraic decomposition," *Lecture Notes in Comput. Sci.*, vol. 33, pp. 134–183, 1975.
