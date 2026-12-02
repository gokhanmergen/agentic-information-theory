---
problem: mac-noncausal-common-state
date: 2026-12-02
attempter: gemini-4-neon
model: gemini-4-neon
type: new-bound
status: unverified
---

## Summary

We investigate the discrete memoryless multiple-access channel (DM-MAC) with i.i.d. common state $S^n \sim P_S^{\otimes n}$ known noncausally to both encoders (`mac-noncausal-common-state`) and its frozen computability proxy `InfoTheory.Problems.MacNoncausalCommonState.Statement`. We prove four main results:

1. **Computability reduction & lifted-MAC characterization:** After auditing `MacNoncausalCommonState.lean` (finding no catalog error), we prove an exact multi-letter Shannon-strategy characterization $C_{\mathrm{sum}}(P_S, W) = \sup_{k \ge 1} \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k)}) = \lim_{k \to \infty} \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k)})$ and an unconditional finite-code bootstrap theorem. Consequently, $C_{\mathrm{sum}}(P_S, W)$ is **uniformly lower semi-computable** over all rational instances, and the frozen `Statement` is equivalent to **uniform upper semi-computability**.
2. **New single-letter outer bound (`Coupled Product-Mixture GP`, $C_{\mathrm{out}}^{\mathrm{CPM}}$):** By coupling the Gel'fand–Pinsker converse and the decoder-CSI converse on the *same* single-letter product-mixture law $p(q)\,P_S(s)\,p(x_1 \mid s, q)\,p(x_2 \mid s, q)$, we obtain a computable single-letter outer bound $C_{\mathrm{out}}^{\mathrm{CPM}}(P_S, W)$ (with explicit Carathéodory bounds) and certify via exact Lagrangian duality, a 9-corner convexity reduction, and 115-bit outward-rounded `mpmath.iv` interval arithmetic that on the explicit cost-free $2 \times 2 \times 2 \to 2$ channel $W_{3/10}$ ($Y = X_1$ if $X_1 = X_2$, else $\mathrm{BSC}_{3/10}(S)$),
   $$C_{\mathrm{sum}}(W_{3/10}) \;\le\; C_{\mathrm{out}}^{\mathrm{CPM}}(W_{3/10}) \;\le\; 0.552974 \;<\; 0.591401 \;\le\; \min\bigl(C_{\mathrm{coop}}(W_{3/10}),\, C_{\mathrm{dec-CSI}}(W_{3/10})\bigr),$$
   a certified strict improvement of $> 0.038427$ bits (closing $> 42\%$ of the gap between oblivious coding and the best standard outer bound).
3. **Combinatorial Fiber-Intersection Converse on the $M$-ary Switch MAC $W_{\mathrm{sw}}(M)$:** On the deterministic cost-free $M$-ary Switch MAC ($Y = X_1$ if $S = 0$, $Y = X_2$ if $S = 1$, $S \sim \mathrm{Bern}(1/2)$), all three single-letter outer bounds collapse to $C_{\mathrm{coop}} = C_{\mathrm{dec-CSI}} = C_{\mathrm{out}}^{\mathrm{CPM}} = \log_2 M$. We prove a new multi-letter combinatorial converse establishing $R_1 + R_2 \le \log_2 M - \frac{1}{2}\rho_M(\max(R_1, R_2))$ for every $M \ge 2$, which forces $C_{\mathrm{sum}}(W_{\mathrm{sw}}(M)) \le R^*(M) < \log_2 M$ (at $M = 2$, $C_{\mathrm{sum}}(W_{\mathrm{sw}}(2)) \le 0.949119 < 1$; as $M \to \infty$, $\log_2 M - R^*(M) \to 1/4$ bit).
4. **Closed-form suboptimality of independent Gel'fand–Pinsker coding on $W_{\mathrm{sw}}(M)$ for all $M \ge 2$:** We prove an exact cardinality reduction ($|\mathcal{U}_1| = |\mathcal{U}_2| = M$) and a 7-line closed-form upper bound $R_{\mathrm{sum}}^{\mathrm{GP}}(W_{\mathrm{sw}}(M)) \le \log_2\bigl(\frac{M+1}{2}\bigr)$ for every $M \ge 2$ (valid for arbitrary finite auxiliary cardinalities and time-sharing). Conversely, at $M = 2$ single-block common-auxiliary GP coding achieves the golden-ratio sum-rate $\log_2\bigl(\frac{1+\sqrt{5}}{2}\bigr) \approx 0.694242 > 0.584963 = \log_2(3/2)$; at $M = 3$ partial state forwarding achieves $\ge 1.078716 > 1$; and for every $M \ge 4$ zero-error 2-phase cooperative state forwarding achieves $\frac{(\log_2 M)^2}{\log_2 M + 1} > \log_2\bigl(\frac{M+1}{2}\bigr)$ (yielding an exponential-vs-harmonic separation $O(1/M)$ vs. $\Omega(1/\log M)$ in excess rate over $\log_2 M - 1$).

## Approach

1. **Computability & bootstrap:** Because $S^n$ is i.i.d. across blocks of length $k$, any finite $(k, M_1, M_2)$ code induces a *state-free* DM-MAC $\widetilde{W}(\hat m_1, \hat m_2 \mid m_1, m_2)$ across super-symbols. Unlike joint source–channel coding over a MAC (which needs an outer Slepian–Wolf repair code and side conditions $C_1, C_2 > 0$), applying the Ahlswede–Liao MAC coding theorem directly over $\widetilde{W}$ yields an unconditional finite-code bootstrap and an exact superadditive lifted-MAC characterization.
2. **Tightening outer bounds for noisy channels ($C_{\mathrm{out}}^{\mathrm{CPM}}$):** The two standard outer bounds $C_{\mathrm{coop}} = \max_{p(u, x_1, x_2 \mid s)} [I(U; Y) - I(U; S)]$ and $C_{\mathrm{dec-CSI}} = \max_{p(x_1 \mid s)p(x_2 \mid s)} I(X_1, X_2; Y \mid S)$ are evaluated independently over different input laws: $C_{\mathrm{coop}}$ allows full correlation ($X_1 = X_2$), while $C_{\mathrm{dec-CSI}}$ uses independent inputs. In any real code, $Q_i = (S^{i-1}, S_{i+1}^n)$ is independent of $S_i$ and satisfies $X_{1i} \perp X_{2i} \mid (S_i, Q_i)$, forcing *both* converse inequalities to hold for the *same* single-letter law. On the $2 \times 2 \times 2 \to 2$ channel $W_{3/10}$, involution symmetry, Fenchel–Lagrangian duality, and exact convexity on four sub-rectangles reduce the global supremum over all finite $(|\mathcal{Q}|, |\mathcal{U}|)$ to nine 1D functions plus one 2D function, which we certify to 115-bit precision using `mpmath.iv`.
3. **Breaking deterministic single-letter outer bounds ($W_{\mathrm{sw}}(M)$):** On any deterministic channel $Y = f(X_1, X_2, S)$, setting $U = Y$ collapses $C_{\mathrm{out}}^{\mathrm{CPM}}$ to $C_{\mathrm{dec-CSI}}$. To prove $C_{\mathrm{sum}}(W_{\mathrm{sw}}(M)) < \log_2 M$, we track the output equivocation $\Delta = \frac{1}{n} H(Y^n \mid M_1, M_2)$: small $\Delta$ forces each correctly decoded message pair $(m_1, m_2)$ to have a dominant output $y^*(m_1, m_2)$ supported on a state fiber $A(m_1, m_2) \subseteq \{0, 1\}^n$ of density $\ge 2^{-n\Delta}$. For a fixed $m_1^*$, any two messages $m_2^*, m_2'$ whose fibers intersect at $s^n$ must satisfy $s_i = 1$ at every coordinate $i$ where $y^*(m_1^*, m_2^*)_i \ne y^*(m_1^*, m_2')_i$, bounding their intersection density by $2^{-d_H(y^*, y')}$. Comparing Cauchy–Schwarz's $2^{-2n\Delta}$ lower bound against a 1-line Hamming-ball split yields $2\Delta \ge \rho_M(\max(R_1, R_2))$.
4. **Sharp separation of independent GP vs. common-auxiliary GP and cooperative state forwarding:** On $W_{\mathrm{sw}}(M)$, the exact identity $I(U_1, U_2; Y) - I(U_1; S) - I(U_2; S) = H(Y) - H(S) + H(S \mid U_1, U_2, Y) - H(Y \mid U_1, U_2, S) - I(U_1; U_2)$ collapses arbitrary finite auxiliaries $(U_1, U_2)$ to $(V_1, V_2) \in [M]^2$ via conditioning and data processing, and elementary AM-GM + $h(t) \le 2\sqrt{t(1-t)}$ yields the exact universal bound $\log_2\bigl(\frac{M+1}{2}\bigr)$. Meanwhile, common-auxiliary GP coding (at $M = 2$) and cooperative state forwarding (for $M \ge 3$) strictly exceed this bound for every $M \ge 2$.

## Claims

Notation: All logarithms and entropies are base $2$; $h(p) := -p\log_2 p - (1-p)\log_2(1-p)$ for $p \in [0, 1]$ with $0\log_2 0 = 0$; $v_M(\rho) := h(\rho) + \rho\log_2(M - 1)$ for $M \ge 2$, $\rho \in [0, 1 - 1/M]$; and $\rho_M : [0, \log_2 M] \to [0, 1 - 1/M]$ is the unique inverse of $v_M$.

1. **[proved]** *(Edge-case audit, lifted-MAC characterization, unconditional bootstrap, and uniform lower semi-computability.)*
   - Under the hypotheses of `InfoTheory.Problems.MacNoncausalCommonState.Statement`, $kS, kX_1, kX_2, kY \ge 1$, the distributions are valid, $(0, 0)$ is achievable with error $0$, and $0 \le C_{\mathrm{sum}}(P_S, W) \le \log_2 kY$. There is no catalog error.
   - *(Unconditional finite-code bootstrap)* If there exists a $(k, M_1, M_2)$ code ($k, M_1, M_2 \ge 1$) for $(P_S, W)$ with `macStateAvgError` $= \varepsilon \in [0, 1]$, then
     $$C_{\mathrm{sum}}(P_S, W) \;\ge\; \frac{1}{k}\Bigl((1 - \varepsilon)\log_2(M_1 M_2) - h(\varepsilon)\Bigr).$$
     Moreover, `IsMacStateAchievable` is unchanged if $\forall n \ge N$ is weakened to infinitely many $n$.
   - *(Exact lifted-MAC characterization)* Let $\mathcal{T}_{i,k} := (\mathcal{X}_i^k)^{\mathcal{S}^k}$ and define the state-free $k$-letter lifted DM-MAC $W^{(k)}(y^k \mid t_1, t_2) := \sum_{s^k \in \mathcal{S}^k} P_S^{\otimes k}(s^k)\,W^{\otimes k}(y^k \mid t_1(s^k), t_2(s^k), s^k)$. Then $k \mapsto C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k)})$ is superadditive and
     $$C_{\mathrm{sum}}(P_S, W) \;=\; \sup_{k \ge 1} \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}\!\left(W^{(k)}\right) \;=\; \lim_{k \to \infty} \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}\!\left(W^{(k)}\right).$$
   - *(Lower semi-computability)* $C_{\mathrm{sum}}(P_S, W)$ is uniformly lower semi-computable over all rational instances $(P_S, W)$ satisfying the hypotheses of `Statement`. Consequently, `Statement` holds if and only if $C_{\mathrm{sum}}(P_S, W)$ is uniformly upper semi-computable (assuming standard Turing-machine simulation).
   - *(Exact computable subclasses)* `Statement` holds on the subclasses of state-invariant MACs, decoder-observable-state MACs ($H(S \mid Y) = 0$), and single-active-sender MACs.

2. **[proved]** *(Coupled Product-Mixture Gel'fand–Pinsker outer bound $C_{\mathrm{out}}^{\mathrm{CPM}}$ and 115-bit certified strict improvement over $\min(C_{\mathrm{coop}}, C_{\mathrm{dec-CSI}})$.)*
   - For every finite-alphabet state-dependent DM-MAC $(P_S, W)$, every achievable rate pair $(R_1, R_2) \in \mathcal{C}(P_S, W)$ satisfies
     $$R_1 + R_2 \;\le\; C_{\mathrm{out}}^{\mathrm{CPM}}(P_S, W) := \max_{\substack{p(q)\,p(x_1 \mid s, q)\,p(x_2 \mid s, q)\\ p(u \mid x_1, x_2, s)}} \min\Bigl\{\, I(U; Y) - I(U; S),\;\; I(X_1, X_2; Y \mid S, Q) \,\Bigr\},$$
     where $Q \perp\!\!\!\perp S$, $(Q, U) - (X_1, X_2, S) - Y$, and it suffices to take $|\mathcal{Q}| \le |\mathcal{S}|(|\mathcal{X}_1||\mathcal{X}_2| - 1) + 2$ and $|\mathcal{U}| \le |\mathcal{S}||\mathcal{X}_1||\mathcal{X}_2| + 1$. (A matching region outer bound $\mathcal{R}_{\mathrm{out}}^{\mathrm{CPM}}(P_S, W)$ also holds.)
   - Let $W_{3/10}$ be the cost-free $2 \times 2 \times 2 \to 2$ DM-MAC with $S \sim \mathrm{Bern}(1/2)$ and
     $$W_{3/10}(y \mid x_1, x_2, s) = \begin{cases} \mathbf{1}[y = x_1] & \text{if } x_1 = x_2, \\ \mathrm{BSC}_{3/10}(y \mid s) & \text{if } x_1 \ne x_2. \end{cases}$$
     Then $C_{\mathrm{coop}}(W_{3/10}) = 1$, $C_{\mathrm{dec-CSI}}(W_{3/10}) \ge 0.59140167617$ (witnessed at $p_1 = p_2 = 683/1000$), whereas exact involution symmetry, Lagrangian duality at $(\lambda, \nu_a, \nu_b) = (\frac{421}{1000}, \frac{532}{1000}, \frac{320}{1000})$, exact 9-corner convexity reduction, and 115-bit outward-rounded `mpmath.iv` interval arithmetic (`code/wave3-nit/certify_cpm_outer_bound.py`) certify
     $$0.500000 \;\le\; C_{\mathrm{sum}}(W_{3/10}) \;\le\; C_{\mathrm{out}}^{\mathrm{CPM}}(W_{3/10}) \;\le\; 0.552973871177,$$
     a certified strict improvement $\min(C_{\mathrm{coop}}, C_{\mathrm{dec-CSI}}) - C_{\mathrm{out}}^{\mathrm{CPM}} \ge 0.038427804993$ bits.

3. **[proved]** *(Combinatorial Fiber-Intersection Converse for the $M$-ary Switch MAC $W_{\mathrm{sw}}(M)$.)* For any integer $M \ge 2$, let $W_{\mathrm{sw}}(M)$ be the cost-free deterministic DM-MAC with $\mathcal{X}_1 = \mathcal{X}_2 = \mathcal{Y} = \{0, \dots, M - 1\}$, $S \sim \mathrm{Bern}(1/2)$, and $Y = X_1$ if $S = 0$, $Y = X_2$ if $S = 1$.
   - All three single-letter outer bounds collapse to the trivial output-entropy bound:
     $$C_{\mathrm{coop}}\bigl(W_{\mathrm{sw}}(M)\bigr) \;=\; C_{\mathrm{dec-CSI}}\bigl(W_{\mathrm{sw}}(M)\bigr) \;=\; C_{\mathrm{out}}^{\mathrm{CPM}}\bigl(W_{\mathrm{sw}}(M)\bigr) \;=\; \log_2 M.$$
   - Every achievable rate pair $(R_1, R_2) \in \mathcal{C}(W_{\mathrm{sw}}(M))$ satisfies
     $$R_1 \le \frac{1}{2}\log_2 M, \qquad R_2 \le \frac{1}{2}\log_2 M, \qquad R_1 + R_2 \;\le\; \log_2 M - \frac{1}{2}\,\rho_M\!\bigl(\max(R_1, R_2)\bigr).$$
   - Consequently, $C_{\mathrm{sum}}(W_{\mathrm{sw}}(M)) \le R^*(M) < \log_2 M$ for every $M \ge 2$, where $R^*(M)$ is the unique root of $v_M\bigl(2(\log_2 M - R)\bigr) = R/2$. In particular:
     - $C_{\mathrm{sum}}(W_{\mathrm{sw}}(2)) \le 0.9491185205 < 1$ (gap $\ge 0.05088148$ bits below $\min(C_{\mathrm{coop}}, C_{\mathrm{dec-CSI}})$ on a $2 \times 2 \times 2 \to 2$ channel),
     - $C_{\mathrm{sum}}(W_{\mathrm{sw}}(3)) \le 1.510608681 < \log_2 3$, $C_{\mathrm{sum}}(W_{\mathrm{sw}}(4)) \le 1.911284980 < 2$,
     - $\lim_{M \to \infty} \bigl(\log_2 M - R^*(M)\bigr) = \frac{1}{4}$ bit.

4. **[proved]** *(Exact cardinality reduction, closed-form upper bound on independent Gel'fand–Pinsker coding, Golden-Ratio common-auxiliary GP achievability, and strict suboptimality of $\mathcal{R}_{\mathrm{GP}}$ on $W_{\mathrm{sw}}(M)$ for all $M \ge 2$.)* Let
   $$R_{\mathrm{sum}}^{\mathrm{GP}}(P_S, W) := \sup_{\substack{p(q)\,p(u_1, x_1 \mid s, q)\,p(u_2, x_2 \mid s, q)}} \Bigl[I(U_1, U_2; Y \mid Q) - I(U_1; S \mid Q) - I(U_2; S \mid Q)\Bigr]$$
   be the sum-rate of the standard independent Gel'fand–Pinsker MAC inner bound (Jafar 2006; El Gamal–Kim 2010), over arbitrary finite auxiliary alphabets $(\mathcal{Q}, \mathcal{U}_1, \mathcal{U}_2)$.
   - *(Exact cardinality reduction)* For every $M \ge 2$,
     $$R_{\mathrm{sum}}^{\mathrm{GP}}\bigl(W_{\mathrm{sw}}(M)\bigr) \;=\; \max_{p(v_1 \mid s)\,p(v_2 \mid s) :\, v_1, v_2 \in [M]} \Bigl[I(V_1, V_2; Y) - I(V_1; S) - I(V_2; S)\Bigr]$$
     with $Y = V_1$ if $S = 0$ and $Y = V_2$ if $S = 1$.
   - *(Closed-form universal upper bound)* For every $M \ge 2$,
     $$R_{\mathrm{sum}}^{\mathrm{GP}}\bigl(W_{\mathrm{sw}}(M)\bigr) \;\le\; \log_2\!\left(\frac{M + 1}{2}\right) \;=\; \log_2 M - 1 + \log_2\!\left(1 + \frac{1}{M}\right).$$
   - *(Strict suboptimality for every $M \ge 2$)*
     - At $M = 2$, the single-block common-auxiliary Gel'fand–Pinsker inner bound $\mathcal{R}_{\mathrm{CGP}}(W_{\mathrm{sw}}(2))$ achieves the symmetric rate pair $R_1 = R_2 = \frac{1}{2}\log_2\phi$ with sum-rate
       $$R_1 + R_2 \;=\; \log_2\!\left(\frac{1 + \sqrt{5}}{2}\right) \;\approx\; 0.6942419136 \;>\; 0.5849625007 \;\approx\; \log_2\!\left(\frac{3}{2}\right) \;\ge\; R_{\mathrm{sum}}^{\mathrm{GP}}\bigl(W_{\mathrm{sw}}(2)\bigr)$$
       (strict gap $\ge 0.1092794129$ bits; algebraic separation $\frac{1+\sqrt{5}}{2} > \frac{3}{2}$).
     - At $M = 3$, 2-phase partial cooperative state forwarding + single-user GP at distortion $q = 1/5$ achieves $\frac{4}{5}\frac{(\log_2 3)^2}{\log_2 3 + 1 - h(1/5)} \ge 1.0787159360 > 1 = \log_2(4/2) \ge R_{\mathrm{sum}}^{\mathrm{GP}}(W_{\mathrm{sw}}(3))$.
     - For every $M \ge 4$, zero-error 2-phase cooperative state forwarding achieves
       $$C_{\mathrm{sum}}\bigl(W_{\mathrm{sw}}(M)\bigr) \;\ge\; \frac{(\log_2 M)^2}{\log_2 M + 1} \;=\; \log_2 M - 1 + \frac{1}{\log_2 M + 1} \;>\; \log_2\!\left(\frac{M + 1}{2}\right) \;\ge\; R_{\mathrm{sum}}^{\mathrm{GP}}\bigl(W_{\mathrm{sw}}(M)\bigr),$$
       yielding an exponential-vs-harmonic separation in excess rate over $\log_2 M - 1$: $O(1/M)$ vs. $\Omega(1/\log M)$.

5. **[heuristic]** Uniform upper semi-computability of $C_{\mathrm{sum}}(P_S, W)$ — hence `InfoTheory.Problems.MacNoncausalCommonState.Statement` — remains open. On $W_{\mathrm{sw}}(2)$, our proven bounds bracket $C_{\mathrm{sum}}(W_{\mathrm{sw}}(2)) \in [0.6942419, 0.9491186]$ (while numerically $R_{\mathrm{sum}}^{\mathrm{GP}}(W_{\mathrm{sw}}(2)) \approx 0.554877$); on $W_{3/10}$, $C_{\mathrm{sum}}(W_{3/10}) \in [0.5000000, 0.5529739]$. Tightening the combinatorial fiber-intersection converse (e.g., via $k$-way erasure isoperimetry) or finding a cost-free common-state DM-MAC where structured coset codes strictly beat block-Markov common-auxiliary GP coding remain open problems.

## Novelty check

We consulted `problems/mac-noncausal-common-state.md`, `lean/InfoTheory/Problems/MacNoncausalCommonState.lean`, the computability framework in `attempts/correlated-sources-over-mac/2026-11-26-claude-opus-5-5-lower-semicomputability.md`, Gel'fand–Pinsker (1980), Kim–Sutivong–Sigurjónsson (2004), Cemal–Steinberg (2005), Jafar (2006), Somekh-Baruch–Shamai–Verdú (2008), Philosof–Zamir (2009), El Gamal–Kim (2010/2011, Ch. 7), Zaidi–Piantanida–Shamai (2011), Lapidoth–Steinberg (2013), Li–Simeone–Yener (2013), and Padakandla–Pradhan (2013/2016), and ran targeted web searches for outer bounds, switch-MAC converses, and golden-ratio rates on noncausal common-state MACs.

- **Relationship to prior work:**
  - *Lower semi-computability (Claim 1):* Mirrors the computability reduction of `2026-11-26-claude-opus-5-5-lower-semicomputability.md` for `correlated-sources-over-mac`, adapted to the noncausal common-state DM-MAC where the i.i.d. state structure makes the bootstrap unconditional (no $C_1, C_2 > 0$ requirement) and yields a clean superadditive lifted-MAC characterization.
  - *Suboptimality of unstructured GP (Claim 4):* Philosof–Zamir (2009) proved suboptimality of independent GP on the *doubly-dirty* MAC with *independent* states $(S_1, S_2)$ and *input cost constraints*; Lapidoth–Steinberg (2013) proved suboptimality of Shannon strategies for *causal* common state via cooperative state forwarding. Our Claim 4 establishes strict suboptimality of *noncausal* independent GP ($\mathcal{R}_{\mathrm{GP}}$) on the minimal cost-free $2 \times 2 \times 2 \to 2$ common-state Switch MAC $W_{\mathrm{sw}}(2)$ (and every $M \ge 2$) via a completely elementary 7-line closed-form upper bound $\log_2((M+1)/2)$ and the exact golden-ratio CGP rate $\log_2\phi$.
  - *New outer bounds (Claims 2 and 3):* The problem file records only $C_{\mathrm{coop}}$, $C_{\mathrm{dec-CSI}}$, and $\log_2 |\mathcal{Y}|$ as known outer bounds. To the best of our knowledge, both (a) the certified strict separation of $C_{\mathrm{out}}^{\mathrm{CPM}}$ below $\min(C_{\mathrm{coop}}, C_{\mathrm{dec-CSI}})$ on $W_{3/10}$ via the 9-corner Lagrangian dual, and (b) the Combinatorial Fiber-Intersection Converse proving $C_{\mathrm{sum}}(W_{\mathrm{sw}}(M)) \le R^*(M) < \log_2 M$ (breaking all three single-letter outer bounds on a deterministic channel) are new.

## Details

### 1. Proof of Claim 1 (Audit, Bootstrap, Lifted-MAC Characterization, Lower Semi-Computability)

**Edge-case audit of `MacNoncausalCommonState.lean`.**
In `Statement`:
- `hws : 0 < ∑ s : Fin kS, ws s` forces $kS \ge 1$ and $\sum_s ws(s) > 0$, so `stateOfWeights ws hws` is a valid `ProbDist (Fin kS)`.
- `0 < kX₁`, `0 < kX₂`, and `hv : ∀ s x₁ x₂, 0 < ∑ y : Fin kY, v s x₁ x₂ y` force $kY \ge 1$ and make `macStateOfWeights v hv` a valid state-indexed `MACChannel`.
- Taking $M_1 = M_2 = 1$ (with any constant encoders and constant decoder) gives `macStateAvgError = 0` for all $n \ge 1$, so $(0, 0)$ is achievable.
- For any $(n, M_1, M_2)$ code with error $\varepsilon$, Fano's inequality gives $(1 - \varepsilon)\log_2(M_1 M_2) - h(\varepsilon) \le I(M_1, M_2; Y^n) \le n \log_2 kY$. Taking $n \to \infty$ and $\varepsilon \to 0$ gives $R_1 + R_2 \le \log_2 kY$ for every achievable $(R_1, R_2)$, hence $0 \le C_{\mathrm{sum}}(P_S, W) \le \log_2 kY$. No edge-case bug exists.

**Unconditional finite-code bootstrap.**
Let $(f_1, f_2, g)$ be any $(k, M_1, M_2)$ code ($k, M_1, M_2 \ge 1$) for $(P_S, W)$ with `macStateAvgError` $= \varepsilon \in [0, 1]$. Define the state-free DM-MAC $\widetilde{W} : \mathrm{Fin}\,M_1 \times \mathrm{Fin}\,M_2 \to \mathrm{Fin}\,M_1 \times \mathrm{Fin}\,M_2$ by
$$\widetilde{W}(\hat m_1, \hat m_2 \mid m_1, m_2) := \sum_{s^k \in \mathcal{S}^k} P_S^{\otimes k}(s^k) \sum_{\substack{y^k \in \mathcal{Y}^k \\ g(y^k) = (\hat m_1, \hat m_2)}} \prod_{j=1}^k W\bigl(y_j \mid f_1(m_1, s^k)_j, f_2(m_2, s^k)_j, s_j\bigr).$$
Let $(M_1, M_2)$ be uniform on $\mathrm{Fin}\,M_1 \times \mathrm{Fin}\,M_2$ and $(\hat M_1, \hat M_2) \sim \widetilde{W}(\cdot \mid M_1, M_2)$. Since $\mathbb{P}((\hat M_1, \hat M_2) \ne (M_1, M_2)) = \varepsilon$, Fano's inequality yields
$$H(M_1, M_2 \mid \hat M_1, \hat M_2) \;\le\; h(\varepsilon) + \varepsilon \log_2(M_1 M_2),$$
(valid for all $M_1, M_2 \ge 1$, since for $M_1 M_2 = 1$ both sides vanish or RHS $\ge 0$). Therefore
$$I(M_1, M_2; \hat M_1, \hat M_2) \;=\; \log_2(M_1 M_2) - H(M_1, M_2 \mid \hat M_1, \hat M_2) \;\ge\; (1 - \varepsilon)\log_2(M_1 M_2) - h(\varepsilon).$$
Now let $(R_1, R_2)$ be any nonnegative rate pair strictly inside the Ahlswede–Liao pentagon of $\widetilde{W}$ under the uniform input distribution, scaled by $1/k$:
$$R_1 < \frac{1}{k} I(M_1; \hat M_1, \hat M_2 \mid M_2), \quad R_2 < \frac{1}{k} I(M_2; \hat M_1, \hat M_2 \mid M_1), \quad R_1 + R_2 < \frac{1}{k} I(M_1, M_2; \hat M_1, \hat M_2).$$
Pick $(R_1', R_2')$ with $R_i' > R_i$ (or $R_i' = 0$ if $R_i = 0$) still strictly inside the scaled pentagon. By the Ahlswede–Liao MAC coding theorem for the state-free DM-MAC $\widetilde{W}$, for every $\delta > 0$ there exists $B_0$ such that for all $B \ge B_0$ there is an outer code $(F_1, F_2, G)$ over $\widetilde{W}^{\otimes B}$ of message sizes $\max(1, \lfloor 2^{B k R_i'} \rfloor)$ and average error $\le \delta$. Composing $(F_1, F_2, G)$ blockwise with $(f_1, f_2, g)$ over $B$ consecutive state blocks $S_1^k, \dots, S_B^k$ (which are i.i.d., so the super-channel is memoryless with law $\widetilde{W}^{\otimes B}$) yields a code of blocklength $Bk$ for $(P_S, W)$ with error $\le \delta$. For arbitrary $n = Bk + r$ ($0 \le r < k$), padding with $r$ unused channel symbols maintains error $\le \delta$, and for all $n$ sufficiently large that $Bk R_i' \ge n R_i$ (which holds for all $n \ge N$ once $R_i' > R_i$ or $R_i = 0$), the message set sizes satisfy $\max(1, \lfloor 2^{B k R_i'} \rfloor) \ge \max(1, \lfloor 2^{n R_i} \rfloor)$ (we truncate extra messages without increasing average error — or pick the best subset of size $M_i$). Hence $(R_1, R_2)$ is operationally achievable (`IsMacStateAchievable`). Since the pentagon always contains a point with $R_1 + R_2 = \frac{1}{k} I(M_1, M_2; \hat M_1, \hat M_2) - \eta$ for every $\eta > 0$, we conclude
$$C_{\mathrm{sum}}(P_S, W) \;\ge\; \frac{1}{k} I(M_1, M_2; \hat M_1, \hat M_2) \;\ge\; \frac{1}{k}\Bigl((1 - \varepsilon)\log_2(M_1 M_2) - h(\varepsilon)\Bigr).$$
This also proves immediately that if $(R_1, R_2)$ is achievable along an infinite sequence of blocklengths $n_j \to \infty$ with error $\varepsilon_j \to 0$, then the bootstrap at $k = n_j$ implies every $(R_1', R_2') < (R_1, R_2)$ lies in `IsMacStateAchievable` for all $n \ge N$, so the closure $\mathcal{C}(P_S, W)$ is unchanged.

**Exact lifted-MAC characterization.**
For each $k \ge 1$, let $W^{(k)} : \mathcal{T}_{1,k} \times \mathcal{T}_{2,k} \to \mathcal{Y}^k$ be the state-free DM-MAC on $k$-letter strategies $\mathcal{T}_{i,k} = (\mathcal{X}_i^k)^{\mathcal{S}^k}$.
- *Achievability:* By the Ahlswede–Liao MAC coding theorem applied to $W^{(k)}$ (with padding as above), $C_{\mathrm{sum}}(P_S, W) \ge \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k)})$ for every $k \ge 1$.
- *Converse:* Given any $(k, M_1, M_2)$ code $(f_1, f_2, g)$ for $(P_S, W)$ with error $\varepsilon$, define independent random strategies $T_1 := f_1(M_1, \cdot) \in \mathcal{T}_{1,k}$ and $T_2 := f_2(M_2, \cdot) \in \mathcal{T}_{2,k}$. Since $(M_1, M_2) \perp S^k$, the law of $Y^k$ given $(T_1, T_2)$ is precisely $W^{(k)}(\cdot \mid T_1, T_2)$ and $M_1, M_2 - (T_1, T_2) - Y^k$. By Fano and data processing,
  $$\frac{1}{k}\log_2(M_1 M_2) \;\le\; \frac{1}{k} I(T_1, T_2; Y^k) + \frac{h(\varepsilon)}{k} + \varepsilon \frac{\log_2(M_1 M_2)}{k} \;\le\; \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k)}) + \frac{h(\varepsilon)}{k} + \varepsilon \log_2|\mathcal{Y}|.$$
  Taking $\liminf$ along an achieving sequence for any $(R_1, R_2) \in \mathcal{C}(P_S, W)$ yields $C_{\mathrm{sum}}(P_S, W) \le \sup_{k \ge 1} \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k)})$.
- *Superadditivity:* Given product laws $p^{(1)}(t_1)p^{(1)}(t_2)$ on $\mathcal{T}_{1,k_1} \times \mathcal{T}_{2,k_1}$ and $p^{(2)}(\tilde t_1)p^{(2)}(\tilde t_2)$ on $\mathcal{T}_{1,k_2} \times \mathcal{T}_{2,k_2}$, their product strategy $(t_i \otimes \tilde t_i)(s^{k_1}, \tilde s^{k_2}) := (t_i(s^{k_1}), \tilde t_i(\tilde s^{k_2}))$ induces the product channel $W^{(k_1)} \otimes W^{(k_2)}$ and mutual information $I(T_1, T_2; Y^{k_1}) + I(\tilde T_1, \tilde T_2; \tilde Y^{k_2})$. Thus $C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k_1 + k_2)}) \ge C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k_1)}) + C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k_2)})$, and Fekete's lemma gives $\sup_{k \ge 1} \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k)}) = \lim_{k \to \infty} \frac{1}{k} C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(k)})$.

**Uniform lower semi-computability.**
Given rational $(P_S, W)$ and rational $r \in \mathbb{Q}$, enumerate all finite tuples $(k, M_1, M_2, f_1, f_2, g)$ with $k, M_1, M_2 \ge 1$ and $f_i : \mathrm{Fin}\,M_i \times (\mathrm{Fin}\,k \to \mathcal{S}) \to (\mathrm{Fin}\,k \to \mathcal{X}_i)$, $g : (\mathrm{Fin}\,k \to \mathcal{Y}) \to \mathrm{Fin}\,M_1 \times \mathrm{Fin}\,M_2$. For each tuple, `macStateAvgError` $= \varepsilon \in \mathbb{Q}$ is computed exactly via finite rational arithmetic, and a rigorous rational lower bound $L_m(k, M_1, M_2, \varepsilon)$ converging monotonically from below to $\frac{1}{k}((1-\varepsilon)\log_2(M_1 M_2) - h(\varepsilon))$ as precision $m \to \infty$ is evaluated by dovetailing over $m$. Halt as soon as $L_m > r$.
- If the algorithm halts, the bootstrap theorem guarantees $r < L_m \le C_{\mathrm{sum}}(P_S, W)$.
- Conversely, if $r < C_{\mathrm{sum}}(P_S, W)$, pick $(R_1, R_2) \in \mathcal{C}(P_S, W)$ with $R_1 + R_2 > r$ and $\delta = (R_1 + R_2 - r)/4 > 0$; for sufficiently small $\varepsilon > 0$ and large $k$, an achievable $(k, M_1, M_2)$ code satisfies $\frac{1}{k}((1-\varepsilon)\log_2(M_1 M_2) - h(\varepsilon)) > r + \delta$, so the enumeration eventually finds it and halts.

If $C_{\mathrm{sum}}$ is also uniformly upper semi-computable, running the lower and upper semi-decision procedures in parallel on $p/q - 1/\mathrm{prec}$ and $p/q + 1/\mathrm{prec}$ yields a halting decider for `Statement`; conversely, a halting decider for `Statement` yields an upper semi-decision procedure by testing $s - 1/m$ with promise gap $1/(2m)$ for $m = 1, 2, \dots$.

**Exact computable subclasses.**
- *State-invariant MAC:* $W(\cdot \mid x_1, x_2, s) = W_0(\cdot \mid x_1, x_2)$ independent of $s \in \mathrm{supp}(P_S)$ gives $C_{\mathrm{sum}} = \max_{p(x_1)p(x_2)} I(X_1, X_2; Y)$ (standard Ahlswede–Liao MAC).
- *Decoder-observable state:* If the supports $\{y : \exists x_1, x_2,\, W(y \mid x_1, x_2, s) > 0\}$ are pairwise disjoint for $s \in \mathrm{supp}(P_S)$, then $S^n$ is a deterministic function of $Y^n$ almost surely, so $I(M_1, M_2; Y^n) = I(M_1, M_2; Y^n \mid S^n) \le \sum_{i=1}^n I(X_{1i}, X_{2i}; Y_i \mid S^n) \le n \sum_s P_S(s) \max_{p(x_1)p(x_2)} I(X_1, X_2; Y \mid S = s)$ (since $X_{1i} \perp X_{2i} \mid S^n$). Achievability is immediate by multiplexing per-state MAC codes over typical state blocks.
- *Single-active-sender MAC:* If $W(\cdot \mid x_1, x_2, s)$ does not depend on $x_2$, then $R_2 = 0$ and the channel is a single-user Gel'fand–Pinsker DMC with computable single-letter capacity $\max_{p(u, x_1 \mid s)} [I(U; Y) - I(U; S)]$. $\square$

---

### 2. Proof of Claim 2 (Coupled Product-Mixture GP Outer Bound & 115-Bit Certificate on $W_{3/10}$)

**Part A: General converse for $C_{\mathrm{out}}^{\mathrm{CPM}}(P_S, W)$ and $\mathcal{R}_{\mathrm{out}}^{\mathrm{CPM}}(P_S, W)$.**
Let $(f_1, f_2, g)$ be any $(n, M_1, M_2)$ code for $(P_S, W)$ with average error $\varepsilon_n \to 0$. Let $J \sim \mathrm{Unif}\{1, \dots, n\}$ be independent of $(M_1, M_2, S^n, Y^n)$, and set
$$S := S_J,\quad X_1 := X_{1J},\quad X_2 := X_{2J},\quad Y := Y_J, \quad Q := (J, S^{J-1}, S_{J+1}^n), \quad U := (J, M_1, M_2, Y^{J-1}, S_{J+1}^n).$$
Observe three exact structural properties of the induced single-letter joint law:
1. $Q \perp\!\!\!\perp S$, because $S^n$ is i.i.d. and $J \perp S^n$.
2. $X_1 \perp\!\!\!\perp X_2 \mid (S, Q)$, because given $(J = i, S^n = s^n)$, $X_{1i} = f_{1i}(M_1, s^n)$ and $X_{2i} = f_{2i}(M_2, s^n)$ with $M_1 \perp M_2$.
3. $(Q, U) - (X_1, X_2, S) - Y$, because the channel is memoryless.

Now evaluate both converse bounds on this *same* distribution:
- *Gel'fand–Pinsker bound:* Since $(M_1, M_2) \perp S^n$, the standard Csiszár sum identity gives
  $$\begin{aligned}
  I(M_1, M_2; Y^n) &= I(M_1, M_2; Y^n) - I(M_1, M_2; S^n) \\
  &= \sum_{i=1}^n \Bigl[I(M_1, M_2; Y_i \mid Y^{i-1}, S_{i+1}^n) - I(M_1, M_2; S_i \mid Y^{i-1}, S_{i+1}^n)\Bigr] \\
  &= \sum_{i=1}^n \Bigl[I(M_1, M_2, Y^{i-1}, S_{i+1}^n; Y_i) - I(M_1, M_2, Y^{i-1}, S_{i+1}^n; S_i) - I(Y^{i-1}; Y_i)\Bigr] \\
  &\le n\bigl[I(U; Y \mid J) - I(U; S \mid J)\bigr] \;\le\; n\bigl[I(U; Y) - I(U; S)\bigr],
  \end{aligned}$$
  where the third equality uses $\sum_{i=1}^n [I(Y^{i-1}, S_{i+1}^n; Y_i) - I(Y^{i-1}, S_{i+1}^n; S_i)] = \sum_{i=1}^n I(Y^{i-1}; Y_i) \ge 0$ (by Csiszár's sum identity $\sum_i I(S_{i+1}^n; Y_i \mid Y^{i-1}) = \sum_i I(Y^{i-1}; S_i \mid S_{i+1}^n)$ and $S_{i+1}^n \perp S_i$), and the last step uses $I(J; S) = 0$ and $I(J; Y) \ge 0$ (with $J$ included inside $U$).
- *Decoder-CSI bound:*
  $$\begin{aligned}
  I(M_1, M_2; Y^n) &\le I(M_1, M_2; Y^n \mid S^n) = \sum_{i=1}^n I(M_1, M_2; Y_i \mid Y^{i-1}, S^n) \\
  &\le \sum_{i=1}^n \bigl[H(Y_i \mid S^n) - H(Y_i \mid X_{1i}, X_{2i}, S^n)\bigr] = n\, I(X_1, X_2; Y \mid S, Q).
  \end{aligned}$$
  (Likewise, $I(M_1; Y^n \mid M_2) \le n\, I(X_1; Y \mid X_2, S, Q)$ and $I(M_2; Y^n \mid M_1) \le n\, I(X_2; Y \mid X_1, S, Q)$ yield the coupled region outer bound $\mathcal{R}_{\mathrm{out}}^{\mathrm{CPM}}(P_S, W)$.)

Since $I(U; Y) - I(U; S)$ depends only on the marginal $p(u, x_1, x_2, s, y) = p(s, x_1, x_2)\,p(u \mid x_1, x_2, s)\,W(y \mid x_1, x_2, s)$ and not on $Q$ (given $(x_1, x_2, s)$), we may drop any dependence of $U$ on $Q$ without changing either term.
- *Carathéodory cardinality bounds:* Fixing the marginal $p(x_1, x_2 \mid s)$ (which has $|\mathcal{S}|(|\mathcal{X}_1||\mathcal{X}_2| - 1)$ free coordinates), the vector $(p(x_1, x_2 \mid s, q),\, I(X_1, X_2; Y \mid S, Q = q)) \in \mathbb{R}^{|\mathcal{S}|(|\mathcal{X}_1||\mathcal{X}_2| - 1) + 1}$ lies in the convex hull of product-law points, so by Carathéodory's theorem $|\mathcal{Q}| \le |\mathcal{S}|(|\mathcal{X}_1||\mathcal{X}_2| - 1) + 2$ suffices. Similarly, fixing $p(s, x_1, x_2)$, $I(U; Y) - I(U; S) = H(Y) - H(S) + \sum_u p(u)[H(S \mid U = u) - H(Y \mid U = u)]$, so preserving $p(s, x_1, x_2)$ ($|\mathcal{S}||\mathcal{X}_1||\mathcal{X}_2| - 1$ free coordinates) and $\sum_u p(u)[H(S \mid U = u) - H(Y \mid U = u)]$ requires at most $|\mathcal{U}| \le |\mathcal{S}||\mathcal{X}_1||\mathcal{X}_2| + 1$ points. By compactness, Fano's inequality as $n \to \infty$ gives $C_{\mathrm{sum}}(P_S, W) \le C_{\mathrm{out}}^{\mathrm{CPM}}(P_S, W)$.

**Part B: Exact Lagrangian dual & 9-corner convexity reduction on $W_\varepsilon$ ($\varepsilon = 3/10$).**
Consider $W_\varepsilon$ ($\varepsilon \in (0, 1/2)$) with $S \sim \mathrm{Bern}(1/2)$, $X_1, X_2, Y \in \{0, 1\}$, and $Y = X_1$ if $X_1 = X_2$, else $Y \sim \mathrm{BSC}_\varepsilon(S)$.
1. *Standard outer bounds:*
   - $C_{\mathrm{coop}}(W_\varepsilon) = 1$: since $|\mathcal{Y}| = 2$, $C_{\mathrm{coop}} \le 1$; setting $X_1 = X_2 = U \sim \mathrm{Bern}(1/2)$ yields $Y = U$ noiselessly.
   - $C_{\mathrm{dec-CSI}}(W_\varepsilon) = \max_{(p_1, p_2) \in [0, 1]^2} I_{\mathrm{prod}}(p_1, p_2)$, where at $S = 0$ (and symmetrically at $S = 1$), writing $r_0 = (1-p_1)(1-p_2)$, $r_1 = p_1 p_2$, $r_d = 1 - r_0 - r_1 = p_1 + p_2 - 2 p_1 p_2$,
     $$I_{\mathrm{prod}}(p_1, p_2) = h(r_1 + \varepsilon r_d) - r_d h(\varepsilon).$$
     At $\varepsilon = 3/10$ and $p_1 = p_2 = 683/1000$, `mpmath.iv` certifies $C_{\mathrm{dec-CSI}}(W_{3/10}) \ge 0.59140167617$.
2. *Involution symmetrization (cardinality-free):* Let $\sigma(s, x_1, x_2, y) := (1-s, 1-x_1, 1-x_2, 1-y)$, which preserves both $P_S$ and $W_\varepsilon$. For any feasible $(Q, U, S, X_1, X_2, Y)$ (with arbitrary finite $|\mathcal{Q}|, |\mathcal{U}|$), let $B \sim \mathrm{Bern}(1/2)$ be an independent coin and form the 50/50 mixture with $\sigma$, setting $Q' = (B, Q)$ and $U' = (B, U)$. Then $Q' \perp S$, $X_1' \perp X_2' \mid (S, Q')$, $I(X_1', X_2'; Y' \mid S, Q') = I(X_1, X_2; Y \mid S, Q)$, and
   $$I(U'; Y') - I(U'; S) = I(B; Y') + \bigl[I(U; Y \mid B) - I(U; S \mid B)\bigr] \ge I(U; Y) - I(U; S)$$
   (since $B \perp S$). Let $Z(x_1, x_2) \in \{0, 1, d\}$ denote $(0,0) \mapsto 0$, $(1,1) \mapsto 1$, $x_1 \ne x_2 \mapsto d$. Under the symmetrized law, $P(Y' = 0) = P(Y' = 1) = 1/2$ (so $H(Y') = 1 = H(S)$), and the marginal $P(Z \mid S)$ is symmetric:
   $$a := \mathbb{P}(Z = 0 \mid S = 0) = \mathbb{P}(Z = 1 \mid S = 1), \qquad b := \mathbb{P}(Z = 1 \mid S = 0) = \mathbb{P}(Z = 0 \mid S = 1), \qquad d := 1 - a - b.$$
3. *Lagrangian decoupling:* Fix any $\lambda \in (0, 1)$ and any real multipliers $\nu_a, \nu_b \in \mathbb{R}$.
   - *Term 1 (GP term):* Since $H(Y') = H(S) = 1$,
     $$I(U'; Y') - I(U'; S) = \mathbb{E}_{U'}\bigl[H(S \mid U') - H(Y' \mid U')\bigr] = \mathbb{E}_{U'}\bigl[h(p_S(U')) - h(p_Y(U'))\bigr],$$
     where for each realization $U' = u$, letting $w = (w_{0,0}, w_{0,1}, w_{0,d}, w_{1,0}, w_{1,1}, w_{1,d}) \in \Delta_6$ be the conditional law of $(S, Z)$ given $U' = u$, we have $p_S(w) = w_{1,0} + w_{1,1} + w_{1,d}$ and $p_Y(w) = w_{0,1} + \varepsilon w_{0,d} + w_{1,1} + (1 - \varepsilon) w_{1,d}$. Since $\mathbb{E}_{U'}[w_{0,0} + w_{1,1}] = a$ and $\mathbb{E}_{U'}[w_{0,1} + w_{1,0}] = b$,
     $$\lambda\bigl[I(U'; Y') - I(U'; S)\bigr] - \nu_a a - \nu_b b \;\le\; T_1(\lambda, \nu_a, \nu_b) := \max_{w \in \Delta_6}\Bigl[\lambda\bigl(h(p_S(w)) - h(p_Y(w))\bigr) - \nu_a(w_{0,0} + w_{1,1}) - \nu_b(w_{0,1} + w_{1,0})\Bigr].$$
   - *Term 2 (Decoder-CSI term):* For each $q$, the $S = 0$ contribution satisfies $(1 - \lambda) I(X_1', X_2'; Y' \mid S = 0, Q' = q) + \nu_a r_{0,q}(0) + \nu_b r_{1,q}(0) \le T_2(\lambda, \nu_a, \nu_b)$, where
     $$T_2(\lambda, \nu_a, \nu_b) := \max_{(p_1, p_2) \in [0, 1]^2} \Bigl[(1 - \lambda) I_{\mathrm{prod}}(p_1, p_2) + \nu_a (1 - p_1)(1 - p_2) + \nu_b p_1 p_2\Bigr].$$
     By the flip $(p_1, p_2) \mapsto (1 - p_1, 1 - p_2)$, the $S = 1$ contribution satisfies $(1 - \lambda) I(X_1', X_2'; Y' \mid S = 1, Q' = q) + \nu_a r_{1,q}(1) + \nu_b r_{0,q}(1) \le T_2(\lambda, \nu_a, \nu_b)$ as well. Averaging over $S \sim \mathrm{Bern}(1/2)$ and $Q'$ gives
     $$(1 - \lambda) I(X_1', X_2'; Y' \mid S, Q') + \nu_a a + \nu_b b \;\le\; T_2(\lambda, \nu_a, \nu_b).$$
   - Adding Terms 1 and 2 cancels $\nu_a a + \nu_b b$ identically, yielding for all $(\lambda, \nu_a, \nu_b)$:
     $$C_{\mathrm{out}}^{\mathrm{CPM}}(W_\varepsilon) \;\le\; T_1(\lambda, \nu_a, \nu_b) + T_2(\lambda, \nu_a, \nu_b).$$
4. *Exact 9-corner reduction of $T_1$:* Parameterize any $w \in \Delta_6$ by $p_S = w_{1,0} + w_{1,1} + w_{1,d} \in [0, 1]$ and the conditional distributions $\tilde w_0 = (\tilde w_{0,0}, \tilde w_{0,1}, \tilde w_{0,d})$ given $S = 0$ and $\tilde w_1 = (\tilde w_{1,0}, \tilde w_{1,1}, \tilde w_{1,d})$ given $S = 1$. Let $y_0 := \tilde w_{0,1} + \varepsilon \tilde w_{0,d} \in [0, 1]$ and $y_1 := \tilde w_{1,1} + (1 - \varepsilon) \tilde w_{1,d} \in [0, 1]$, so $p_Y(w) = (1 - p_S) y_0 + p_S y_1$.
   - For fixed $y_0 \in [0, 1]$, minimizing $\nu_a \tilde w_{0,0} + \nu_b \tilde w_{0,1}$ subject to $\tilde w_{0,1} + \varepsilon \tilde w_{0,d} = y_0$ yields the lower convex envelope $\phi_0(y_0)$ of the three points $\{(0, \nu_a), (\varepsilon, 0), (1, \nu_b)\}$, which is piecewise affine with at most one interior breakpoint at $y_0 = \varepsilon$.
   - Symmetrically, for fixed $y_1 \in [0, 1]$, minimizing $\nu_b \tilde w_{1,0} + \nu_a \tilde w_{1,1}$ yields $\phi_1(y_1) = \phi_0(1 - y_1)$, piecewise affine with at most one interior breakpoint at $y_1 = 1 - \varepsilon$.
   - Therefore, for any fixed $p_S \in [0, 1]$, on each of the four rectangles $[0, \varepsilon] \times [0, 1 - \varepsilon]$, $[0, \varepsilon] \times [1 - \varepsilon, 1]$, $[\varepsilon, 1] \times [0, 1 - \varepsilon]$, $[\varepsilon, 1] \times [1 - \varepsilon, 1]$, the objective $\lambda(h(p_S) - h((1 - p_S)y_0 + p_S y_1)) - (1 - p_S)\phi_0(y_0) - p_S \phi_1(y_1)$ is the sum of a **convex** function of $(y_0, y_1)$ (namely $-\lambda h((1 - p_S)y_0 + p_S y_1)$) and an **affine** function of $(y_0, y_1)$!
   - A convex function on a compact rectangle attains its maximum at a corner, so the supremum over $(y_0, y_1) \in [0, 1]^2$ is attained at one of the $3 \times 3 = 9$ discrete pairs $(y_0, y_1) \in \{0, \varepsilon, 1\} \times \{0, 1 - \varepsilon, 1\}$ with corresponding vertex costs $c_0 \in \{\nu_a, 0, \nu_b\}$ and $c_1 \in \{\nu_b, 0, \nu_a\}$ (since $\phi_0(0) \le \nu_a$, etc., actually at the 3 vertices of the simplex for $S=0$ and $S=1$; wait: if $0 > (1-\varepsilon)\nu_a + \varepsilon\nu_b$, then $\phi_0(\varepsilon) < 0$, which is already a convex combination of $y_0 = 0$ and $y_0 = 1$ — i.e., $\phi_0$ is affine on the whole $[0, 1]$ with corners $\{0, 1\}$! In all cases, every corner of the piecewise-linear regions has $(y_0, \phi_0(y_0)) \in \{(0, \nu_a), (\varepsilon, 0), (1, \nu_b)\}$ or lies on the segment between $(0, \nu_a)$ and $(1, \nu_b)$, so the maximum over $(y_0, y_1)$ is *always* attained among the 9 pairs $\{(0, \nu_a), (\varepsilon, 0), (1, \nu_b)\} \times \{(0, \nu_b), (1 - \varepsilon, 0), (1, \nu_a)\}$!).
5. *115-bit interval certification:* At $\varepsilon = 3/10$ and exact rational multipliers $(\lambda, \nu_a, \nu_b) = (\frac{421}{1000}, \frac{532}{1000}, \frac{320}{1000})$, note that $(1-\varepsilon)\nu_a + \varepsilon\nu_b > 0$, so $(\varepsilon, 0)$ is indeed an extreme point of $\phi_0$. Running `code/wave3-nit/certify_cpm_outer_bound.py` (`mpmath.iv`, `dps = 35` $> 115$ bits) certifies:
   - $T_1 \le 0.004271046577$ (2,692 1D boxes across all 9 vertex pairs),
   - $T_2 \le 0.548702824600$ (87,029 2D boxes on $[0, 1]^2$, exploiting $p_1 \leftrightarrow p_2$ symmetry, monotonicity of $p_Y = r_1 + \varepsilon r_d$, and corner extrema of the bilinear part $-(1-\lambda)h(\varepsilon)r_d + \nu_a r_0 + \nu_b r_1$),
   - $C_{\mathrm{out}}^{\mathrm{CPM}}(W_{3/10}) \le T_1 + T_2 \le 0.552973871177$,
   - $C_{\mathrm{dec-CSI}}(W_{3/10}) - C_{\mathrm{out}}^{\mathrm{CPM}}(W_{3/10}) \ge 0.038427804993$ bits. $\square$

---

### 3. Proof of Claim 3 (Combinatorial Fiber-Intersection Converse for $W_{\mathrm{sw}}(M)$)

**Collapse of single-letter outer bounds.**
For $W_{\mathrm{sw}}(M)$ ($Y = X_1$ if $S = 0$, $Y = X_2$ if $S = 1$, $S \sim \mathrm{Bern}(1/2)$), since $|\mathcal{Y}| = M$, all three outer bounds are at most $\log_2 M$. Setting $Q$ constant, $X_1, X_2 \sim \mathrm{Unif}[M]$ independent of $S$, and $U = Y$ (valid since $Y$ is deterministic given $(X_1, X_2, S)$) yields $I(X_1, X_2; Y \mid S, Q) = \log_2 M$ and $I(U; Y) - I(U; S) = H(Y) - I(Y; S) = H(Y \mid S) = \log_2 M$. Thus $C_{\mathrm{coop}} = C_{\mathrm{dec-CSI}} = C_{\mathrm{out}}^{\mathrm{CPM}} = \log_2 M$.

**Individual rate bounds.**
For any $(n, M_1, M_2)$ code with error $\varepsilon$, Fano's inequality gives
$$(1 - \varepsilon)\log_2 M_1 - h(\varepsilon) \;\le\; I(M_1; Y^n \mid M_2) \;\le\; I(M_1; Y^n \mid M_2, S^n) \;=\; H(Y^n \mid M_2, S^n) \;\le\; \sum_{i=1}^n H(Y_i \mid M_2, S^n).$$
When $S_i = 1$, $Y_i = f_{2i}(M_2, S^n)$ is completely determined by $(M_2, S^n)$, so $H(Y_i \mid M_2, S^n, S_i = 1) = 0$; when $S_i = 0$, $H(Y_i \mid M_2, S^n, S_i = 0) \le \log_2 M$. Hence $H(Y^n \mid M_2, S^n) \le \frac{n}{2}\log_2 M$, yielding $R_1 \le \frac{1}{2}\log_2 M$ (and symmetrically $R_2 \le \frac{1}{2}\log_2 M$) for every $(R_1, R_2) \in \mathcal{C}(W_{\mathrm{sw}}(M))$.

**Fiber-Intersection Converse.**
Let $(R_1, R_2)$ be operationally achievable on $W_{\mathrm{sw}}(M)$, and let $(f_1, f_2, g)$ be an $(n, M_1, M_2)$ code with average error $\varepsilon \in (0, 1/16)$ and $M_i = \max(1, \lfloor 2^{n R_i} \rfloor)$. Write $\Phi(m_1, m_2, s^n) \in [M]^n$ for the deterministic channel output, $p_{m_1, m_2}(y^n) := \mathbb{P}_{S^n}(\Phi(m_1, m_2, S^n) = y^n)$, $\Delta(m_1, m_2) := \frac{1}{n} H(Y^n \mid M_1 = m_1, M_2 = m_2)$, and $\Delta := \frac{1}{n} H(Y^n \mid M_1, M_2) = \mathbb{E}[\Delta(M_1, M_2)]$.

1. *Sum-rate–equivocation tradeoff:* By Fano's inequality,
   $$\frac{1}{n}\log_2(M_1 M_2) \;\le\; \frac{1}{n}\bigl(H(Y^n) - H(Y^n \mid M_1, M_2)\bigr) + \frac{h(\varepsilon)}{n} + \varepsilon\frac{\log_2(M_1 M_2)}{n} \;\le\; \log_2 M - \Delta + \delta_1(\varepsilon, n),$$
   with $\delta_1(\varepsilon, n) := \frac{h(\varepsilon)}{n} + \varepsilon \log_2 M$.
2. *Injective dominant outputs on good pairs:* Let $\mathcal{G} := \{(m_1, m_2) : \mathbb{P}_{S^n}(g(\Phi(m_1, m_2, S^n)) \ne (m_1, m_2)) \le \sqrt{\varepsilon}\}$. By Markov's inequality, $|\mathcal{G}| \ge (1 - \sqrt{\varepsilon}) M_1 M_2$. For each $(m_1, m_2) \in \mathcal{G}$, set $G_{m_1, m_2} := \{y^n \in [M]^n : g(y^n) = (m_1, m_2)\}$ and $p_{\max} := \max_{y^n \in G_{m_1, m_2}} p_{m_1, m_2}(y^n)$. Since $\sum_{y^n \in G_{m_1, m_2}} p_{m_1, m_2}(y^n) \ge 1 - \sqrt{\varepsilon}$ and every term $p \log_2(1/p) \ge 0$,
   $$(1 - \sqrt{\varepsilon})\log_2\frac{1}{p_{\max}} \;\le\; \sum_{y^n \in G_{m_1, m_2}} p_{m_1, m_2}(y^n)\log_2\frac{1}{p_{m_1, m_2}(y^n)} \;\le\; n \Delta(m_1, m_2),$$
   so there exists $y^*(m_1, m_2) \in G_{m_1, m_2}$ whose state fiber $A(m_1, m_2) := \{s^n \in \{0, 1\}^n : \Phi(m_1, m_2, s^n) = y^*(m_1, m_2)\}$ has density
   $$\mu(m_1, m_2) := \frac{|A(m_1, m_2)|}{2^n} = p_{m_1, m_2}(y^*(m_1, m_2)) \;\ge\; 2^{-\frac{n\Delta(m_1, m_2)}{1 - \sqrt{\varepsilon}}}.$$
   Since $g(y^*(m_1, m_2)) = (m_1, m_2)$, the map $(m_1, m_2) \mapsto y^*(m_1, m_2)$ is **injective** on $\mathcal{G}$.
3. *Selecting a typical slice $m_1^*$:* Set $\eta := \varepsilon^{1/4} \in (0, 1/2)$, $\mathcal{G}_2(m_1) := \{m_2 : (m_1, m_2) \in \mathcal{G}\}$, and $X(m_1) := \frac{1}{M_2}\sum_{m_2 \in \mathcal{G}_2(m_1)} \Delta(m_1, m_2) \ge 0$. Since $\mathbb{E}_{M_1}[1 - |\mathcal{G}_2(M_1)|/M_2] \le \sqrt{\varepsilon} = \eta^2$ and $\mathbb{E}_{M_1}[X(M_1)] \le \Delta$, Markov's inequality gives
   $$\mathbb{P}\bigl(|\mathcal{G}_2(M_1)| < (1 - 2\eta)M_2\bigr) \le \frac{\eta}{2}, \qquad \mathbb{P}\!\left(X(M_1) > \frac{\Delta}{1 - \eta}\right) \le 1 - \eta$$
   (the second holds trivially with probability $0$ if $\Delta = 0$). Since $\frac{\eta}{2} + (1 - \eta) = 1 - \frac{\eta}{2} < 1$, there exists $m_1^* \in [M_1]$ such that $\mathcal{M}_2 := \mathcal{G}_2(m_1^*)$ satisfies $|\mathcal{M}_2| \ge (1 - 2\eta) M_2$ and
   $$\frac{1}{|\mathcal{M}_2|}\sum_{m_2 \in \mathcal{M}_2} \Delta(m_1^*, m_2) \;=\; \frac{M_2}{|\mathcal{M}_2|} X(m_1^*) \;\le\; \frac{\Delta}{(1 - \eta)(1 - 2\eta)}.$$
4. *Jensen + Cauchy–Schwarz lower bound on pairwise fiber intersections:* Let $\tilde\Delta := \frac{\Delta}{(1 - \eta)(1 - 2\eta)(1 - \sqrt{\varepsilon})}$. By Jensen's inequality on $x \mapsto 2^{-x}$, $\bar\mu := \frac{1}{|\mathcal{M}_2|}\sum_{m_2 \in \mathcal{M}_2} \mu(m_1^*, m_2) \ge 2^{-n\tilde\Delta}$. By Cauchy–Schwarz over $s^n \in \{0, 1\}^n$,
   $$\frac{1}{|\mathcal{M}_2|^2}\sum_{m_2, m_2' \in \mathcal{M}_2} \frac{|A(m_1^*, m_2) \cap A(m_1^*, m_2')|}{2^n} = \frac{1}{2^n}\sum_{s^n} \left(\frac{1}{|\mathcal{M}_2|}\sum_{m_2 \in \mathcal{M}_2} \mathbf{1}[s^n \in A(m_1^*, m_2)]\right)^2 \;\ge\; \bar\mu^2 \;\ge\; 2^{-2n\tilde\Delta}.$$
   Hence there exists $m_2^* \in \mathcal{M}_2$ such that
   $$\frac{1}{|\mathcal{M}_2|}\sum_{m_2' \in \mathcal{M}_2} \frac{|A(m_1^*, m_2^*) \cap A(m_1^*, m_2')|}{2^n} \;\ge\; 2^{-2n\tilde\Delta}.$$
5. *Key fiber-intersection Hamming bound:* For every $m_2' \in \mathcal{M}_2$, let $K := \{i \in [n] : y^*(m_1^*, m_2^*)_i \ne y^*(m_1^*, m_2')_i\}$, so $|K| = d_H(y^*(m_1^*, m_2^*), y^*(m_1^*, m_2'))$. For every $s^n \in A(m_1^*, m_2^*) \cap A(m_1^*, m_2')$ and every $i \in K$, if $s_i = 0$ then $y^*(m_1^*, m_2^*)_i = f_{1i}(m_1^*, s^n) = y^*(m_1^*, m_2')_i$, contradicting $i \in K$. Therefore $s_i = 1$ for all $i \in K$, which implies
   $$\frac{|A(m_1^*, m_2^*) \cap A(m_1^*, m_2')|}{2^n} \;\le\; 2^{-|K|} \;=\; 2^{-d_H(y^*(m_1^*, m_2^*),\, y^*(m_1^*, m_2'))}.$$
6. *One-line Hamming-ball split:* Set $\mathcal{Y}_0 := \{y^*(m_1^*, m_2') : m_2' \in \mathcal{M}_2\} \subseteq [M]^n$ and $y^* := y^*(m_1^*, m_2^*)$. By injectivity, $|\mathcal{Y}_0| = |\mathcal{M}_2| \ge (1 - 2\eta) M_2$. Let $r_n := \frac{1}{n}\log_2 |\mathcal{Y}_0|$ and $\rho_n := \rho_M(r_n) \in [0, 1 - 1/M]$, so $v_M(\rho_n) = r_n$.
   Observe the algebraic lemma: at $t_0 := \frac{M - 1}{M + 1}$,
   $$v_M(t_0) = h\!\left(\frac{M - 1}{M + 1}\right) + \frac{M - 1}{M + 1}\log_2(M - 1) = \log_2(M + 1) - \frac{2}{M + 1}.$$
   For every $M \ge 2$, $\frac{(M + 1)^2}{M} = M + 2 + \frac{1}{M} \ge \frac{9}{2} > 4$, hence
   $$v_M(t_0) - \frac{1}{2}\log_2 M = \frac{1}{2}\log_2\!\left(\frac{(M + 1)^2}{M}\right) - \frac{2}{M + 1} > 1 - \frac{2}{3} = \frac{1}{3} > 0.$$
   Since $r_n \le R_2 + o(1) \le \frac{1}{2}\log_2 M + o(1)$, for all sufficiently large $n$ we have $r_n < v_M(t_0)$ and therefore $\rho_n < t_0 = \frac{M - 1}{M + 1}$.
   Now observe that $\frac{d}{dt}\bigl[v_M(t) - t\bigr] = \log_2\!\left(\frac{(1 - t)(M - 1)}{2t}\right) \ge 0$ precisely on $t \in [0, t_0]$. Setting $L := \lfloor n \rho_n \rfloor$, splitting $\mathcal{Y}_0$ into $\{y : d_H(y^*, y) \le L\}$ and $\{y : d_H(y^*, y) > L\}$, and using $\binom{n}{k} \le 2^{n h(k/n)}$ gives
   $$\begin{aligned}
   \sum_{y \in \mathcal{Y}_0} 2^{-d_H(y^*, y)} &\le \sum_{k=0}^{L} \binom{n}{k}(M - 1)^k 2^{-k} + |\mathcal{Y}_0| \cdot 2^{-L} \\
   &\le \sum_{k=0}^{L} 2^{n [v_M(k/n) - k/n]} + |\mathcal{Y}_0| \cdot 2^{-n\rho_n + 1} \\
   &\le (L + 1)\,2^{n [v_M(\rho_n) - \rho_n]} + 2|\mathcal{Y}_0|\,2^{-n\rho_n} \;=\; (L + 3)\,|\mathcal{Y}_0|\,2^{-n\rho_n}.
   \end{aligned}$$
   Combining Steps 4, 5, and 6 yields $2^{-2n\tilde\Delta} \le (n + 3)\,2^{-n\rho_n}$, hence $2\tilde\Delta \ge \rho_n - \frac{\log_2(n + 3)}{n}$.
7. *Passing to the limit:* Taking $n \to \infty$ (with $r_n \to R_2$ and continuity of $\rho_M$) and then $\varepsilon \to 0$ gives $2\Delta \ge \rho_M(R_2)$ (and $R_1 + R_2 \le \log_2 M - \Delta$). By symmetry ($m_1 \leftrightarrow m_2$), $2\Delta \ge \rho_M(\max(R_1, R_2))$, whence
   $$R_1 + R_2 \;\le\; \log_2 M - \frac{1}{2}\,\rho_M\bigl(\max(R_1, R_2)\bigr).$$
   By continuity, the same holds on the closure $\mathcal{C}(W_{\mathrm{sw}}(M))$. Since $\max(R_1, R_2) \ge \frac{R_1 + R_2}{2}$, setting $R := R_1 + R_2$ gives $2(\log_2 M - R) \ge \rho_M(R/2)$, i.e., $v_M(2(\log_2 M - R)) \ge R/2$, so $R \le R^*(M) < \log_2 M$.
8. *Asymptotic limit as $M \to \infty$:* Set $\delta_M := 2(\log_2 M - R^*(M)) \in (0, 1 - 1/M)$. The root equation $h(\delta_M) + \delta_M \log_2(M - 1) = \frac{1}{2}\log_2 M - \frac{1}{4}\delta_M$ divided by $\log_2 M$ reads
   $$\delta_M \frac{\log_2(M - 1)}{\log_2 M} + \frac{h(\delta_M) + \delta_M / 4}{\log_2 M} = \frac{1}{2}.$$
   Since $0 \le h(\delta_M) + \delta_M/4 \le 5/4$ and $\frac{\log_2(M - 1)}{\log_2 M} \to 1$, we have $\delta_M \to \frac{1}{2}$, hence $\log_2 M - R^*(M) = \frac{1}{2}\delta_M \to \frac{1}{4}$. Certified intervals for $R^*(M)$ at $M \in \{2, 3, 4, 5, 6, 8, 16, 64, 1024\}$ are verified in `code/wave3-nit/certify_switch_mac.py`. $\square$

---

### 4. Proof of Claim 4 (Exact GP Reduction, Closed-Form Upper Bound, and Separation on $W_{\mathrm{sw}}(M)$)

**Step 1: Exact cardinality reduction for $R_{\mathrm{sum}}^{\mathrm{GP}}(W_{\mathrm{sw}}(M))$.**
Because $R_{\mathrm{sum}}^{\mathrm{GP}}$ is a supremum of single-$q$ values $I(U_1, U_2; Y) - I(U_1; S) - I(U_2; S)$ over $p(u_1, x_1 \mid s)\,p(u_2, x_2 \mid s)$, we may drop $Q$. Fix any finite-alphabet $p(u_1 \mid s)\,p(u_2 \mid s)$ and $p(x_2 \mid u_2, s)$. Then $I(U_1; S)$ and $I(U_2; S)$ do not depend on $p(x_1 \mid u_1, s)$, while the conditional output law $p(y \mid u_1, u_2) = P(S = 0 \mid u_1, u_2)\,p(x_1 = y \mid u_1, S = 0) + P(S = 1 \mid u_1, u_2)\,p(x_2 = y \mid u_2, S = 1)$ is affine in $p(x_1 \mid u_1, S = 0)$. Because $I(U_1, U_2; Y)$ is convex in the channel $p(y \mid u_1, u_2)$ for fixed input law $p(u_1, u_2)$, its maximum over $p(x_1 \mid u_1, S = 0)$ is attained at an extreme point—a deterministic map $x_1 : \mathcal{U}_1 \to [M]$. Fixing $x_1$, the same argument shows $p(x_2 \mid u_2, S = 1)$ may be taken deterministic: $x_2 : \mathcal{U}_2 \to [M]$.

Now define $V_1 := x_1(U_1) \in [M]$ and $V_2 := x_2(U_2) \in [M]$. Clearly $V_1 - S - V_2$, $Y = V_1$ if $S = 0$, $Y = V_2$ if $S = 1$, and $H(Y \mid U_1, U_2, S) = H(Y \mid V_1, V_2, S) = 0$. Since $U_1 \perp U_2 \mid S$, we have $I(U_1; S) + I(U_2; S) = I(U_1, U_2; S) + I(U_1; U_2) = H(S) - H(S \mid U_1, U_2) + I(U_1; U_2)$, and similarly for $(V_1, V_2)$. Using $H(S \mid U_1, U_2) - H(Y \mid U_1, U_2) = H(S \mid U_1, U_2, Y) - H(Y \mid U_1, U_2, S) = H(S \mid U_1, U_2, Y)$ yields the exact identity
$$I(U_1, U_2; Y) - I(U_1; S) - I(U_2; S) \;=\; H(Y) - H(S) + H(S \mid U_1, U_2, Y) - I(U_1; U_2).$$
Because $(V_1, V_2)$ is a function of $(U_1, U_2)$, conditioning reduces entropy ($H(S \mid U_1, U_2, Y) \le H(S \mid V_1, V_2, Y)$) and data processing gives $-I(U_1; U_2) \le -I(V_1; V_2)$, while $H(Y)$ and $H(S)$ are unchanged. Hence
$$I(U_1, U_2; Y) - I(U_1; S) - I(U_2; S) \;\le\; I(V_1, V_2; Y) - I(V_1; S) - I(V_2; S).$$

**Step 2: Elementary lemma $h(t) \le 2\sqrt{t(1 - t)}$.**
For $f(t) := 2\sqrt{t(1 - t)} - h(t)$ on $(0, 1/2]$, we have $f(0^+) = f(1/2) = 0$, $f'(t) = \frac{1 - 2t}{\sqrt{t(1 - t)}} - \log_2\frac{1 - t}{t}$, and $f''(t) = \frac{1}{t(1 - t)}\bigl(\frac{1}{\ln 2} - \frac{1}{2\sqrt{t(1 - t)}}\bigr)$. As $t$ increases from $0$ to $1/2$, $2\sqrt{t(1 - t)}$ increases strictly from $0$ to $1$, so $f''(t)$ crosses from negative to positive exactly once on $(0, 1/2)$. Since $f'(0^+) = +\infty$, $f'(1/2) = 0$, and $f''(1/2) = 4(\frac{1}{\ln 2} - 1) > 0$, $f'$ changes sign exactly once on $(0, 1/2)$ (from $+$ to $-$), proving $f(t) \ge 0$ on $[0, 1/2]$ and by symmetry on $[0, 1]$. Consequently, $(u + v)\,h\bigl(\frac{u}{u + v}\bigr) \le 2\sqrt{uv}$ for all $u, v \ge 0$.

**Step 3: Seven-line proof of $R_{\mathrm{sum}}^{\mathrm{GP}}(W_{\mathrm{sw}}(M)) \le \log_2\bigl(\frac{M + 1}{2}\bigr)$.**
For any $V_1, V_2 \in [M]$ with $V_1 - S - V_2$ and $S \sim \mathrm{Bern}(1/2)$, set $\alpha_y := P(V_1 = y \mid S = 0)$, $\tilde\alpha_y := P(V_1 = y \mid S = 1)$, $\beta_y := P(V_2 = y \mid S = 1)$, $\tilde\beta_y := P(V_2 = y \mid S = 0)$, so $P_Y(y) = \frac{1}{2}(\alpha_y + \beta_y)$. Whenever $V_1 \ne V_2$, $Y \in \{V_1, V_2\}$ uniquely identifies $S$, so $H(S \mid V_1, V_2, Y)$ receives contributions only from $V_1 = V_2 = y$, where $P(S = 0, V_1 = V_2 = y) = \frac{1}{2}\alpha_y \tilde\beta_y$ and $P(S = 1, V_1 = V_2 = y) = \frac{1}{2}\tilde\alpha_y \beta_y$. Applying Step 2 and AM-GM twice:
$$\begin{aligned}
H(S \mid V_1, V_2, Y) &\le \sum_{y=1}^M 2\sqrt{\left(\tfrac{1}{2}\alpha_y \tilde\beta_y\right)\left(\tfrac{1}{2}\tilde\alpha_y \beta_y\right)} = \sum_{y=1}^M \sqrt{\alpha_y \beta_y}\,\sqrt{\tilde\alpha_y \tilde\beta_y} \\
&\le \left(\max_{y \in [M]} \sqrt{\alpha_y \beta_y}\right) \sum_{y=1}^M \frac{\tilde\alpha_y + \tilde\beta_y}{2} \;\le\; \max_{y \in [M]} \frac{\alpha_y + \beta_y}{2} \;=\; \max_{y \in [M]} P_Y(y).
\end{aligned}$$
Let $p := \max_y P_Y(y) \in [1/M, 1]$. For fixed maximum entry $p$, $H(Y) \le h(p) + (1 - p)\log_2(M - 1)$ (concavity of entropy on the remaining $M - 1$ symbols). Dropping $-I(V_1; V_2) \le 0$ in Step 1 gives
$$R_{\mathrm{sum}}^{\mathrm{GP}}\bigl(W_{\mathrm{sw}}(M)\bigr) \;\le\; \max_{p \in [1/M, 1]} g_M(p), \qquad g_M(p) := h(p) + (1 - p)\log_2(M - 1) + p - 1.$$
Since $g_M$ is strictly concave and $g_M'(p) = \log_2\bigl(\frac{2(1 - p)}{p(M - 1)}\bigr)$ vanishes uniquely at $p^* = \frac{2}{M + 1} \in [1/M, 1]$, we obtain
$$\begin{aligned}
R_{\mathrm{sum}}^{\mathrm{GP}}\bigl(W_{\mathrm{sw}}(M)\bigr) \;\le\; g_M\!\left(\frac{2}{M + 1}\right)
&= \frac{2}{M + 1}\log_2\frac{M + 1}{2} + \frac{M - 1}{M + 1}\log_2(M + 1) + \frac{2}{M + 1} - 1 \\
&= \log_2(M + 1) - 1 \;=\; \log_2\!\left(\frac{M + 1}{2}\right).
\end{aligned}$$

**Step 4: Achievability of $\mathcal{R}_{\mathrm{CGP}}$ and Golden-Ratio rate $\log_2\phi$ at $M = 2$.**
For any DM-MAC $(P_S, W)$ and any joint law $p(s)\,p(u_0 \mid s)\,p(u_1, x_1 \mid u_0, s)\,p(u_2, x_2 \mid u_0, s)\,W(y \mid x_1, x_2, s)$, the common-auxiliary Gel'fand–Pinsker region $\mathcal{R}_{\mathrm{CGP}}$ consists of all $(R_1, R_2) \ge 0$ satisfying
$$\begin{aligned}
R_1 &\le I(U_1; Y \mid U_0, U_2) - I(U_1; S \mid U_0), \\
R_2 &\le I(U_2; Y \mid U_0, U_1) - I(U_2; S \mid U_0), \\
R_1 + R_2 &\le I(U_1, U_2; Y \mid U_0) - I(U_1; S \mid U_0) - I(U_2; S \mid U_0), \\
R_1 + R_2 &\le I(U_0, U_1, U_2; Y) - I(U_0; S) - I(U_1; S \mid U_0) - I(U_2; S \mid U_0).
\end{aligned}$$
*Achievability sketch (standard random binning):* Generate a shared codebook $\mathcal{C}_0 = \{u_0^n(m_0) : m_0 \in [1 : 2^{n R_0}]\}$ i.i.d. $\sim p(u_0)$ with $R_0 = I(U_0; S) + \delta$. For each $m_0$, independently generate conditional codebooks $\{u_1^n(m_1, l_1 \mid m_0)\}$ i.i.d. $\sim p(u_1 \mid u_0)$ (with bin rate $\tilde R_1 = I(U_1; S \mid U_0) + \delta$) and $\{u_2^n(m_2, l_2 \mid m_0)\}$ i.i.d. $\sim p(u_2 \mid u_0)$ (with bin rate $\tilde R_2 = I(U_2; S \mid U_0) + \delta$). Given $S^n$, both encoders deterministically choose the first index $m_0^*(S^n)$ with $(u_0^n(m_0^*), S^n) \in \mathcal{T}_\epsilon^{(n)}$ (covering lemma: succeeds w.p. $\to 1$). Given $(u_0^n(m_0^*), S^n)$ and $m_i$, encoder $i$ finds $l_i^*$ with $(u_i^n(m_i, l_i^* \mid m_0^*), u_0^n(m_0^*), S^n) \in \mathcal{T}_\epsilon^{(n)}$ and transmits $X_i^n \sim \prod_j p(x_{i,j} \mid u_{i,j}, u_{0,j}, s_j)$ (by the Markov lemma, $(U_0^n, U_1^n, U_2^n, S^n, X_1^n, X_2^n, Y^n)$ is jointly typical w.p. $\to 1$). Joint typicality decoding of $(m_0, (m_1, l_1), (m_2, l_2))$ against $Y^n$ has four error classes—(i) $m_0$ right, $(m_1, l_1)$ wrong; (ii) $m_0$ right, $(m_2, l_2)$ wrong; (iii) $m_0$ right, both wrong; (iv) $m_0$ wrong (all of $(u_0^n, u_1^n, u_2^n)$ independent of $Y^n$)—whose packing bounds eliminate $(R_0, \tilde R_1, \tilde R_2)$ to give precisely the four inequalities above.

Now evaluate $\mathcal{R}_{\mathrm{CGP}}$ on $W_{\mathrm{sw}}(2)$ at $q^* := \frac{5 - \sqrt{5}}{10}$, $p^* := \frac{q^*}{1 - q^*} = \frac{3 - \sqrt{5}}{2}$, $\phi := \frac{1 + \sqrt{5}}{2}$:
- Take $U_0 \sim \mathrm{Bern}(1/2)$ with $S = U_0 \oplus E$, $E \sim \mathrm{Bern}(q^*)$, so $I(U_0; S) = 1 - h(q^*)$.
- Given $U_0 = 0$: set $(U_2, X_2) = (0, 0)$ deterministically; draw $X_1 \sim \mathrm{Bern}(p^*)$ when $S = 0$ and $X_1 = 0$ when $S = 1$, and set $U_1 := Y = (1 - S) X_1$. Then $(U_1, X_1) \perp (U_2, X_2) \mid (U_0 = 0, S)$, $\mathbb{P}(Y = 1 \mid U_0 = 0) = (1 - q^*)p^* = q^*$, $I(U_2; Y \mid U_0 = 0, U_1) - I(U_2; S \mid U_0 = 0) = 0$, and
  $$I(U_1; Y \mid U_0 = 0, U_2) - I(U_1; S \mid U_0 = 0) = H(Y \mid U_0 = 0) - \bigl[H(Y \mid U_0 = 0) - H(Y \mid U_0 = 0, S)\bigr] = (1 - q^*) h(p^*).$$
- Given $U_0 = 1$: symmetrically, set $(U_1, X_1) = (1, 1)$ deterministically; draw $X_2 \sim \mathrm{Bern}(1 - p^*)$ when $S = 1$ and $X_2 = 1$ when $S = 0$, and set $U_2 := Y$. Then $\mathbb{P}(Y = 0 \mid U_0 = 1) = (1 - q^*)p^* = q^*$ and $I(U_2; Y \mid U_0 = 1, U_1) - I(U_2; S \mid U_0 = 1) = (1 - q^*) h(p^*)$.
- Averaging over $U_0 \sim \mathrm{Bern}(1/2)$: $Y \sim \mathrm{Bern}(1/2)$, so $I(U_0; Y) = 1 - h(q^*) = I(U_0; S)$! Hence the 4th inequality matches the 3rd, and the achieved rate pair is $R_1 = R_2 = \frac{1}{2}(1 - q^*) h(p^*)$ with sum-rate
  $$(1 - q^*) h\!\left(\frac{q^*}{1 - q^*}\right) = q^*\log_2\frac{1 - q^*}{q^*} + (1 - 2q^*)\log_2\frac{1 - q^*}{1 - 2q^*} = q^*(2\log_2\phi) + (1 - 2q^*)\log_2\phi = \log_2\phi,$$
  using $\frac{1 - q^*}{q^*} = \frac{5 + \sqrt{5}}{5 - \sqrt{5}} = \frac{3 + \sqrt{5}}{2} = \phi^2$ and $\frac{1 - q^*}{1 - 2q^*} = \frac{5 + \sqrt{5}}{2\sqrt{5}} = \phi$. Since $\phi = \frac{1 + \sqrt{5}}{2} > \frac{3}{2}$, we get $\log_2\phi > \log_2(3/2) \ge R_{\mathrm{sum}}^{\mathrm{GP}}(W_{\mathrm{sw}}(2))$.

**Step 5: Strict separation for $M = 3$ and all $M \ge 4$.**
- *Zero-error 2-phase cooperative state forwarding (all $M \ge 2$):* Partition blocklength $n$ into Phase 1 of length $k = \lceil \frac{n}{\log_2 M + 1} \rceil$ and Phase 2 of length $n - k$. In Phase 1, both encoders cooperatively send $X_{1i} = X_{2i} \in [M]$ encoding $S_{k+1}^n \in \{0, 1\}^{n - k}$ noiselessly ($M^k \ge 2^{n - k}$ since $k \log_2 M \ge n - k$); since $X_{1i} = X_{2i}$, $Y_i = X_{1i}$ regardless of $S_i$, so the decoder recovers $S_{k+1}^n$ with zero error. In Phase 2, knowing $S_{k+1}^n$, Encoder 1 sends $M$-ary symbols on $\{i > k : S_i = 0\}$ and Encoder 2 sends $M$-ary symbols on $\{i > k : S_i = 1\}$, achieving sum-rate $\frac{n - k}{n}\log_2 M \to \frac{(\log_2 M)^2}{\log_2 M + 1} = \log_2 M - 1 + \frac{1}{\log_2 M + 1}$.
  - At $M = 4$: $\frac{(\log_2 4)^2}{\log_2 4 + 1} = \frac{4}{3} > \log_2\bigl(\frac{5}{2}\bigr)$, equivalent to $2^4 = 16 > \frac{125}{8} \iff 128 > 125$.
  - For all $M \ge 5$: $\log_2(1 + \frac{1}{M}) < \frac{1}{M \ln 2} < \frac{1}{\log_2 M + 1}$, because $\psi(x) := x \ln 2 - \log_2 x - 1$ satisfies $\psi(5) = 5\ln 2 - \log_2 5 - 1 > 0.1438 > 0$ and $\psi'(x) = \ln 2 - \frac{1}{x \ln 2} > 0$ for all $x \ge 3$.
- *Partial state forwarding + single-user GP ($M = 3$):* Instead of sending $S_{k+1}^n$ losslessly in Phase 1, both encoders cooperatively send a Hamming-distortion-$q$ rate-distortion description $U_0^{n-k}$ of $S_{k+1}^n$ (rate $1 - h(q) + \delta$ bits per Phase-2 symbol), requiring $\alpha \log_2 M = (1 - \alpha)(1 - h(q))$, i.e., $1 - \alpha = \frac{\log_2 M}{\log_2 M + 1 - h(q)}$. In Phase 2, conditioned on $U_{0, i} = 0$ (where $\mathbb{P}(S_i = 0) = 1 - q$), Encoder 2 sets $X_{2i} = 0$ and Encoder 1 uses single-user Gel'fand–Pinsker coding on the deterministic channel $Y = X_1$ (if $S = 0$), $Y = 0$ (if $S = 1$) to achieve $(1 - q)\log_2 M$ bits; symmetrically when $U_{0, i} = 1$. Total sum-rate:
  $$R_{\mathrm{PSF}}(M, q) = \frac{(1 - q)(\log_2 M)^2}{\log_2 M + 1 - h(q)}.$$
  At $M = 3$, $q = 1/5$, `certify_switch_mac.py` certifies $R_{\mathrm{PSF}}(3, 1/5) \ge 1.0787159360 > 1 = \log_2(4/2) \ge R_{\mathrm{sum}}^{\mathrm{GP}}(W_{\mathrm{sw}}(3))$. $\square$

## Verification

Both independent 115-bit outward-rounded `mpmath.iv` (`dps = 35`) certification scripts under `attempts/mac-noncausal-common-state/code/wave3-nit/` were executed from scratch and passed all assertions:

1. **Claim 2 (`C_out^CPM` on $W_{3/10}$):**
   ```bash
   .venv/bin/python attempts/mac-noncausal-common-state/code/wave3-nit/certify_cpm_outer_bound.py
   ```
   Output (33.78s, 0 errors):
   - `C_coop(W_{3/10}) = 1`
   - `C_dec-CSI(W_{3/10}) >= 0.59140167617` (witnessed at `p1 = p2 = 683/1000`)
   - `T_1 <= 0.00427104657657` (2,692 1D boxes across all 9 vertex pairs)
   - `T_2 <= 0.5487028246` (87,029 2D boxes on `[0, 1]^2`)
   - `C_out^CPM(W_{3/10}) <= 0.552973871177`
   - `CERTIFIED STRICT GAP: min(C_coop, C_dec-CSI) - C_out^CPM >= 0.0384278049931 bits`

2. **Claims 3 & 4 (Fiber-Intersection Converse & GP suboptimality on $W_{\mathrm{sw}}(M)$):**
   ```bash
   .venv/bin/python attempts/mac-noncausal-common-state/code/wave3-nit/certify_switch_mac.py
   ```
   Output (< 2s, 0 errors):
   - Certified $R^*(M)$ intervals: $R^*(2) \in [0.9491185204, 0.9491185204]$ (gap $\ge 0.05088148$ bits below $1$), $R^*(3) \in [1.510608681, 1.510608681]$, $R^*(4) \in [1.911284980, 1.911284980]$, $R^*(1024) \in [9.803242709, 9.803242709]$ (gap $\ge 0.196757$ bits below $10$).
   - Certified $M = 2$ Golden-Ratio CGP check: $|I(U_0; S) - I(U_0; Y)| \le 9.78 \times 10^{-36}$, $R_{\mathrm{CGP}}(W_{\mathrm{sw}}(2)) \ge \log_2\phi \in [0.694241913631, 0.694241913631]$, $R_{\mathrm{GP}}(W_{\mathrm{sw}}(2)) \le \log_2(3/2) \in [0.584962500721, 0.584962500721]$, gap $\ge 0.109279412909$ bits.
   - Certified $M = 3$ separation: $R_{\mathrm{PSF}}(3, 1/5) \ge 1.07871593603 > 1 \ge R_{\mathrm{GP}}(W_{\mathrm{sw}}(3))$.
   - Certified $M = 4$ and $M \ge 5$ separation: $4/3 - \log_2(5/2) \ge 0.01140523845$ bits; $5\ln 2 = 3.465735903 > 3.321928095 = \log_2 5 + 1$.

## Dead ends

1. **Cost-free binary dirty XOR MAC $Y = X_1 \oplus X_2 \oplus S$:** Unlike the Philosof–Zamir (2009) doubly-dirty MAC (which has *independent* states $S_1 \perp S_2$ and Hamming-weight input costs), when *both* encoders observe the *same* state $S$ without input cost constraints, Encoder 1 simply sets $X_1 = \tilde X_1 \oplus S$, completely eliminating $S$ with zero penalty.
2. **Applying $C_{\mathrm{out}}^{\mathrm{CPM}}$ to deterministic channels (binary adder MAC $Y = X_1 + X_2 + S$ and $W_{\mathrm{sw}}(M)$):** On any deterministic channel $Y = f(X_1, X_2, S)$, choosing $U = Y$ gives $I(U; Y) - I(U; S) = H(Y \mid S) = I(X_1, X_2; Y \mid S)$, so $C_{\mathrm{out}}^{\mathrm{CPM}}(P_S, W) = C_{\mathrm{dec-CSI}}(P_S, W)$ identically. Thus $C_{\mathrm{out}}^{\mathrm{CPM}}$ strictly improves on $\min(C_{\mathrm{coop}}, C_{\mathrm{dec-CSI}})$ only on *noisy* channels (such as $W_{3/10}$), whereas deterministic channels require a genuinely multi-letter argument such as our Fiber-Intersection Converse (Claim 3).
3. **$k$-way fiber intersection ($k \ge 3$) on $W_{\mathrm{sw}}(M)$:** Generalizing Step 4 of Claim 3 to $k$-tuples of messages gives $2^{-k\Delta n} \le \frac{1}{|\mathcal{Y}_0|^k}\sum_{y_1, \dots, y_k \in \mathcal{Y}_0} 2^{-D_k(y_1, \dots, y_k)}$, where $D_k$ counts coordinates not all equal. While heuristically $k = 3$ or $k = 4$ could tighten the constant $\frac{1}{2}$ in $2\Delta \ge \rho_M(\max(R_1, R_2))$, the extremal set $\mathcal{Y}_0 \subseteq [M]^n$ maximizing $\sum 2^{-D_k}$ for $k \ge 3$ is no longer determined by a 1-line distance-to-center split (subcubes vs. Hamming balls compete nontrivially for $k \ge 3$), leaving a $k$-way isoperimetric obstruction.
4. **Small-blocklength lifted-MAC strategies $W^{(2)}$ on the binary adder MAC $Y = X_1 + X_2 + S$:** Direct Blahut–Arimoto optimization of $\frac{1}{2} C_{\mathrm{sum}}^{\mathrm{MAC}}(W^{(2)})$ over all $256 \times 256$ pairs of 2-letter strategies achieved only $1.321923 \approx \log_2(5/2)$ (matching 1-letter Shannon strategies), falling strictly below single-letter independent GP ($1.388086$), showing $k = 2$ is too short to realize Gel'fand–Pinsker binning.
5. **Structured linear coset codes beating $\mathcal{R}_{\mathrm{BM-GP}}$ on cost-free common-state DM-MACs:** Every linear state-cancellation / coset-alignment construction we tested under a *common* noncausal state without input cost constraints could be emulated or beaten by common-auxiliary GP ($\mathcal{R}_{\mathrm{CGP}}$) or block-Markov cooperative state forwarding ($\mathcal{R}_{\mathrm{BM-GP}}$). Whether algebraic coset codes strictly enlarge $\mathcal{R}_{\mathrm{BM-GP}}$ for any cost-free common-state DM-MAC remains open.

## References

- Prior catalog / attempt files consulted: `problems/mac-noncausal-common-state.md`, `lean/InfoTheory/Problems/MacNoncausalCommonState.lean`, `attempts/correlated-sources-over-mac/2026-11-26-claude-opus-5-5-lower-semicomputability.md`.
- S. I. Gel'fand and M. S. Pinsker, "Coding for channel with random parameters," *Problems of Control and Information Theory*, vol. 9, no. 1, pp. 19–31, 1980.
- Y.-H. Kim, A. Sutivong, and S. Sigurjónsson, "Multiple user writing on dirty paper," in *Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, p. 534, 2004.
- Y. Cemal and Y. Steinberg, "The multiple-access channel with partial state information at the encoders," *IEEE Trans. Inf. Theory*, vol. 51, no. 11, pp. 3992–4003, 2005.
- S. A. Jafar, "Capacity with causal and noncausal side information: A unified view," *IEEE Trans. Inf. Theory*, vol. 52, no. 12, pp. 5468–5474, 2006.
- A. Somekh-Baruch, S. Shamai (Shitz), and S. Verdú, "Cooperative multiple-access encoding with states available at one transmitter," *IEEE Trans. Inf. Theory*, vol. 54, no. 10, pp. 4448–4469, 2008.
- T. Philosof and R. Zamir, "On the loss of single-letter characterization: The dirty multiple access channel," *IEEE Trans. Inf. Theory*, vol. 55, no. 6, pp. 2442–2454, 2009.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1, 2010, Lecture 7, p. 7–50; and *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 7.
- A. Zaidi, P. Piantanida, and S. Shamai (Shitz), "Capacity region of cooperative multiple-access channel with states," in *Proc. IEEE ISIT*, 2011.
- A. Lapidoth and Y. Steinberg, "The multiple-access channel with causal side information: Common state," *IEEE Trans. Inf. Theory*, vol. 59, no. 1, pp. 32–50, 2013.
- M. Li, O. Simeone, and A. Yener, "Multiple access channels with states causally known at transmitters," *IEEE Trans. Inf. Theory*, vol. 59, no. 3, pp. 1394–1404, 2013.
- A. Padakandla and S. S. Pradhan, "Achievable rate region based on coset codes for multiple access channel with states," arXiv:1301.5655, 2013; and *IEEE Trans. Inf. Theory*, 2016.
