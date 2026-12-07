---
problem: distributed-hypothesis-testing-exponent
date: 2026-12-06
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

We develop a self-contained, general-alphabet theory of the **zero-rate error-exponent slope** (exponent per bit) $s^*(P, Q) := \lim_{R \to 0^+} (E^*(R, P, Q) - E^*(0^+, P, Q))/R$ for two-terminal distributed hypothesis testing, generalizing the testing-against-independence contraction coefficient $\eta_{\mathrm{KL}}(P_X, P_{Y|X})$ of Ahlswede–Csiszár (1986) and Anantharam–Gohari–Kamath–Nair (2013) to arbitrary full-support pairs $(P_{XY}, Q_{XY})$ on finite alphabets $\mathcal{X} \times \mathcal{Y}$. Using an elementary 12-line sequential coupling proof of the conditional-rate Han converse $E^*(R, P, Q) \le E_{\mathrm{cond}}(R, P, Q)$ and a second-order Donsker–Varadhan expansion, we obtain exact single-posterior characterizations of the Han and conditional-rate slopes, exact SHA slope and spectral operator lower bounds (showing $s^*(P, Q) > 0 \iff E^*(0^+, P, Q) < D(P\|Q)$), unconditional exact initial slopes for three general-alphabet classes (including $k \times 2$ mixture-degraded nulls where finite-rate SHA auxiliaries with $|\mathcal{U}| \ge 3$ fail to match $E_0$), exact closed-form hyperbolic DSBS slopes ($\tanh^2(\theta_P - \theta_Q)$ in Case (i) and $\sinh^2(\theta_Q - \theta_P)$ in Case (ii), unconditionally), and exact tensorization of $E_{\mathrm{cond}}, s_{\mathrm{cond}}, \sigma_{\mathrm{cond}}$ across arbitrary non-commuting product sources contrasted with strict non-tensorization of Han's initial slope $s_{\mathrm{Han}}$.

## Approach

### Obstruction to resolving the frozen binary Lean statement directly

As audited in `2026-11-28-claude-opus-5-5-binary-claim-survey.md`, `2026-11-28-claude-opus-5-5-second-opinion.md`, and `2026-12-03-codex-attack-dht.md`, the frozen Lean statement `InfoTheory.Problems.DistributedHypothesisTestingExponent.Statement` (binary full-support equality $E^* = E_{\mathrm{SHA}}$) is claimed resolved in the unrefereed preprint Wen–Gohari–Wigger (arXiv:2608.23465v3, Theorem 4.1). A kernel-verified Lean 4 proof of `Statement` requires formalizing full Shimokawa–Han–Amari (1994) random-binning achievability (covering, Markov lemma, joint typicality Sanov error-exponent analysis for both $E_0$ and $E_1$, and subblock time-sharing) together with the full multi-letter converse machinery (type-revealing reduction, excess-rate converse, two-telescope converse, auxiliary-receiver factorization, and marginal-projection geometry) — several thousand lines of new Lean infrastructure beyond a single bounded attempt.

### Tractable general-alphabet research target

The general problem asks for single-letter structure of $E^*(R, P, Q)$ on arbitrary finite alphabets $\mathcal{X} \times \mathcal{Y}$, where $E_{\mathrm{SHA}}$ is known to be strictly suboptimal (Watanabe 2022; Kochman–Wang 2023). While `2026-12-03-codex-attack-dht.md` characterized the high-rate saturation endpoint $R \uparrow R_c$ ($E^* \uparrow D(P\|Q)$), the dual **zero-rate endpoint** $R \downarrow 0^+$ ($E^* \downarrow E^*(0^+, P, Q) = \Delta(P, Q)$) remained uncharacterized for general $(P, Q)$.

Throughout, let $P, Q$ be strictly positive probability distributions on finite alphabets $\mathcal{X} \times \mathcal{Y}$ ($|\mathcal{X}|, |\mathcal{Y}| \ge 2$), with base-2 logarithms unless otherwise noted. Let $Q^\circ$ be the unique I-projection of $Q$ onto the linear family $\mathcal{L}(P_X, P_Y) := \{A_{XY} : A_X = P_X,\, A_Y = P_Y\}$, and $\Delta := D(Q^\circ \| Q) = E^*(0^+, P, Q)$. For any posterior $r \in \Delta(\mathcal{X})$, define
$$
r_Y^{(P)} := r P_{Y|X}, \qquad r_Y^{(Q^\circ)} := r Q^\circ_{Y|X},
$$
$$
I_X(r) := D(r \| P_X), \qquad I_Y(r) := D(r_Y^{(P)} \| P_Y), \qquad I_{X|Y}(r) := I_X(r) - I_Y(r) = D(r_{X|Y} \| P_{X|Y} \mid r_Y^{(P)}),
$$
$$
g(r) := \min_{\substack{\pi_X = r,\, \pi_Y = r_Y^{(P)}}} D(\pi \| r Q^\circ_{Y|X}), \qquad
h(r) := \min_{\substack{\pi_X = r \\ D(\pi_Y \| P_Y) \le D(r_Y^{(P)} \| P_Y)}} D(\pi \| r Q^\circ_{Y|X}).
$$
For any finite auxiliary $U$ with Markov chain $U - X - Y$ under $P$, let
$$
\tilde{E}_0(U) := E_0(U) - \Delta = \mathbb{E}_U[g(P_{X|U})], \qquad
F(U) := \min_{\substack{\tilde{P}_{UX} = P_{UX},\, \tilde{P}_Y = P_Y \\ I_{\tilde{P}}(U; Y) \le I_P(U; Y)}} D(\tilde{P}_{UXY} \| P_{U|X} Q^\circ_{XY}).
$$
We also let $K_P, K_{Q^\circ} : L^2_0(P_X) \to L^2_0(P_Y)$ denote the conditional expectation operators $(K_P f)(y) = \mathbb{E}_P[f(X) \mid Y=y]$ and $(K_{Q^\circ} f)(y) = \mathbb{E}_{Q^\circ}[f(X) \mid Y=y]$ on mean-zero functions.

## Claims

1. **[proved]** *(Self-contained universal converse, existence/finiteness of $s^*(P, Q)$, and single-posterior slope bounds.)*
   For every strictly positive pair $(P, Q)$ on arbitrary finite alphabets $\mathcal{X} \times \mathcal{Y}$:
   - For all $R > 0$, $E^*(R, P, Q) = \Delta(P, Q) + E^*(R, P, Q^\circ) \le \Delta(P, Q) + E_{\mathrm{cond}}(R, P, Q^\circ)$, where $E_{\mathrm{cond}}(R, P, Q^\circ) := \sup_{U - X - Y,\, I_P(U; X|Y) \le R} \tilde{E}_0(U)$.
   - $E^*(R, P, Q)$ is concave and nondecreasing on $(0, \infty)$ with $\lim_{R \to 0^+} E^*(R, P, Q) = \Delta(P, Q)$, so the zero-rate slope $s^*(P, Q) := \lim_{R \to 0^+} \frac{E^*(R, P, Q) - \Delta(P, Q)}{R} = \sup_{R > 0} \frac{E^*(R, P, Q) - \Delta(P, Q)}{R}$ exists and is finite.
   - The zero-rate slopes of Han's inner bound, the conditional-rate Han upper bound, and the concavified SHA inner bound satisfy
     $$
     s_{\mathrm{Han}}(P, Q) = \sup_{r \in \Delta(\mathcal{X}) \setminus \{P_X\}} \frac{g(r)}{I_X(r)}, \qquad
     s_{\mathrm{cond}}(P, Q) = \sup_{r \in \Delta(\mathcal{X}) \setminus \{P_X\}} \frac{g(r)}{I_{X|Y}(r)},
     $$
     $$
     s_{\mathrm{SHA}}(P, Q) = \sup_{\substack{U - X - Y \\ I_P(U; X|Y) > 0}} \max\left\{\, \frac{\tilde{E}_0(U)}{I_P(U; X)},\;\; \frac{F(U)}{I_P(U; X|Y)},\;\; \frac{\tilde{E}_0(U)}{I_P(U; X|Y) + \tilde{E}_0(U) - F(U)} \,\right\}.
     $$
     Restricting to rare-posterior binary auxiliaries gives the computable single-posterior lower bound
     $$
     s_{\mathrm{SHA}}^{\mathrm{rare}}(P, Q) := \sup_{r \in \Delta(\mathcal{X}) \setminus \{P_X\}} \max\left\{\, \frac{g(r)}{I_X(r)},\;\; \frac{h(r)}{I_{X|Y}(r)},\;\; \frac{g(r)}{I_{X|Y}(r) + g(r) - h(r)} \,\right\} \ge \max\left\{\, s_{\mathrm{Han}}(P, Q),\;\; \frac{s_{\mathrm{cond}}(P, Q)}{1 + s_{\mathrm{cond}}(P, Q)} \,\right\}.
     $$
   - Universally,
     $$
     s_{\mathrm{Han}}(P, Q) \le s_{\mathrm{SHA}}^{\mathrm{rare}}(P, Q) \le s_{\mathrm{SHA}}(P, Q) \le s^*(P, Q) \le s_{\mathrm{cond}}(P, Q) \le \frac{1}{1 - \eta_{\mathrm{KL}}(P_X, P_{Y|X})}\, s_{\mathrm{Han}}(P, Q) < \infty,
     $$
     where $\eta_{\mathrm{KL}}(P_X, P_{Y|X}) = \sup_{r \neq P_X} I_Y(r)/I_X(r) < 1$.

2. **[proved]** *(Second-order spectral expansion and strict-positivity dichotomy.)*
   For any $f \in L^2_0(P_X)$ and $r_\epsilon(x) := P_X(x)(1 + \epsilon f(x))$, as $\epsilon \to 0$,
   $$
   g(r_\epsilon) = \frac{\epsilon^2}{2 \ln 2} \left\langle (K_P - K_{Q^\circ}) f,\; (I - K_{Q^\circ} K_{Q^\circ}^*)^{-1} (K_P - K_{Q^\circ}) f \right\rangle_{L^2(P_Y)} + O(\epsilon^3).
   $$
   Consequently, defining the spectral operator-norm squares
   $$
   \sigma_{\mathrm{Han}}(P, Q) := \left\| (I - K_{Q^\circ} K_{Q^\circ}^*)^{-1/2} (K_P - K_{Q^\circ}) \right\|_{L^2_0(P_X) \to L^2_0(P_Y)}^2,
   $$
   $$
   \sigma_{\mathrm{cond}}(P, Q) := \left\| (I - K_{Q^\circ} K_{Q^\circ}^*)^{-1/2} (K_P - K_{Q^\circ}) (I - K_P^* K_P)^{-1/2} \right\|_{L^2_0(P_X) \to L^2_0(P_Y)}^2,
   $$
   we have $\sigma_{\mathrm{Han}}(P, Q) \le s_{\mathrm{Han}}(P, Q) \le s^*(P, Q)$, $\frac{\sigma_{\mathrm{cond}}(P, Q)}{1 + \sigma_{\mathrm{cond}}(P, Q)} \le s_{\mathrm{SHA}}^{\mathrm{rare}}(P, Q) \le s^*(P, Q)$, and $\sigma_{\mathrm{cond}}(P, Q) \le s_{\mathrm{cond}}(P, Q)$. For $Q = P_X \times P_Y$, $\sigma_{\mathrm{Han}} = \|K_P\|^2 = \rho_m^2(X; Y)$ recovers the maximal correlation squared. Moreover, the following are equivalent: (a) $s^*(P, Q) > 0$, (b) $\sigma_{\mathrm{Han}}(P, Q) > 0$, (c) $P \neq Q^\circ$, (d) $E^*(0^+, P, Q) < D(P \| Q)$. In particular, whenever positive rate helps at all, the rate–exponent curve leaves $R = 0$ with strictly positive finite slope, and unlike testing against independence ($s^* \le 1$), $s^*(P, Q)$ is unbounded over full-support pairs.

3. **[proved]** *(Unconditional exact zero-rate slopes for three broad general-alphabet classes.)*
   For strictly positive $(P, Q)$ on finite alphabets $\mathcal{X} \times \mathcal{Y}$:
   - *(Class A — testing against dependence, $P = P_X \times P_Y$, arbitrary $\mathcal{X}, \mathcal{Y}$):* $s^*(P, Q) = s_{\mathrm{Han}}(P, Q) = s_{\mathrm{cond}}(P, Q) = \sup_{r \neq P_X} g(r)/I_X(r)$.
   - *(Class B — reversible contraction / copy-lemma class, arbitrary $\mathcal{X}, \mathcal{Y}$):* If $Q^\circ_{Y|X} = P_{Y|X} P_{Z|Y} P_{Y|Z}$ for some finite auxiliary $Z$ with joint law $(Y, Z)$ having $Y$-marginal $P_Y$ (which includes all testing-against-independence pairs and all full-support binary Case (i) pairs where $\ell_Q$ lies between $0$ and $\ell_P$), then unconditionally
     $$
     s^*(P, Q) = \frac{s_{\mathrm{cond}}(P, Q)}{1 + s_{\mathrm{cond}}(P, Q)} = \sup_{r \neq P_X} \frac{g(r)}{I_{X|Y}(r) + g(r)} \in [0, 1).
     $$
   - *(Class C — arbitrary finite $\mathcal{X}$, binary $\mathcal{Y} = \{0, 1\}$, mixture-degraded null $P_{Y|X} = (1 - \lambda) P_Y + \lambda Q^\circ_{Y|X}$ with $\lambda \in [0, 1]$):* For every $r \in \Delta(\mathcal{X})$, $h(r) = g(r)$, and unconditionally
     $$
     s^*(P, Q) = s_{\mathrm{SHA}}(P, Q) = s_{\mathrm{cond}}(P, Q) = \sup_{r \neq P_X} \frac{g(r)}{I_{X|Y}(r)}.
     $$
     In particular, for $|\mathcal{X}| = |\mathcal{Y}| = 2$, Class C covers every full-support binary Case (ii) pair ($\ell_P$ between $0$ and $\ell_Q$) unconditionally without invoking Wen–Gohari–Wigger Theorem 4.1. For $|\mathcal{X}| \ge 3$, exactness at $R \to 0^+$ holds even though finite-rate auxiliaries with $|\mathcal{U}| \ge 3$ can exhibit strict gaps $F(U) < \tilde{E}_0(U)$ (demonstrated explicitly on a $3 \times 2$ example).

4. **[proved]** *(Exact tensorization of $E_{\mathrm{cond}}, s_{\mathrm{cond}}, \sigma_{\mathrm{cond}}$ versus strict non-tensorization of $s_{\mathrm{Han}}, \sigma_{\mathrm{Han}}$.)*
   Let $(P_1, Q_1), \dots, (P_m, Q_m)$ be strictly positive pairs on arbitrary finite alphabets and set $P = \bigotimes_{i=1}^m P_i$, $Q = \bigotimes_{i=1}^m Q_i$.
   - For every $R > 0$,
     $$
     E_{\mathrm{cond}}(R, P, Q) = \sup_{\substack{R_1, \dots, R_m \ge 0 \\ \sum_{i=1}^m R_i = R}} \sum_{i=1}^m E_{\mathrm{cond}}(R_i, P_i, Q_i),
     $$
     and consequently both the single-posterior upper bound and the non-commuting operator norm tensorize identically:
     $$
     s_{\mathrm{cond}}(P, Q) = \max_{1 \le i \le m} s_{\mathrm{cond}}(P_i, Q_i), \qquad
     \sigma_{\mathrm{cond}}(P, Q) = \max_{1 \le i \le m} \sigma_{\mathrm{cond}}(P_i, Q_i).
     $$
   - Therefore, whenever every factor satisfies $s^*(P_i, Q_i) = s_{\mathrm{cond}}(P_i, Q_i)$ (for example, any product of Class A and Class C sources on arbitrary alphabets), the operational zero-rate slope tensorizes exactly: $s^*(P, Q) = \max_{1 \le i \le m} s_{\mathrm{cond}}(P_i, Q_i)$. Likewise, whenever every factor satisfies $E^*(R, P_i, Q_i) = E_{\mathrm{cond}}(R, P_i, Q_i)$ for all $R > 0$, the entire operational rate–exponent curve equals the sup-convolution $\sup_{\sum R_i = R} \sum_i E^*(R_i, P_i, Q_i)$.
   - By contrast, Han's single-letter zero-rate slope fails to tensorize even on i.i.d. powers $(P^{\otimes k}, Q^{\otimes k})$: for any doubly symmetric binary source (DSBS) with $0 < \rho_P < \rho_Q < 1$ and $\rho_P(\rho_P + 2 \rho_Q) > 1$ (e.g., $\rho_P = 0.7, \rho_Q = 0.8$),
     $$
     s_{\mathrm{Han}}(P, Q) = \frac{(\rho_P - \rho_Q)^2}{1 - \rho_Q^2} < \frac{(\rho_P^2 - \rho_Q^2)^2}{1 - \rho_Q^4} \le \sigma_{\mathrm{Han}}(P^{\otimes 2}, Q^{\otimes 2}) \le s_{\mathrm{Han}}(P^{\otimes 2}, Q^{\otimes 2}),
     $$
     giving an elementary proof that single-letter Han coding is strictly suboptimal at $R \to 0^+$.

5. **[proved]** *(Complete closed-form hyperbolic DSBS zero-rate slope theorem.)*
   Let $(P, Q)$ be a DSBS with correlations $p = \rho_P, q = \rho_Q \in (-1, 1)$ ($p \neq q$) and hyperbolic rapidities $\theta_P := \operatorname{arctanh}(p)$, $\theta_Q := \operatorname{arctanh}(q)$.
   - Unconditionally for all $p, q \in (-1, 1)$,
     $$
     s_{\mathrm{cond}}(P, Q) = \frac{(p - q)^2}{(1 - p^2)(1 - q^2)} = \sinh^2(\theta_P - \theta_Q),
     $$
     and whenever $pq \le 0$ or $|p| \le |q|$ (covering Case (ii), Case (iii), testing against independence $q = 0$, and testing against dependence $p = 0$),
     $$
     s_{\mathrm{Han}}(P, Q) = \frac{(p - q)^2}{1 - q^2} = \frac{\sinh^2(\theta_P - \theta_Q)}{\cosh^2 \theta_P}.
     $$
     (By contrast, in Case (i) with $0 < |q| < |p|$, $s_{\mathrm{Han}}(P, Q)$ can strictly exceed $\sigma_{\mathrm{Han}}(P, Q)$: at $(p, q) = (0.9, 0.2)$, $\sigma_{\mathrm{Han}} = 49/96 \approx 0.510417 < 0.511387 \le s_{\mathrm{Han}}(P, Q)$.)
   - Unconditionally (without relying on Wen–Gohari–Wigger Theorem 4.1), the exact operational zero-rate slope is
     $$
     s^*(P, Q) = \begin{cases}
       \left(\dfrac{p - q}{1 - p q}\right)^2 = \tanh^2(\theta_P - \theta_Q) \in (0, 1), & \text{Case (i): } pq \ge 0,\; |q| < |p|, \\[10pt]
       \dfrac{(p - q)^2}{(1 - p^2)(1 - q^2)} = \sinh^2(\theta_Q - \theta_P) \in (0, \infty), & \text{Case (ii): } pq \ge 0,\; |p| < |q|.
     \end{cases}
     $$
     In particular, in Case (ii), $s^*(P, Q) > 1$ (one bit of communication buys strictly more than one bit of error exponent) if and only if $|\theta_Q - \theta_P| > \operatorname{arcsinh}(1) = \ln(1 + \sqrt{2})$.
   - In Case (iii) ($pq < 0$), unconditionally $\frac{(p - q)^2}{1 - q^2} \le s^*(P, Q) \le \frac{(p - q)^2}{(1 - p^2)(1 - q^2)}$; conditional on Wen–Gohari–Wigger (arXiv:2608.23465v3, Theorem 4.1(iii)), $s^*(P, Q) = \frac{(p - q)^2}{1 - q^2} = \frac{\sinh^2(\theta_P - \theta_Q)}{\cosh^2 \theta_P}$.

## Details

### 1. Proof of Claim 1

**Step 1a (Marginal-projection reduction).**
Because $P, Q > 0$, the I-projection $Q^\circ$ of $Q$ onto $\mathcal{L}(P_X, P_Y)$ is strictly positive and has exponential-family (Sinkhorn) form
$$
Q^\circ(x, y) = Q(x, y)\, 2^{\alpha(x) + \beta(y)}
$$
for finite potentials $\alpha : \mathcal{X} \to \mathbb{R}$, $\beta : \mathcal{Y} \to \mathbb{R}$, with $\Delta = D(Q^\circ \| Q) = \mathbb{E}_{P_X}[\alpha(X)] + \mathbb{E}_{P_Y}[\beta(Y)]$. For any joint distribution $\tilde{P}_{UXY}$ with $\tilde{P}_X = P_X$ and $\tilde{P}_Y = P_Y$,
$$
D(\tilde{P}_{UXY} \| P_{U|X} Q_{XY}) - D(\tilde{P}_{UXY} \| P_{U|X} Q^\circ_{XY})
= \sum_{u, x, y} \tilde{P}(u, x, y)(\alpha(x) + \beta(y)) = \Delta.
$$
Thus $E_0(U)$ and $E_1(U, R)$ both shift by $+\Delta$ when $Q^\circ$ is replaced by $Q$. Operationally, define the local marginal typicality events $G_X := \{x^n : |\frac{1}{n}\sum_{i=1}^n \alpha(x_i) - \mathbb{E}_{P_X}[\alpha]| \le \eta\}$ and $G_Y := \{y^n : |\frac{1}{n}\sum_{i=1}^n \beta(y_i) - \mathbb{E}_{P_Y}[\beta]| \le \eta\}$. By the law of large numbers, $P^{\otimes n}(G_X \cap G_Y) \to 1$. On $G_X \cap G_Y$, pointwise
$$
2^{-n(\Delta + 2\eta)} (Q^\circ)^{\otimes n}(x^n, y^n) \le Q^{\otimes n}(x^n, y^n) \le 2^{-n(\Delta - 2\eta)} (Q^\circ)^{\otimes n}(x^n, y^n).
$$
Intersecting any $(P, Q)$-test with $G_X \cap G_Y$ (at cost of 1 encoder bit for $\mathbf{1}_{G_X}$ and $o(1)$ type-I error) yields a $(P, Q^\circ)$-test with rate $R + 1/n$ and type-II probability at most $2^{n(\Delta + 2\eta)} Q^{\otimes n}(\mathcal{A}_n)$; conversely, intersecting any $(P, Q^\circ)$-test with $G_X \cap G_Y$ gives a $(P, Q)$-test with type-II probability at most $2^{-n(\Delta - 2\eta)} (Q^\circ)^{\otimes n}(\mathcal{A}_n)$. Standard subblock time-sharing shows $E^*(R, P, Q^\circ)$ is concave and bounded by $D(P \| Q^\circ) < \infty$ on $(0, \infty)$, hence continuous on $(0, \infty)$. Sending $n \to \infty$ and $\eta \downarrow 0$ yields $E^*(R, P, Q) = \Delta + E^*(R, P, Q^\circ)$ for all $R > 0$.

**Step 1b (Self-contained 12-line proof of $E^*(R, P, Q^\circ) \le E_{\mathrm{cond}}(R, P, Q^\circ)$).**
Fix any blocklength $n$, encoder $M = f_n(X^n) \in \{1, \dots, M_n\}$ with $M_n \le \max(1, \lfloor 2^{nR} \rfloor)$, and acceptance region $\mathcal{A}_n$ with type-I error $\alpha_n \le \varepsilon < 1/2$ and type-II error $\beta_n$ under $Q^\circ$. By the data processing inequality for KL divergence applied to the binary indicator $\mathbf{1}_{\mathcal{A}_n}$,
$$
D(P_{M Y^n} \| Q^\circ_{M Y^n}) \ge (1 - \alpha_n)\log_2\frac{1 - \alpha_n}{\beta_n} + \alpha_n \log_2\frac{\alpha_n}{1 - \beta_n} \ge (1 - \varepsilon)\log_2\frac{1}{\beta_n} - 1,
$$
so $-\frac{1}{n}\log_2 \beta_n \le \frac{1}{1 - \varepsilon}\bigl(\frac{1}{n} D(P_{M Y^n} \| Q^\circ_{M Y^n}) + \frac{1}{n}\bigr)$. Now set $U_i := (M, Y^{i-1}, X_{i+1}^n)$ for $i = 1, \dots, n$. Because $(X^n, Y^n)$ is i.i.d. and $M = f_n(X^n)$, the Markov chain $U_i - X_i - Y_i$ holds under both $P$ and $Q^\circ$. For each $i$, let $\pi^{(i)}_{X_i Y_i | U_i}$ attain $\tilde{E}_0(U_i)$, so $\pi^{(i)}_{X_i | U_i} = P_{X_i | U_i}$ and $\pi^{(i)}_{Y_i | U_i} = P_{Y_i | U_i}$, and define the joint law
$$
A(m, x^n, y^n) := P_{M X^n}(m, x^n) \prod_{i=1}^n \pi^{(i)}(y_i \mid m, y^{i-1}, x_i, x_{i+1}^n).
$$
We verify by induction on $i \in \{0, \dots, n\}$ that $A_{M, Y^i, X_{i+1}^n} = P_{M, Y^i, X_{i+1}^n}$: at $i = 0$ this is $A_{M X^n} = P_{M X^n}$; assuming it at $i - 1$, the kernel $\pi^{(i)}$ depends only on $(u_i, x_i)$, so the $A$-marginal on $(u_i, x_i, y_i)$ is $P(u_i) \pi^{(i)}(x_i, y_i | u_i)$, and summing over $x_i$ gives $P(u_i) P(y_i | u_i) = P(m, y^i, x_{i+1}^n)$. At $i = n$, $A_{M Y^n} = P_{M Y^n}$. Since $Q^\circ_X = P_X$, $Q^\circ_{M X^n Y^n} = P_{M X^n} \prod_{i=1}^n Q^\circ_{Y|X}(y_i | x_i)$. By DPI (marginalizing out $X^n$),
$$
D(P_{M Y^n} \| Q^\circ_{M Y^n}) = D(A_{M Y^n} \| Q^\circ_{M Y^n})
\le D(A_{M X^n Y^n} \| Q^\circ_{M X^n Y^n})
= \sum_{i=1}^n \mathbb{E}_A\left[\log_2 \frac{\pi^{(i)}(Y_i \mid U_i, X_i)}{Q^\circ_{Y|X}(Y_i \mid X_i)}\right]
= \sum_{i=1}^n \tilde{E}_0(U_i).
$$
Meanwhile, since conditioning reduces entropy, $H_P(X_i \mid M, Y^i, X_{i+1}^n) \ge H_P(X_i \mid M, Y^n, X_{i+1}^n)$, so
$$
\sum_{i=1}^n I_P(U_i; X_i \mid Y_i)
= \sum_{i=1}^n \bigl[H_P(X_i \mid Y_i) - H_P(X_i \mid M, Y^i, X_{i+1}^n)\bigr]
\le H_P(X^n \mid Y^n) - H_P(X^n \mid M, Y^n)
= I_P(M; X^n \mid Y^n) \le H_P(M) \le nR.
$$
Letting $T \sim \mathrm{Unif}\{1, \dots, n\}$ and $U := (U_T, T)$ gives $U - X - Y$, $I_P(U; X \mid Y) = \frac{1}{n}\sum_{i=1}^n I_P(U_i; X_i \mid Y_i) \le R$, and $\frac{1}{n} D(P_{M Y^n} \| Q^\circ_{M Y^n}) \le \tilde{E}_0(U) \le E_{\mathrm{cond}}(R, P, Q^\circ)$. Letting $n \to \infty$ and $\varepsilon \downarrow 0$ proves $E^*(R, P, Q^\circ) \le E_{\mathrm{cond}}(R, P, Q^\circ)$.

**Step 1c (Exact single-posterior slopes for Han and $E_{\mathrm{cond}}$, finiteness, and existence of $s^*$).**
For any $U - X - Y$, $\tilde{E}_0(U) = \mathbb{E}_U[g(P_{X|U})]$, $I_P(U; X) = \mathbb{E}_U[I_X(P_{X|U})]$, and $I_P(U; X \mid Y) = I_P(U; X) - I_P(U; Y) = \mathbb{E}_U[I_{X|Y}(P_{X|U})]$. First note that $I_{X|Y}(r) = 0 \iff r = P_X$: indeed, if $D(r_{X|Y} \| P_{X|Y} \mid r_Y^{(P)}) = 0$, then since $P_{Y|X} > 0$ implies $r_Y^{(P)} > 0$ everywhere, $r(x) P_{Y|X}(y|x) = r_Y^{(P)}(y) P_X(x) P_{Y|X}(y|x) / P_Y(y)$ for all $x, y$, hence $r(x)/P_X(x) = r_Y^{(P)}(y)/P_Y(y)$ is constant and equals $1$. Thus $s_{\mathrm{cond}}(P, Q) := \sup_{r \neq P_X} g(r)/I_{X|Y}(r)$ is well-defined. Moreover, $g(r) \le D(r P_{Y|X} \| r Q^\circ_{Y|X}) \le \max_x D(P_{Y|x} \| Q^\circ_{Y|x}) < \infty$ globally, while by Claim 2 (proved independently below), $g(r) = O(\|r - P_X\|^2)$ and $I_{X|Y}(r) \ge c \|r - P_X\|^2$ near $P_X$ (since $P > 0 \implies \|K_P\| < 1$). Off any neighborhood of $P_X$, the continuous function $I_{X|Y}(r)$ is bounded below by a positive constant on the compact simplex. Therefore $s_{\mathrm{cond}}(P, Q) < \infty$.

By linearity of expectation over the posterior distribution of $P_{X|U}$, $\tilde{E}_0(U) \le s_{\mathrm{cond}} I_P(U; X \mid Y)$ and $\tilde{E}_0(U) \le s_{\mathrm{Han}} I_P(U; X)$ for every $U$, so $E_{\mathrm{cond}}(R, P, Q^\circ) \le s_{\mathrm{cond}} R$ and $E_{\mathrm{Han}}(R, P, Q) - \Delta \le s_{\mathrm{Han}} R$. Conversely, for any $r \neq P_X$ and small $\epsilon > 0$, define binary $U_\epsilon \in \{0, 1\}$ with $\Pr(U_\epsilon = 1) = \epsilon$, $P_{X|U_\epsilon = 1} = r$, and $P_{X|U_\epsilon = 0} = r_0(\epsilon) := P_X - \frac{\epsilon}{1 - \epsilon}(r - P_X)$ (valid since $P_X > 0$). Because $g(P_X) = I_X(P_X) = I_{X|Y}(P_X) = 0$ and all three functions are $O(\epsilon^2)$ at $r_0(\epsilon)$, we have
$$
\tilde{E}_0(U_\epsilon) = \epsilon g(r) + O(\epsilon^2), \qquad
I_P(U_\epsilon; X) = \epsilon I_X(r) + O(\epsilon^2), \qquad
I_P(U_\epsilon; X \mid Y) = \epsilon I_{X|Y}(r) + O(\epsilon^2).
$$
Taking $\epsilon \downarrow 0$ attains every ratio $g(r)/I_X(r)$ for Han and $g(r)/I_{X|Y}(r)$ for $E_{\mathrm{cond}}$, proving the exact single-posterior formulas for $s_{\mathrm{Han}}$ and $s_{\mathrm{cond}}$.

Since zero-rate testing achieves $\Delta$ (Han 1987; Shalaby–Papamarcou 1992), $\Delta \le E^*(R, P, Q) \le \Delta + s_{\mathrm{cond}} R$ for all $R > 0$, whence $\lim_{R \to 0^+} E^*(R, P, Q) = \Delta$. Because $E^*(R, P, Q)$ is concave on $(0, \infty)$, the difference quotient $(E^*(R, P, Q) - \Delta)/R$ is nonincreasing in $R > 0$, so its limit $s^*(P, Q)$ exists, equals $\sup_{R > 0} (E^*(R, P, Q) - \Delta)/R$, and satisfies $0 \le s^*(P, Q) \le s_{\mathrm{cond}}(P, Q) < \infty$.

**Step 1d (Exact SHA slope, rare-posterior limit $\lim_{\epsilon \downarrow 0} F(U_\epsilon)/\epsilon = h(r)$, and universal sandwich).**
Because $E_{\mathrm{SHA}}(R)$ is the upper concave envelope of $E_{\mathrm{SHA}}^{\mathrm{raw}}(R)$ with $E_{\mathrm{SHA}}(0^+) = \Delta$, its right derivative at $0^+$ is $s_{\mathrm{SHA}}(P, Q) = \sup_{R > 0} (E_{\mathrm{SHA}}^{\mathrm{raw}}(R) - \Delta)/R$. Fix any auxiliary $U - X - Y$ with $I_P(U; X \mid Y) > 0$ (if $I_P(U; X \mid Y) = 0$, then $P_{X|U} = P_X$ a.s., giving $\tilde{E}_0(U) = F(U) = 0$). Set $A := \tilde{E}_0(U)$, $B := F(U)$, $C := I_P(U; X \mid Y) > 0$, $D := I_P(U; X) \ge C$. Since the minimizer of $\tilde{E}_0(U)$ satisfies $\tilde{P}_{UY} = P_{UY}$ and is hence feasible for $F(U)$, we have $0 \le B \le A$. In `shaInnerBoundRaw`, choosing $R = D$ yields slope $A/D$; choosing $R \in [C, D)$ yields $\phi(R) := \min(A, B + R - C)/R$. On $[C, \min(D, C + A - B)]$, $\phi(R) = 1 + (B - C)/R$, which is decreasing if $B > C$ (maximized at $R = C$ with value $B/C$) and nondecreasing if $B \le C$ (maximized at $R = \min(D, C + A - B)$); on $[C + A - B, D]$, $\phi(R) = A/R$ is decreasing. Checking the three regimes ($B > C$; $B \le C$ with $A - B \le D - C$; $B \le C$ with $A - B > D - C$) via the identity $\frac{B}{C} - \frac{A}{C + A - B} = \frac{(B - C)(A - B)}{C(C + A - B)}$ confirms that
$$
\sup_{R \ge C} \frac{\tilde{E}_{\mathrm{SHA}}^{\mathrm{raw}}(U, R)}{R} = \max\left\{\, \frac{A}{D},\;\; \frac{B}{C},\;\; \frac{A}{C + A - B} \,\right\},
$$
establishing the exact formula for $s_{\mathrm{SHA}}(P, Q)$.

Next we prove $\lim_{\epsilon \downarrow 0} F(U_\epsilon)/\epsilon = h(r)$ for the rare-posterior auxiliary $U_\epsilon$. For the lower bound, any $\tilde{P}$ feasible for $F(U_\epsilon)$ has $\pi_1 := \tilde{P}_{XY|U=1}$ with $\pi_{1, X} = r$, $D(\tilde{P} \| P_{U|X} Q^\circ) \ge \epsilon D(\pi_1 \| r Q^\circ_{Y|X})$, and $\epsilon D(\pi_{1, Y} \| P_Y) \le I_{\tilde{P}}(U_\epsilon; Y) \le I_P(U_\epsilon; Y) = \epsilon D(r_Y^{(P)} \| P_Y) + O(\epsilon^2)$, so $D(\pi_{1, Y} \| P_Y) \le D(r_Y^{(P)} \| P_Y) + O(\epsilon)$. Compactness of $\{\pi : \pi_X = r\}$ and continuity of KL under $Q^\circ > 0$ give $\liminf_{\epsilon \downarrow 0} F(U_\epsilon)/\epsilon \ge h(r)$. For the upper bound, let $\pi^*$ attain $h(r)$. If $D(r_Y^{(P)} \| P_Y) = 0$, then $\pi^*_Y = P_Y$, so setting $\tilde{P}_{XY|U=1} = \pi^*$ and taking $\tilde{P}_{XY|U=0}$ to be the I-projection of $r_0(\epsilon) Q^\circ_{Y|X}$ onto marginals $(r_0(\epsilon), P_Y)$ gives $I_{\tilde{P}}(U_\epsilon; Y) = 0 = I_P(U_\epsilon; Y)$ and $D(\tilde{P} \| P_{U|X} Q^\circ) = \epsilon h(r) + O(\epsilon^2)$. If $D(r_Y^{(P)} \| P_Y) > 0$, fix any $\eta \in (0, 1)$ and set $\pi_\eta := (1 - \eta)\pi^* + \eta (r \times P_Y)$. By strict convexity of $D(\cdot \| P_Y)$, $D(\pi_{\eta, Y} \| P_Y) \le (1 - \eta) D(\pi^*_Y \| P_Y) < D(r_Y^{(P)} \| P_Y)$. Choosing $\tilde{P}_{XY|U=1} = \pi_\eta$ and $\tilde{P}_{XY|U=0}$ with marginals $(r_0(\epsilon), P_Y - \frac{\epsilon}{1 - \epsilon}(\pi_{\eta, Y} - P_Y))$ at $O(\epsilon)$ distance from $Q^\circ$ makes $I_{\tilde{P}}(U_\epsilon; Y) = \epsilon D(\pi_{\eta, Y} \| P_Y) + O(\epsilon^2) \le I_P(U_\epsilon; Y)$ for all small $\epsilon > 0$, hence $\limsup_{\epsilon \downarrow 0} F(U_\epsilon)/\epsilon \le D(\pi_\eta \| r Q^\circ_{Y|X})$. Letting $\eta \downarrow 0$ yields $\lim_{\epsilon \downarrow 0} F(U_\epsilon)/\epsilon = h(r)$.

Plugging $U_\epsilon$ into $s_{\mathrm{SHA}}(P, Q)$ and taking $\epsilon \downarrow 0$ gives $s_{\mathrm{SHA}}(P, Q) \ge s_{\mathrm{SHA}}^{\mathrm{rare}}(P, Q)$. Because $h(r) \ge 0$ and $t \mapsto t/(1 + t)$ is increasing on $[0, \infty)$,
$$
s_{\mathrm{SHA}}^{\mathrm{rare}}(P, Q) \ge \sup_{r \neq P_X} \frac{g(r)}{I_{X|Y}(r) + g(r)} = \sup_{r \neq P_X} \frac{g(r)/I_{X|Y}(r)}{1 + g(r)/I_{X|Y}(r)} = \frac{s_{\mathrm{cond}}(P, Q)}{1 + s_{\mathrm{cond}}(P, Q)}.
$$
Finally, for every $r \neq P_X$, $I_{X|Y}(r) = I_X(r)(1 - I_Y(r)/I_X(r)) \ge (1 - \eta_{\mathrm{KL}}(P_X, P_{Y|X})) I_X(r)$ with $\eta_{\mathrm{KL}}(P_X, P_{Y|X}) < 1$ (since $P > 0$), giving $s_{\mathrm{cond}} \le (1 - \eta_{\mathrm{KL}})^{-1} s_{\mathrm{Han}}$. $\square$

---

### 2. Proof of Claim 2

Because $Q^\circ > 0$, the conditional expectation operator $K_{Q^\circ} : L^2_0(P_X) \to L^2_0(P_Y)$ is a strict contraction ($\|K_{Q^\circ}\| < 1$), so $I - K_{Q^\circ} K_{Q^\circ}^*$ is strictly positive definite and invertible on $L^2_0(P_Y)$. Fix $f \in L^2_0(P_X)$ and set
$$
\mu := (I - K_{Q^\circ} K_{Q^\circ}^*)^{-1} (K_P - K_{Q^\circ}) f \in L^2_0(P_Y), \qquad \lambda := -K_{Q^\circ}^* \mu \in L^2_0(P_X).
$$
Let $r_\epsilon(x) := P_X(x)(1 + \epsilon f(x))$ and $q_\epsilon(x, y) := r_\epsilon(x) Q^\circ_{Y|X}(y|x) = Q^\circ(x, y)(1 + \epsilon f(x))$.

**Upper bound on $g(r_\epsilon)$.**
Define $\eta^*(x, y) := Q^\circ(x, y)(\lambda(x) + \mu(y))$ and $\pi_\epsilon := q_\epsilon + \epsilon \eta^*$. Since $Q^\circ > 0$, $\pi_\epsilon > 0$ for all small $\epsilon$. Check its marginals exactly:
- Row sums: $\sum_y \eta^*(x, y) = P_X(x)(\lambda(x) + (K_{Q^\circ}^* \mu)(x)) = 0$, so $(\pi_\epsilon)_X = r_\epsilon$.
- Column sums: $\sum_x \pi_\epsilon(x, y) = P_Y(y)[1 + \epsilon (K_{Q^\circ} f)(y) + \epsilon ((I - K_{Q^\circ} K_{Q^\circ}^*) \mu)(y)] = P_Y(y)(1 + \epsilon (K_P f)(y)) = r_{\epsilon, Y}^{(P)}(y)$.

Hence $\pi_\epsilon$ is feasible for $g(r_\epsilon)$. Expanding $(1 + \delta)\ln(1 + \delta) - \delta = \frac{1}{2}\delta^2 + O(\delta^3)$ with $\delta(x, y) = \epsilon \frac{\lambda(x) + \mu(y)}{1 + \epsilon f(x)}$ and using $\sum_{x, y} (\pi_\epsilon - q_\epsilon) = 0$ yields
$$
g(r_\epsilon) \le D(\pi_\epsilon \| q_\epsilon)
= \frac{\epsilon^2}{2 \ln 2} \mathbb{E}_{Q^\circ}[(\lambda(X) + \mu(Y))^2] + O(\epsilon^3).
$$
Because $\lambda = -K_{Q^\circ}^* \mu$,
$$
\mathbb{E}_{Q^\circ}[(\lambda + \mu)^2] = \|\lambda\|^2 + 2\langle \lambda, K_{Q^\circ}^* \mu \rangle + \|\mu\|^2
= \langle \mu, (I - K_{Q^\circ} K_{Q^\circ}^*) \mu \rangle
= \left\langle (K_P - K_{Q^\circ}) f,\; (I - K_{Q^\circ} K_{Q^\circ}^*)^{-1} (K_P - K_{Q^\circ}) f \right\rangle_{L^2(P_Y)}.
$$

**Lower bound on $g(r_\epsilon)$ (Donsker–Varadhan).**
Apply the Gibbs variational inequality $D(\pi \| q_\epsilon) \ge \frac{1}{\ln 2}(\mathbb{E}_\pi[\phi] - \ln \mathbb{E}_{q_\epsilon}[e^\phi])$ to any feasible $\pi$ with test function $\phi(x, y) := \epsilon(\lambda(x) + \mu(y))$. Since $\phi$ is additive and $\lambda, \mu$ have mean zero,
$$
\mathbb{E}_\pi[\phi] = \epsilon^2\bigl(\langle f, \lambda \rangle_{L^2(P_X)} + \langle K_P f, \mu \rangle_{L^2(P_Y)}\bigr)
= \epsilon^2 \langle (K_P - K_{Q^\circ}) f,\, \mu \rangle_{L^2(P_Y)}.
$$
Meanwhile, expanding $e^\phi = 1 + \phi + \frac{1}{2}\phi^2 + O(\epsilon^3)$ under $q_\epsilon = Q^\circ(1 + \epsilon f)$ gives
$$
\mathbb{E}_{q_\epsilon}[e^\phi] = 1 + \epsilon \underbrace{\mathbb{E}_{Q^\circ}[\lambda + \mu]}_{=0}
+ \epsilon^2 \underbrace{\mathbb{E}_{Q^\circ}[f(\lambda + \mu)]}_{=\langle f, \lambda \rangle + \langle K_{Q^\circ} f, \mu \rangle = 0}
+ \frac{\epsilon^2}{2}\mathbb{E}_{Q^\circ}[(\lambda + \mu)^2] + O(\epsilon^3),
$$
so $\ln \mathbb{E}_{q_\epsilon}[e^\phi] = \frac{\epsilon^2}{2}\langle (K_P - K_{Q^\circ}) f, \mu \rangle + O(\epsilon^3)$. Subtracting gives the matching lower bound
$$
g(r_\epsilon) \ge \frac{\epsilon^2}{2 \ln 2} \left\langle (K_P - K_{Q^\circ}) f,\; (I - K_{Q^\circ} K_{Q^\circ}^*)^{-1} (K_P - K_{Q^\circ}) f \right\rangle_{L^2(P_Y)} + O(\epsilon^3).
$$
Dividing by $I_X(r_\epsilon) = \frac{\epsilon^2}{2 \ln 2}\|f\|^2_{L^2(P_X)} + O(\epsilon^3)$ and $I_{X|Y}(r_\epsilon) = \frac{\epsilon^2}{2 \ln 2}\langle f, (I - K_P^* K_P) f \rangle_{L^2(P_X)} + O(\epsilon^3)$ and taking $\epsilon \to 0$ and $\sup_{f \neq 0}$ gives the operator-norm lower bounds $\sigma_{\mathrm{Han}} \le s_{\mathrm{Han}}$ and $\sigma_{\mathrm{cond}} \le s_{\mathrm{cond}}$.

For the strict-positivity dichotomy: $P = Q^\circ \iff P_{Y|X} = Q^\circ_{Y|X}$ (same $X$-marginal) $\iff K_P = K_{Q^\circ}$ (since $P, Q^\circ$ share both marginals) $\iff \sigma_{\mathrm{Han}}(P, Q) = 0$. When $P = Q^\circ$, $E^*(0^+, P, Q) = \Delta = D(P \| Q)$, so $E^*(R, P, Q) \equiv D(P \| Q)$ and $s^*(P, Q) = 0$. When $P \neq Q^\circ$, $0 < \sigma_{\mathrm{Han}}(P, Q) \le s^*(P, Q)$ and $\Delta = D(Q^\circ \| Q) = D(P \| Q) - D(P \| Q^\circ) < D(P \| Q)$ by the Pythagorean identity. $\square$

---

### 3. Proof of Claim 3

**Class A ($P = P_X \times P_Y$).**
Here $r_Y^{(P)} \equiv P_Y$, so $I_Y(r) \equiv 0$, $I_{X|Y}(r) = I_X(r)$, and $s_{\mathrm{Han}} = s_{\mathrm{cond}}$, squeezing $s^* = s_{\mathrm{Han}} = s_{\mathrm{cond}}$.

**Class B ($Q^\circ_{Y|X} = P_{Y|X} P_{Z|Y} P_{Y|Z}$).**
Let $(Y, Z)$ be a coupling with $Y$-marginal $P_Y$ giving $Q^\circ_{Y|X} = P_{Y|X} P_{Z|Y} P_{Y|Z}$. For any blocklength $n$ and encoder $M = f_n(X^n)$, form the Markov chain $M - X^n - Y^n - Z^n - \tilde{Y}^n$ under $P$, where $P_{\tilde{Y}^n | Z^n} = P_{Y^n | Z^n}$ is conditionally independent of $(M, X^n, Y^n)$ given $Z^n$. Then $(M, \tilde{Y}^n)$ has distribution $Q^\circ_{M Y^n}$. By DPI (dropping $Z^n$),
$$
D(P_{M Y^n} \| Q^\circ_{M Y^n}) = D(P_{M Y^n} \| P_{M \tilde{Y}^n}) \le D(P_{M Y^n Z^n} \| P_{M Z^n} P_{Y^n | Z^n}) = I_P(M; Y^n \mid Z^n) \le I_P(M; Y^n).
$$
Using $M - X^n - Y^n$ gives $I_P(M; Y^n) = I_P(M; X^n) - I_P(M; X^n \mid Y^n) \le nR - \sum_{i=1}^n I_P(U_i; X_i \mid Y_i)$ from Step 1b. Combining with $D(P_{M Y^n} \| Q^\circ_{M Y^n}) \le \sum_{i=1}^n \tilde{E}_0(U_i)$ and setting $U = (U_T, T)$ yields
$$
\frac{1}{n} D(P_{M Y^n} \| Q^\circ_{M Y^n}) \le \min\bigl\{\tilde{E}_0(U),\; R - I_P(U; X \mid Y)\bigr\}.
$$
Writing $I_P(U; X \mid Y) = c R$ ($c \in [0, 1]$) and using $\tilde{E}_0(U) \le s_{\mathrm{cond}} c R$ gives
$$
\frac{1}{n R} D(P_{M Y^n} \| Q^\circ_{M Y^n}) \le \max_{c \in [0, 1]} \min\{c s_{\mathrm{cond}},\, 1 - c\} = \frac{s_{\mathrm{cond}}}{1 + s_{\mathrm{cond}}},
$$
so $s^*(P, Q) \le \frac{s_{\mathrm{cond}}}{1 + s_{\mathrm{cond}}}$. The reverse inequality $s^*(P, Q) \ge s_{\mathrm{SHA}}^{\mathrm{rare}}(P, Q) \ge \frac{s_{\mathrm{cond}}}{1 + s_{\mathrm{cond}}}$ holds universally by Claim 1.

To see that every full-support binary Case (i) pair belongs to Class B: $P$ and $Q^\circ$ share marginals $(P_X, P_Y)$, so $P - P_X \times P_Y = c_P J$ and $Q^\circ - P_X \times P_Y = c_{Q^\circ} J$ with $J = \left(\begin{smallmatrix} 1 & -1 \\ -1 & 1 \end{smallmatrix}\right)$. Because $\ell = \ln \mathrm{OR}$ is strictly increasing in $c$ with $\ell(0) = 0$, $\ell_Q$ lying between $0$ and $\ell_P$ is equivalent to $c_{Q^\circ} = \lambda c_P$ for a unique $\lambda \in [0, 1]$, i.e., $Q^\circ_{Y|X} = (1 - \lambda) P_Y + \lambda P_{Y|X}$. Taking $(Y, Z)$ with symmetric joint law $P_{YZ} := (1 - \sqrt{\lambda}) P_Y \times P_Y + \sqrt{\lambda}\,\mathrm{diag}(P_Y)$ yields $P_{Z|Y} = P_{Y|Z} = (1 - \sqrt{\lambda}) \mathbf{1} P_Y^\top + \sqrt{\lambda} I$, whence $P_{Z|Y} P_{Y|Z} = (1 - \lambda)\mathbf{1} P_Y^\top + \lambda I$ and $P_{Y|X} P_{Z|Y} P_{Y|Z} = Q^\circ_{Y|X}$.

**Class C (arbitrary $|\mathcal{X}| \ge 2$, $\mathcal{Y} = \{0, 1\}$, $P_{Y|X} = (1 - \lambda) P_Y + \lambda Q^\circ_{Y|X}$, $\lambda \in [0, 1]$).**
Fix any posterior $r \in \Delta(\mathcal{X})$. Since $\mathcal{Y} = \{0, 1\}$, each $Y$-distribution is specified by its $Y=1$ probability. We have
$$
r_Y^{(P)}(1) - P_Y(1) = \lambda \bigl(r_Y^{(Q^\circ)}(1) - P_Y(1)\bigr), \qquad \lambda \in [0, 1].
$$
Hence $r_Y^{(P)}(1)$ lies on the closed segment between $P_Y(1)$ and $r_Y^{(Q^\circ)}(1)$. Let $\mathcal{I} := \{y_1 \in [0, 1] : D((1 - y_1, y_1) \| P_Y) \le D(r_Y^{(P)} \| P_Y)\}$, which is a closed interval containing $P_Y(1)$ with $r_Y^{(P)}(1)$ as one of its endpoints, and with $r_Y^{(Q^\circ)}(1)$ lying on the same side of $P_Y(1)$ at or beyond $r_Y^{(P)}(1)$. The function $\phi(y_1) := \min_{\pi_X = r,\, \pi_Y(1) = y_1} D(\pi \| r Q^\circ_{Y|X})$ is convex on $[0, 1]$ (being the partial minimum of the jointly convex KL divergence over linear constraints) and attains its global minimum $0$ at $y_1 = r_Y^{(Q^\circ)}(1)$. Therefore $\phi$ is monotone along $\mathcal{I}$ toward $r_Y^{(Q^\circ)}(1)$ and attains its minimum on $\mathcal{I}$ at the boundary endpoint $y_1 = r_Y^{(P)}(1)$, i.e., $h(r) = \phi(r_Y^{(P)}(1)) = g(r)$. By Claim 1,
$$
s_{\mathrm{cond}}(P, Q) \ge s^*(P, Q) \ge s_{\mathrm{SHA}}(P, Q) \ge s_{\mathrm{SHA}}^{\mathrm{rare}}(P, Q) \ge \sup_{r \neq P_X} \frac{h(r)}{I_{X|Y}(r)} = \sup_{r \neq P_X} \frac{g(r)}{I_{X|Y}(r)} = s_{\mathrm{cond}}(P, Q).
$$
For $|\mathcal{X}| = |\mathcal{Y}| = 2$, the same $c_P, c_{Q^\circ}$ parameterization shows that $\ell_P$ lying between $0$ and $\ell_Q$ is equivalent to $P_{Y|X} = (1 - \lambda) P_Y + \lambda Q^\circ_{Y|X}$ with $\lambda \in [0, 1]$. For $|\mathcal{X}| = 3, |\mathcal{Y}| = 2$, the explicit instance $Q^\circ = \left(\begin{smallmatrix} 0.30 & 0.05 \\ 0.15 & 0.20 \\ 0.05 & 0.25 \end{smallmatrix}\right)$ and $\lambda = 0.5$ yields $E_0(X) = 0.08849217 > F(X) = 0.08848378$ (verified in `code/zero_rate_slope_verify.py`), showing that finite-rate ternary auxiliaries can fail to satisfy $F(U) = \tilde{E}_0(U)$ even while the zero-rate slope is exact via binary rare-posterior auxiliaries. $\square$

---

### 4. Proof of Claim 4

By induction it suffices to prove the case $m = 2$, with $P = P_1 \otimes P_2$ and $Q = Q_1 \otimes Q_2$. First, $(Q_1^\circ \otimes Q_2^\circ)(x_1, x_2, y_1, y_2) = (Q_1 \otimes Q_2)\, 2^{(\alpha_1(x_1) + \alpha_2(x_2)) + (\beta_1(y_1) + \beta_2(y_2))}$ has marginals $(P_{X_1} \otimes P_{X_2}, P_{Y_1} \otimes P_{Y_2})$ and additive Sinkhorn potentials, so by uniqueness of I-projection $(Q_1 \otimes Q_2)^\circ = Q_1^\circ \otimes Q_2^\circ$ and $\Delta(P, Q) = \Delta(P_1, Q_1) + \Delta(P_2, Q_2)$.

**Lower bound on $E_{\mathrm{cond}}(R, P, Q)$.**
Given $U_i - X_i - Y_i$ with $I_{P_i}(U_i; X_i \mid Y_i) \le R_i$ ($R_1 + R_2 = R$), take the independent product auxiliary $U = (U_1, U_2)$ with $P_{U|X_1 X_2} = P_{U_1|X_1} P_{U_2|X_2}$. Then $I_P(U; X_1, X_2 \mid Y_1, Y_2) = I_{P_1}(U_1; X_1 \mid Y_1) + I_{P_2}(U_2; X_2 \mid Y_2) \le R$. For any $A_{U_1 U_2 X_1 X_2 Y_1 Y_2}$ feasible for $\tilde{E}_0^{(12)}(U)$, writing $Z_i = (U_i, X_i, Y_i)$ and $q_i = P_{U_i | X_i} Q_i^\circ$ gives
$$
D(A_{Z_1 Z_2} \| q_1 \otimes q_2) = D(A_{Z_1} \| q_1) + D(A_{Z_2} \| q_2) + I_A(Z_1; Z_2) \ge \tilde{E}_0^{(1)}(U_1) + \tilde{E}_0^{(2)}(U_2),
$$
with equality at the product coupling. Thus $E_{\mathrm{cond}}(R, P, Q) \ge \sup_{R_1 + R_2 = R} (E_{\mathrm{cond}}(R_1, P_1, Q_1) + E_{\mathrm{cond}}(R_2, P_2, Q_2))$.

**Upper bound on $E_{\mathrm{cond}}(R, P, Q)$ (sequential two-source coupling).**
Let $U$ be any finite auxiliary with $U - (X_1, X_2) - (Y_1, Y_2)$ and $I_P(U; X_1, X_2 \mid Y_1, Y_2) \le R$. Set $U_1 := (U, X_2)$ and $U_2 := (U, Y_1)$; then $U_1 - X_1 - Y_1$ and $U_2 - X_2 - Y_2$. Let $\pi^{(1)}_{X_1 Y_1 | U_1}$ attain $\tilde{E}_0^{(1)}(U_1)$ and $\pi^{(2)}_{X_2 Y_2 | U_2}$ attain $\tilde{E}_0^{(2)}(U_2)$, and define
$$
A(u, x_1, x_2, y_1, y_2) := P(u, x_1, x_2)\, \pi^{(1)}(y_1 \mid u, x_1, x_2)\, \pi^{(2)}(y_2 \mid u, y_1, x_2).
$$
Clearly $A_{U X_1 X_2} = P_{U X_1 X_2}$. Summing out $y_2$ and $x_1$ gives $A_{U Y_1 X_2} = \sum_{x_1} P(u, x_2) \pi^{(1)}(x_1, y_1 | u, x_2) = P(u, y_1, x_2)$; hence summing out $x_1$ and $x_2$ gives $A_{U Y_1 Y_2} = \sum_{x_2} P(u, y_1) \pi^{(2)}(x_2, y_2 | u, y_1) = P(u, y_1, y_2)$. Therefore $A$ is feasible for $\tilde{E}_0^{(12)}(U)$, and using $Q_{i, X_i}^\circ = P_{X_i}$,
$$
\tilde{E}_0^{(12)}(U) \le D\bigl(A \,\|\, P_{U|X_1 X_2}(Q_1^\circ \otimes Q_2^\circ)\bigr)
= \mathbb{E}_A\left[\log_2 \frac{\pi^{(1)}(Y_1 \mid U, X_1, X_2)}{Q_1^\circ(Y_1 \mid X_1)} + \log_2 \frac{\pi^{(2)}(Y_2 \mid U, Y_1, X_2)}{Q_2^\circ(Y_2 \mid X_2)}\right]
= \tilde{E}_0^{(1)}(U_1) + \tilde{E}_0^{(2)}(U_2).
$$
Simultaneously, since $H_P(X_1 \mid U, X_2, Y_1) \ge H_P(X_1 \mid U, X_2, Y_1, Y_2)$ and $(X_1, Y_1) \perp (X_2, Y_2)$,
$$
I_P(U_1; X_1 \mid Y_1) + I_P(U_2; X_2 \mid Y_2)
= H_P(X_1 \mid Y_1) - H_P(X_1 \mid U, X_2, Y_1) + H_P(X_2 \mid Y_2) - H_P(X_2 \mid U, Y_1, Y_2)
$$
$$
\le H_P(X_1, X_2 \mid Y_1, Y_2) - H_P(X_1, X_2 \mid U, Y_1, Y_2) = I_P(U; X_1, X_2 \mid Y_1, Y_2) \le R.
$$
Setting $R_1 := I_P(U_1; X_1 \mid Y_1)$ and $R_2 := R - R_1 \ge I_P(U_2; X_2 \mid Y_2)$ yields $\tilde{E}_0^{(12)}(U) \le E_{\mathrm{cond}}(R_1, P_1, Q_1^\circ) + E_{\mathrm{cond}}(R_2, P_2, Q_2^\circ)$, proving exact additivity of $E_{\mathrm{cond}}$. Dividing by $R$ and taking $\sup_{R > 0}$ immediately gives $s_{\mathrm{cond}}(P, Q) = \max\{s_{\mathrm{cond}}(P_1, Q_1), s_{\mathrm{cond}}(P_2, Q_2)\}$.

**Tensorization of $\sigma_{\mathrm{cond}}$.**
Take any $f \in L^2_0(P_{X_1} \otimes P_{X_2}) \setminus \{0\}$ and define symmetric binary $U_\epsilon \in \{+1, -1\}$ with $\Pr(U_\epsilon = \pm 1) = 1/2$ and $P_{X_1 X_2 | U_\epsilon = \pm 1} = (P_{X_1} \otimes P_{X_2})(1 \pm \epsilon f)$. Because $X_1 \perp X_2$ and $X_2 \perp Y_1$ under $P_1 \otimes P_2$, for every $x_2 \in \mathcal{X}_2$ and $y_1 \in \mathcal{Y}_1$ the induced posteriors $P_{X_1 | U_\epsilon = \pm 1, X_2 = x_2}$ and $P_{X_2 | U_\epsilon = \pm 1, Y_1 = y_1}$ are $O(\epsilon)$-perturbations of $P_{X_1}$ and $P_{X_2}$ respectively, with leading perturbations $f^{(1)}_{x_2} \in L^2_0(P_{X_1})$ and $f^{(2)}_{y_1} \in L^2_0(P_{X_2})$. Applying Claim 2 pointwise in $x_2$ and $y_1$ gives
$$
\tilde{E}_0^{(1)}(U_\epsilon, X_2) \le \sigma_{\mathrm{cond}}(P_1, Q_1)\, I_P(U_\epsilon, X_2; X_1 \mid Y_1) + O(\epsilon^3),
$$
$$
\tilde{E}_0^{(2)}(U_\epsilon, Y_1) \le \sigma_{\mathrm{cond}}(P_2, Q_2)\, I_P(U_\epsilon, Y_1; X_2 \mid Y_2) + O(\epsilon^3).
$$
Combining with $\tilde{E}_0^{(12)}(U_\epsilon) \le \tilde{E}_0^{(1)}(U_\epsilon, X_2) + \tilde{E}_0^{(2)}(U_\epsilon, Y_1)$ and $I_P(U_\epsilon, X_2; X_1 \mid Y_1) + I_P(U_\epsilon, Y_1; X_2 \mid Y_2) \le I_P(U_\epsilon; X_1, X_2 \mid Y_1, Y_2)$, dividing by $I_P(U_\epsilon; X_1, X_2 \mid Y_1, Y_2) = \frac{\epsilon^2}{2 \ln 2}\langle f, (I - K_P^* K_P) f \rangle + O(\epsilon^3)$, and letting $\epsilon \to 0$ yields $\sigma_{\mathrm{cond}}(P_1 \otimes P_2, Q_1 \otimes Q_2) \le \max\{\sigma_{\mathrm{cond}}(P_1, Q_1), \sigma_{\mathrm{cond}}(P_2, Q_2)\}$. Testing product-coordinate functions $f(x_1, x_2) = f_1(x_1)$ and $f_2(x_2)$ gives the reverse inequality.

**Operational tensorization and Han non-tensorization.**
Independent coding across coordinates achieves $E^*(R, P, Q) \ge \sup_{\sum R_i = R} \sum_i E^*(R_i, P_i, Q_i)$ and $s^*(P, Q) \ge \max_i s^*(P_i, Q_i)$; matching this against the universal upper bounds $E_{\mathrm{cond}}$ and $s_{\mathrm{cond}}$ proves both operational tensorization statements. For Han non-tensorization on a DSBS $(P, Q)$ with $0 < \rho_P < \rho_Q < 1$, Claim 5 gives $s_{\mathrm{Han}}(P, Q) = \frac{(\rho_P - \rho_Q)^2}{1 - \rho_Q^2}$. On $(P^{\otimes 2}, Q^{\otimes 2})$, the parity function $f(x_1, x_2) = (-1)^{x_1 \oplus x_2} \in L^2_0(P_X^{\otimes 2})$ is an eigenfunction of $K_{P^{\otimes 2}}$ and $K_{Q^{\otimes 2}}$ with eigenvalues $\rho_P^2$ and $\rho_Q^2$, so by Claim 2,
$$
s_{\mathrm{Han}}(P^{\otimes 2}, Q^{\otimes 2}) \ge \sigma_{\mathrm{Han}}(P^{\otimes 2}, Q^{\otimes 2}) \ge \frac{(\rho_P^2 - \rho_Q^2)^2}{1 - \rho_Q^4}.
$$
The ratio is $\frac{(\rho_P + \rho_Q)^2}{1 + \rho_Q^2} > 1 \iff \rho_P(\rho_P + 2\rho_Q) > 1$. At $(\rho_P, \rho_Q) = (0.7, 0.8)$, $s_{\mathrm{Han}}(P, Q) = 1/36 \approx 0.027778 < 25/656 \approx 0.038110 \le s_{\mathrm{Han}}(P^{\otimes 2}, Q^{\otimes 2})$. $\square$

---

### 5. Proof of Claim 5

Work in nats (ratios of divergences are base-independent). By the symmetry $Y \mapsto 1 - Y$ (which negates both $p, q$) we may assume $p > q$ without loss of generality; by the symmetry $X \mapsto 1 - X$ we may parameterize $r(t) = (\frac{1 - t}{2}, \frac{1 + t}{2})$ with $t \in [0, 1]$, so $r_Y^{(P)}(t) = (\frac{1 - p t}{2}, \frac{1 + p t}{2})$. Note that
$$
I_X'(t) = \operatorname{arctanh}(t), \qquad I_{X|Y}'(t) = \operatorname{arctanh}(t) - p \operatorname{arctanh}(p t).
$$

**Step 5a (Exact envelope formula and rational parameterization).**
For each $t \in (0, 1)$, the unique minimizer $\pi^*(t)$ of $g(t) = \min_{\pi_X = r(t),\, \pi_Y = r_Y^{(P)}(t)} D(\pi \| r(t) Q_{Y|X})$ is strictly positive and satisfies the KKT condition $\ln \frac{\pi^*(y|x)}{Q(y|x)} = \alpha_x(t) + \beta_y(t)$. By the envelope theorem (since $\dot{r}_1 = -\dot{r}_0 = 1/2$ and $\dot{y}_1 = -\dot{y}_0 = p/2$),
$$
g'(t) = \frac{1}{2}(\alpha_1 - \alpha_0) + \frac{p}{2}(\beta_1 - \beta_0).
$$
Set $\psi := \frac{1}{2}(\beta_1 - \beta_0)$ and $u := \tanh \psi \in (-1, 1)$. From the KKT equations with $\theta_Q = \operatorname{arctanh}(q)$,
$$
\pi^*(1|0) = \frac{1 + \tanh(\psi - \theta_Q)}{2}, \qquad \pi^*(1|1) = \frac{1 + \tanh(\psi + \theta_Q)}{2},
$$
and subtracting the $(0, 0)$ and $(1, 0)$ KKT equations gives
$$
\alpha_1 - \alpha_0 = \ln \frac{1 - \pi^*(1|1)}{1 - \pi^*(1|0)} + 2\theta_Q = \ln \frac{\cosh(\psi - \theta_Q)}{\cosh(\psi + \theta_Q)} = -2 \operatorname{arctanh}(q u).
$$
Hence
$$
g'(t) = p \operatorname{arctanh}(u) - \operatorname{arctanh}(q u).
$$
The $Y$-marginal constraint $\frac{1 - t}{2}\tanh(\psi - \theta_Q) + \frac{1 + t}{2}\tanh(\psi + \theta_Q) = p t$ simplifies via $\tanh(\psi \pm \theta_Q) = \frac{u \pm q}{1 \pm q u}$ to
$$
\frac{u(1 - q^2)}{1 - q^2 u^2} + t \frac{q(1 - u^2)}{1 - q^2 u^2} = p t \implies t(u) = \frac{(1 - q^2) u}{D(u)}, \qquad D(u) := (p - q) + q(1 - pq) u^2.
$$
As $u$ increases from $0$ to $u_{\max} := \frac{p - q}{1 - pq} = \tanh(\theta_P - \theta_Q) \in (0, 1)$, check the signs on $[0, u_{\max})$:
- $D(u) > 0$: clear if $q \ge 0$; if $q < 0$, $|q|(1 - pq) u^2 < |q| \frac{(p - q)^2}{1 - pq} < p - q$ since $(-q)(p - q) < 1 - pq \iff q^2 < 1$.
- $N(u) := (p - q) - q(1 - pq) u^2 > 0$: clear if $q \le 0$; if $q > 0$, $q(1 - pq) u^2 < q \frac{(p - q)^2}{1 - pq} < p - q$ since $q(p - q) < 1 - pq \iff (1 - q)^2 + 2q(1 - p) > 0$.

Thus $t'(u) = (1 - q^2) N(u) / D(u)^2 > 0$, so $u \mapsto t(u)$ is a smooth strictly increasing bijection from $[0, u_{\max})$ onto $[0, 1)$.

**Step 5b (Exact factorizations and pointwise derivative comparison).**
Direct expansion yields the two exact polynomial factorizations:
$$
D(u)^2 - (1 - q^2)^2 u^2 = (1 - q^2 u^2)\bigl[(p - q)^2 - (1 - pq)^2 u^2\bigr],
$$
$$
D(u)^2 - p^2(1 - q^2)^2 u^2 = (1 - u^2)\bigl[(p - q)^2 - q^2(1 - pq)^2 u^2\bigr].
$$
Differentiating with respect to $u$,
$$
\frac{d}{du} g'(t(u)) = \frac{p}{1 - u^2} - \frac{q}{1 - q^2 u^2} = \frac{D(u)}{(1 - u^2)(1 - q^2 u^2)},
$$
$$
\frac{d}{du} I_{X|Y}'(t(u)) = t'(u)\left(\frac{1}{1 - t^2} - \frac{p^2}{1 - p^2 t^2}\right)
= t'(u) \frac{1 - p^2}{(1 - t^2)(1 - p^2 t^2)}
= \frac{(1 - p^2)(1 - q^2) D(u)^2 N(u)}{(1 - u^2)(1 - q^2 u^2)[(p - q)^2 - (1 - pq)^2 u^2][(p - q)^2 - q^2(1 - pq)^2 u^2]}.
$$
Setting $x := \left(\frac{(1 - pq) u}{p - q}\right)^2 \in (0, 1)$ and $\sigma_{\mathrm{cond}} := \frac{(p - q)^2}{(1 - p^2)(1 - q^2)}$, all factors $(1 - p^2), (1 - q^2), (1 - u^2), (1 - q^2 u^2)$ cancel, leaving
$$
\frac{\sigma_{\mathrm{cond}} \frac{d}{du} I_{X|Y}'(t(u))}{\frac{d}{du} g'(t(u))}
= \frac{(p - q)^2 D(u) N(u)}{\bigl[(p - q)^2 - (1 - pq)^2 u^2\bigr]\bigl[(p - q)^2 - q^2(1 - pq)^2 u^2\bigr]}
= \frac{1 - q^2 x u^2}{(1 - x)(1 - q^2 x)} \ge \frac{1 - q^2 x}{(1 - x)(1 - q^2 x)} = \frac{1}{1 - x} > 1,
$$
where $1 - q^2 x u^2 \ge 1 - q^2 x$ because $u^2 < 1$. Integrating twice from $u = 0$ (where $g'(0) = I_{X|Y}'(0) = 0$ and $g(0) = I_{X|Y}(0) = 0$) gives $g(t) < \sigma_{\mathrm{cond}} I_{X|Y}(t)$ for all $t \in (0, 1]$. Combined with Claim 2 ($s_{\mathrm{cond}} \ge \sigma_{\mathrm{cond}}$), this proves $s_{\mathrm{cond}}(P, Q) = \sigma_{\mathrm{cond}} = \frac{(p - q)^2}{(1 - p^2)(1 - q^2)} = \sinh^2(\theta_P - \theta_Q)$.

Similarly, for Han's bound with $\sigma_{\mathrm{Han}} := \frac{(p - q)^2}{1 - q^2}$,
$$
\frac{\sigma_{\mathrm{Han}} \frac{d}{du} I_X'(t(u))}{\frac{d}{du} g'(t(u))}
= \frac{N(u)}{D(u)} \cdot \frac{1 - u^2}{1 - x}.
$$
Since $(1 - pq) - (p - q) = (1 - p)(1 + q) > 0$, we have $x > u^2$ and hence $\frac{1 - u^2}{1 - x} > 1$ for all $p, q \in (-1, 1)$. Whenever $q \le 0$ (under our convention $p > q$, which corresponds under the $(p, q) \mapsto (-p, -q)$ symmetry to $pq \le 0$ or $|p| \le |q|$), we also have $N(u) = (p - q) + |q|(1 - pq) u^2 \ge (p - q) - |q|(1 - pq) u^2 = D(u) > 0$, so $\frac{N(u)}{D(u)} \ge 1$. Integrating twice proves $g(t) \le \sigma_{\mathrm{Han}} I_X(t)$ for all $t \in [0, 1]$, hence $s_{\mathrm{Han}}(P, Q) = \sigma_{\mathrm{Han}} = \frac{(p - q)^2}{1 - q^2}$.

**Step 5c (Operational consequences).**
In Case (i), Claim 3 (Class B) gives unconditionally
$$
s^*(P, Q) = \frac{s_{\mathrm{cond}}}{1 + s_{\mathrm{cond}}} = \frac{(p - q)^2}{(1 - p^2)(1 - q^2) + (p - q)^2} = \left(\frac{p - q}{1 - pq}\right)^2 = \tanh^2(\theta_P - \theta_Q).
$$
In Case (ii), Claim 3 (Class C) gives unconditionally $s^*(P, Q) = s_{\mathrm{cond}} = \sinh^2(\theta_Q - \theta_P)$, which exceeds $1$ iff $|\theta_Q - \theta_P| > \operatorname{arcsinh}(1) = \ln(1 + \sqrt{2})$. In Case (iii), Claim 1 gives $s_{\mathrm{Han}} \le s^* \le s_{\mathrm{cond}}$, and Wen–Gohari–Wigger Theorem 4.1(iii) gives $E^* = E_{\mathrm{Han}}$, whence $s^* = s_{\mathrm{Han}}$. $\square$

## Verification

All analytical identities, inequalities, and numerical examples were independently verified by running `attempts/distributed-hypothesis-testing-exponent/code/zero_rate_slope_verify.py` (seed `20261206`, exits with status `0`):

- **Claim 1:** Marginal-projection shift verified to $< 10^{-11}$ on 10 random $4 \times 3$ pairs; rare-posterior convergence $F(U_\epsilon)/\epsilon \to h(r)$ verified for $\epsilon \in \{10^{-2}, 10^{-3}, 10^{-4}\}$; universal sandwich $s_{\mathrm{Han}} \le s_{\mathrm{cond}} \le (1 - \eta_{\mathrm{KL}})^{-1} s_{\mathrm{Han}}$ verified on 10 random $3 \times 3$ pairs.
- **Claim 2:** Second-order expansion $g(P_X(1 + \epsilon f)) \cdot \frac{2\ln 2}{\epsilon^2} \to \langle (K_P - K_{Q^\circ})f, (I - K_{Q^\circ} K_{Q^\circ}^*)^{-1}(K_P - K_{Q^\circ})f \rangle$ verified to $< 10^{-4}$ as $\epsilon \downarrow 10^{-4}$ across 10 random $4 \times 3$ pairs; testing-against-independence specialization $\sigma_{\mathrm{Han}} = \rho_m^2$ verified to $< 10^{-12}$.
- **Claim 3:** $h(r) = g(r)$ verified to $< 10^{-10}$ across random $k \times 2$ ($k \in \{2, 3, 4\}$) Class C pairs; explicit $3 \times 2$ finite-rate gap $E_0(X) = 0.08849217 > F(X) = 0.08848378$ confirmed; reversible contraction factorization $Q^\circ_{Y|X} = P_{Y|X} P_{Z|Y} P_{Y|Z}$ verified to $< 10^{-13}$ on 10 random asymmetric binary Case (i) pairs.
- **Claim 4:** $\sigma_{\mathrm{cond}}(P_1 \otimes P_2, Q_1 \otimes Q_2) = \max\{\sigma_{\mathrm{cond}}(P_1, Q_1), \sigma_{\mathrm{cond}}(P_2, Q_2)\}$ verified to $1.51 \times 10^{-14}$ across 40 random non-commuting $3 \times 3$ product pairs; sequential coupling inequalities $\tilde{E}_0^{(12)}(U) \le \tilde{E}_0^{(1)}(U, X_2) + \tilde{E}_0^{(2)}(U, Y_1)$ and $I(U, X_2; X_1 | Y_1) + I(U, Y_1; X_2 | Y_2) \le I(U; X_1, X_2 | Y_1, Y_2)$ verified on 15 random non-product auxiliaries; DSBS(0.7, 0.8) Han non-tensorization verified ($0.027778 < 0.038110 < 0.038708$ for $k = 1, 2, 3$).
- **Claim 5:** Envelope derivative $g'(t) = p \operatorname{arctanh}(u) - \operatorname{arctanh}(q u)$ verified to $5.60 \times 10^{-10}$ against finite differences on 100 random triples; both polynomial factorizations verified to $8.9 \times 10^{-16}$ and both derivative ratios verified $> 1$ across 5,000 random points; Case (i) DSBS(0.9, 0.2) strict interior Han exceed verified ($0.510417 < 0.511387$ at $r = (0.8, 0.2)$).

## Dead Ends

1. **Direct Lean 4 formalization of the frozen binary `Statement`:** Blocked by the scale of missing Lean infrastructure (full SHA random-binning achievability + WGW's multi-letter converse and auxiliary-receiver machinery).
2. **Extending Class C ($h(r) = g(r)$) directly to $|\mathcal{Y}| \ge 3$ with $P_{Y|X} = (1 - \lambda) P_Y + \lambda Q^\circ_{Y|X}$:** Tested numerically on random $3 \times 3$ pairs; $h(r)$ is strictly smaller than $g(r)$ (e.g., $g = 0.027859$ vs. $h = 0.027062$) because the Mahalanobis ellipsoid of $(I - K_{Q^\circ} K_{Q^\circ}^*)^{-1}$ is anisotropic in dimension $|\mathcal{Y}| - 1 \ge 2$ and touches the KL ball $D(\pi_Y \| P_Y) \le D(r_Y^{(P)} \| P_Y)$ slightly off the ray $r_Y^{(P)}$. Thus $h(r) = g(r)$ requires either $|\mathcal{Y}| = 2$ or additional isotropy/eigenvector alignment of $K_{Q^\circ} K_{Q^\circ}^*$.
3. **Extending Class C from $R \to 0^+$ to all finite $R > 0$ for $|\mathcal{X}| \ge 3, |\mathcal{Y}| = 2$:** Tested at $U = X$ on $3 \times 2$ mixture-degraded pairs; $F(X)$ is strictly smaller than $E_0(X)$ ($0.08848378 < 0.08849217$) because the $(U, Y)$ table has $|\mathcal{U}| - 1 = 2$ degrees of freedom, breaking the 1D interval-interpolation argument that holds for binary $U$.
4. **Attempting super-additive operational initial slope via shared-binning SHA on a product of a Case (i) and a Case (ii) DSBS:** Tested across 2,000 random Case (i) $\times$ Case (ii) DSBS pairs with joint product auxiliaries $U = (U_1, U_2)$ in the quadratic regime; shared-binning SHA never exceeded $\max\{s^*(P_1, Q_1), s^*(P_2, Q_2)\}$.

## Novelty Check

We searched the literature via web search for `"distributed hypothesis testing" "initial slope" OR "derivative at zero" OR "rate zero" "strong data processing"`, `"distributed hypothesis testing" "sinh" OR "tanh" "error exponent" "rate" OR "slope"`, `"distributed hypothesis testing" "tensorization" OR "product source" "error exponent" "converse"`, and `"Anantharam" "Gohari" "Kamath" "Nair" "hypothesis testing" "slope" OR "contraction"`, and reviewed all prior attempts in `attempts/distributed-hypothesis-testing-exponent/`.

- For testing against independence ($Q = P_X \times P_Y$), the initial slope $s^* = \eta_{\mathrm{KL}}(P_X, P_{Y|X})$ and its local $\chi^2$ lower bound $\rho_m^2(X; Y)$ are classical (Ahlswede–Csiszár 1986; Anantharam–Gohari–Kamath–Nair 2013).
- The conditional-rate Han upper bound $E^* \le E_{\mathrm{cond}}$ and the copy-lemma excess-rate converse appear in Wen–Gohari–Wigger (arXiv:2608.23465v3, Theorems 2.2, 2.4, 3.5(i)), proved there via variational duality and telescoping; here we give a 12-line direct primal coupling construction that also yields exact multi-source tensorization of $E_{\mathrm{cond}}$.
- To our knowledge, the general-alphabet zero-rate slope framework (single-posterior formulas for $s_{\mathrm{Han}}, s_{\mathrm{cond}}, s_{\mathrm{SHA}}^{\mathrm{rare}}$, the exact $s_{\mathrm{SHA}}$ slope formula, the spectral operator expansion $\sigma_{\mathrm{Han}}, \sigma_{\mathrm{cond}}$ and strict-positivity dichotomy, the unconditional Class C $k \times 2$ exact slope, exact tensorization of $E_{\mathrm{cond}}, s_{\mathrm{cond}}, \sigma_{\mathrm{cond}}$ vs. non-tensorization of $s_{\mathrm{Han}}$, and the closed-form hyperbolic DSBS formulas $\tanh^2(\theta_P - \theta_Q)$ and $\sinh^2(\theta_Q - \theta_P)$ via rational envelope factorizations) has not appeared in the cited literature.

## What Remains Open

1. **Exact zero-rate slope $s^*(P, Q)$ for general finite alphabets:** Does $s^*(P, Q)$ admit a single-letter characterization for all full-support $(P, Q)$? In particular, is $s^*(P, Q) = s_{\mathrm{SHA}}(P, Q)$ for all general-alphabet pairs, or can Kochman–Wang (2023) / Watanabe (2022) improvements strictly beat $s_{\mathrm{SHA}}(P, Q)$ already at $R \to 0^+$?
2. **Operational tensorization of $s^*(P_1 \otimes P_2, Q_1 \otimes Q_2)$ in mixed regimes:** Claim 4 proves $s^*(P_1 \otimes P_2, Q_1 \otimes Q_2) = \max\{s^*(P_1, Q_1), s^*(P_2, Q_2)\}$ whenever both factors saturate $s_{\mathrm{cond}}$, and the same holds if both satisfy the copy-lemma condition (Class B, since reversible contractions tensorize!). Does $s^*(P_1 \otimes P_2, Q_1 \otimes Q_2) = \max\{s^*(P_1, Q_1), s^*(P_2, Q_2)\}$ hold for *every* pair of independent sources (including Case (i) $\times$ Case (ii) products), or can joint coding achieve a strictly super-additive zero-rate slope?
3. **Unconditional Case (iii) converse at $R \to 0^+$:** Can $s^*(P, Q) = s_{\mathrm{Han}}(P, Q)$ for binary Case (iii) ($\ell_P \ell_Q < 0$) be proved directly at $R \to 0^+$ by a simpler argument than the full-rate two-telescope auxiliary-receiver converse of Wen–Gohari–Wigger?
4. **Full Lean 4 formalization:** Formalizing either the frozen binary `Statement` or the self-contained primal coupling converse and spectral bounds in `lean/InfoTheory/`.

## References

- Prior attempts consulted:
  - `2026-11-28-claude-opus-5-5-binary-claim-survey.md`
  - `2026-11-28-claude-opus-5-5-second-opinion.md`
  - `2026-12-02-codex-open-network.md`
  - `2026-12-03-codex-attack-dht.md`
  - `2026-12-05-sol-lit-audit.md`
  - `2026-12-06-claude-opus-5-5-check-han-class-criterion.md`
- R. Ahlswede and I. Csiszár, "Hypothesis testing with communication constraints," *IEEE Trans. Inf. Theory*, vol. 32, no. 4, pp. 533–542, 1986.
- T. S. Han, "Hypothesis testing with multiterminal data compression," *IEEE Trans. Inf. Theory*, vol. 33, no. 6, pp. 759–772, 1987.
- H. M. H. Shalaby and A. Papamarcou, "Multiterminal detection with zero-rate data compression," *IEEE Trans. Inf. Theory*, vol. 38, no. 2, pp. 254–267, 1992.
- H. Shimokawa, T. S. Han, and S. Amari, "Error bound of hypothesis testing with data compression," *Proc. IEEE ISIT*, p. 114, 1994.
- V. Anantharam, A. Gohari, S. Kamath, and C. Nair, "On maximal correlation, hypercontractivity, and the data processing inequality studied by Erkip and Cover," arXiv:1304.6133, 2013.
- S. Watanabe, "On sub-optimality of random binning for distributed hypothesis testing," arXiv:2201.13005, 2022.
- Y. Kochman and L. Wang, "Improved random-binning exponent for distributed hypothesis testing," arXiv:2306.14499, 2023.
- Z. Wen, A. Gohari, and M. Wigger, "Exact rate exponent tradeoff for new classes of distributed hypothesis testing problems," arXiv:2608.23465 (v3, 19 Oct 2026), unrefereed.
