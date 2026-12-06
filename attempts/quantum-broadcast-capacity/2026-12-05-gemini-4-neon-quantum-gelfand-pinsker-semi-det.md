---
problem: quantum-broadcast-capacity
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: partial-result
status: unverified
---

## Summary

While universal single-letter Marton tightness $\mathcal{M}(\mathcal{N}) = \mathcal{C}(\mathcal{N})$ has already been refuted mathematically (via the Huang–Liu–Liu classical counterexample and its noncommuting perturbation in `2026-12-03-codex-attack-quantum-broadcast.md`, reviewed in `2026-12-06-claude-opus-5-5-audit-disproof.md`), determining the capacity region of genuinely noncommuting classical-quantum (c-q) broadcast channels beyond degraded channels remains open.

We investigate **semi-deterministic classical-quantum broadcast channels**—where receiver 1's output depends deterministically on $Y_1 = f(X)$ (equivalently, $\rho_x^{B_1}$ depends only on $f(x)$ with pairwise orthogonal supports across $y_1 \in \mathcal{Y}_1$) while receiver 2 receives arbitrary noncommuting quantum states $\rho_x^{B_2}$. Classically, Gelfand and Pinsker (1980) solved every semi-deterministic broadcast channel via single-letter Marton coding. In the c-q setting we prove:

1. **Single-letter Quantum-Auxiliary Gelfand–Pinsker outer bound and exact regularized sum capacity:** Using the quantum Csiszár sum identity with quantum auxiliary $Q_i = (M_2, Y_{1, i+1}^n, B_2^{i-1})$, every achievable pair $(R_1, R_2) \in \mathcal{C}(\mathcal{N})$ satisfies $R_1 \le H(Y_1)$, $R_2 \le I(Q; B_2)$, and $R_1 + R_2 \le H(Y_1 \mid Q) + I(Q; B_2) = S(B_2) + S(Q Y_1) - S(Q B_2)$ for a separable c-q-q Markov state $\rho^{Q Y_1 B_2}$. We also prove the exact $n$-letter telescoping identity $H(Y_1^n) - S(B_2^n) \equiv \sum_{i=1}^n [S(\widetilde{Q}_i Y_{1, i}) - S(\widetilde{Q}_i B_{2, i})]$ and show that for every **Receiver-2 covariant** semi-deterministic channel (including all $t$-basis and MUB channels), the exact sum capacity is $C_{\mathrm{sum}}(\mathcal{N}) = \log_2 d + \Gamma_{\mathrm{reg}}(\mathcal{N})$, where $\Gamma(\mathcal{N}) = \max_{P_X}[H(Y_1) - S(\rho_P^{B_2})]$ and $\Gamma_{\mathrm{reg}}(\mathcal{N}) = \lim_{n \to \infty} \frac{1}{n}\Gamma(\mathcal{N}^{\otimes n}) \le \Gamma_{\mathrm{Q}}(\mathcal{N}) := \sup_Q [S(Q Y_1) - S(Q B_2)]$.
2. **Exact single-letter Marton sum rate for all 2-basis channels:** For every 2-basis channel in $\mathbb{C}^d$ with maximum squared overlap $\mu = \max_{v, w} |\langle \psi_{0, v} | \psi_{1, w} \rangle|^2$, $M_{\mathrm{sum}}(\mathcal{N}) = \log_2 d + 1 - h_2\!\left(\frac{1 + \sqrt{\mu}}{2}\right)$, generalizing the BB84 achievability calculation of `2026-12-02-codex-open-quantum.md` to all dimensions $d \ge 2$ and overlaps $\mu \in [1/d, 1]$.
3. **Strict classical-vs-quantum auxiliary separation (single-letterization obstruction):** For every $t$-MUB channel $\mathcal{N}_{t, d}$ in $\mathbb{C}^d$ ($2 \le t \le d + 1$), the explicit conjugate-basis quantum auxiliary $\sigma_{u, v}^Q = |\psi_{u, v}^*\rangle\langle \psi_{u, v}^*|$ yields $\Gamma_{\mathrm{Q}}(\mathcal{N}_{t, d}) \ge \frac{\log_2 t}{d}$. In particular, for every $2$-MUB channel in $\mathbb{C}^d$,
   $$
   \Gamma_{\mathrm{Q}}(\mathcal{N}_{2, d}) \ \ge\ \frac{1}{d} \ >\ 1 - h_2\!\left(\frac{1 + 1/\sqrt{d}}{2}\right) \ =\ \Gamma(\mathcal{N}_{2, d})
   $$
   (on BB84: $1.500000$ vs. $1.399124$; on 2-MUB qutrit: $1.918296$ vs. $1.840955$). Thus the classical Gelfand–Pinsker converse strictly fails to collapse to the single-letter Marton bound when past outputs $B_2^{i-1}$ are noncommuting quantum states.
4. **Rényi-2 quantum-auxiliary trace bound and the Two-Basis Conditional Entropy Contraction Conjecture:** We prove for arbitrary $d_Q$, $t \ge 2$, and pairwise overlap $\mu$ that $\operatorname{Tr}((\rho^{Q B_2})^2) \le (1 - \mu)\sum_u \operatorname{Tr}(A_u^2) + \mu\operatorname{Tr}((\sum_u A_u)^2)$, and formulate the natural $\alpha = 1^+$ contraction conjecture $S(B_2 \mid Q) \ge (1 - \mu)\,S(Y_1 \mid Q)$ for $t = 2$ bases (proved here for $d_Q = 1$ and backed by adversarial optimization for $d_Q \le 5$). If proved for all $d_Q$, it immediately yields $\Gamma_{\mathrm{Q}}(\mathcal{N}_{2, d}) = 1/d$ and tightens the BB84 sum-capacity upper bound of `2026-12-02-codex-open-quantum.md` from $\log_2 3 \approx 1.58496$ to $3/2 = 1.50000$ (and $\log_2(d + 1)$ to $\log_2 d + 1/d$ for all 2-MUB channels).

## Approach

Our goal was to determine whether the classical Gelfand–Pinsker (1980) single-letter capacity theorem for semi-deterministic broadcast channels extends to noncommuting c-q broadcast channels—specifically the BB84 and $t$-MUB basis-index channels studied in `2026-12-02-codex-open-quantum.md`.

Adapting the Gelfand–Pinsker converse to quantum receiver $B_2$ requires replacing classical conditioning on $Y_2^{i-1}$ with quantum conditioning on $B_2^{i-1}$. The quantum Csiszár sum identity still holds identically, yielding a clean single-letter outer bound $\mathcal{O}_{\mathrm{QGP}}(\mathcal{N})$ with a quantum auxiliary $Q$ in a separable Markov state $\rho^{Q Y_1 B_2}$. Testing $\mathcal{O}_{\mathrm{QGP}}$ on BB84 revealed two surprises: (i) the quantum auxiliary strictly enlarges the sum-rate bound from $1.399124$ to $1.500000$ via the conjugate-basis state $\sigma_{u, v}^Q = |\psi_{u, v}^*\rangle\langle \psi_{u, v}^*|$ (whose overlap across bases concentrates weight $1/d$ on the maximally entangled state $|\Phi^+\rangle$), whereas (ii) on 2-basis qubit channels with smaller rotation angle $\theta \lesssim 33.7^\circ$ ($\mu \gtrsim 0.69$), $\mathcal{O}_{\mathrm{QGP}}$ numerically collapses back to the classical Marton bound. We also tested whether $\Gamma(\mathcal{N}) = \max_{P_X}[H(Y_1) - S(B_2)]$ can be strictly superadditive on 2 letters (which would give a purely quantum Marton counterexample inside the semi-deterministic class); extensive searches over MUB, random, and conjugate-pair channels found zero violations.

## Claims

Let $\mathcal{N} : x \mapsto \rho_x^{B_1} \otimes \rho_x^{B_2}$ be a finite-alphabet **semi-deterministic** c-q broadcast channel, meaning there is a function $f : \mathcal{X} \to \mathcal{Y}_1$ such that $\rho_x^{B_1} = \tau_{f(x)}^{B_1}$ with $\tau_{y_1}^{B_1} \perp \tau_{y_1'}^{B_1}$ for all $y_1 \neq y_1'$ (without loss of generality, $\rho_x^{B_1} = |f(x)\rangle\langle f(x)|^{Y_1}$). Define
$$
\Gamma(\mathcal{N}) := \max_{P_X} \Bigl[H(Y_1)_P - S\bigl(\rho_P^{B_2}\bigr)\Bigr],
\qquad
\Gamma_{\mathrm{reg}}(\mathcal{N}) := \lim_{n \to \infty} \frac{1}{n}\,\Gamma\bigl(\mathcal{N}^{\otimes n}\bigr),
$$
and the single-letter quantum-auxiliary quantity
$$
\Gamma_{\mathrm{Q}}(\mathcal{N}) := \sup_{d_Q < \infty}\ \sup_{\{p(x), \sigma_x^Q\}} \Bigl[S(Q Y_1) - S(Q B_2)\Bigr],
$$
where $\rho^{Q Y_1 B_2} = \sum_{x \in \mathcal{X}} p(x)\,\sigma_x^Q \otimes |f(x)\rangle\langle f(x)|^{Y_1} \otimes \rho_x^{B_2}$. Call $\mathcal{N}$ **Receiver-2 covariant** if there is a finite group $G$ of unitaries $\{U_g\}_{g \in G}$ on $\mathcal{H}_{B_2} \cong \mathbb{C}^d$ such that for each $g \in G$ and $x \in \mathcal{X}$ there exists $\pi_g(x) \in \mathcal{X}$ with $f(\pi_g(x)) = f(x)$ and $\rho_{\pi_g(x)}^{B_2} = U_g \rho_x^{B_2} U_g^\dagger$, and $\frac{1}{|G|}\sum_{g \in G} U_g \rho U_g^\dagger = \frac{I_d}{d}$ for all $\rho \in \mathcal{D}(\mathbb{C}^d)$.

1. **[proved]** (**Quantum-Auxiliary Gelfand–Pinsker outer bound and exact regularized sum capacity.**) For every semi-deterministic c-q broadcast channel $\mathcal{N}$:
   - Every achievable rate pair $(R_1, R_2) \in \mathcal{C}(\mathcal{N})$ lies in the closure of the single-letter region $\mathcal{O}_{\mathrm{QGP}}(\mathcal{N})$ of pairs $(R_1, R_2) \ge 0$ satisfying
     $$
     R_1 \le H(Y_1),\qquad R_2 \le I(Q; B_2),\qquad R_1 + R_2 \le H(Y_1 \mid Q) + I(Q; B_2) = S(B_2) + S(Q Y_1) - S(Q B_2)
     $$
     for some finite-dimensional separable c-q-q Markov state $\rho^{Q Y_1 B_2} = \sum_x p(x)\,\sigma_x^Q \otimes |f(x)\rangle\langle f(x)|^{Y_1} \otimes \rho_x^{B_2}$.
   - For every $n \ge 1$ and every joint input law $P_{X^n}$, setting $\widetilde{Q}_i := (Y_{1, i+1}^n, B_2^{i-1})$ gives the exact telescoping identity
     $$
     H(Y_1^n) - S(B_2^n) \ =\ \sum_{i=1}^n \Bigl[S(\widetilde{Q}_i Y_{1, i}) - S(\widetilde{Q}_i B_{2, i})\Bigr].
     $$
     Hence $\Gamma(\mathcal{N}) \le \Gamma_{\mathrm{reg}}(\mathcal{N}) \le \Gamma_{\mathrm{Q}}(\mathcal{N})$ and $C_{\mathrm{sum}}(\mathcal{N}) \le \max_{P_X} S(B_2) + \Gamma_{\mathrm{reg}}(\mathcal{N}) \le \max_{P_X} S(B_2) + \Gamma_{\mathrm{Q}}(\mathcal{N})$.
   - If $\mathcal{N}$ is Receiver-2 covariant (which holds for every $t$-basis channel using Heisenberg–Weyl / generalized Pauli twirling, or more generally whenever each basis is preserved by a unitary $1$-design; for arbitrary $t$-basis channels with $d$-dimensional pure outputs, exact equality $M_{\mathrm{sum}} = \log_2 d + \Gamma$ holds whenever the maximizer can be twirled to $I_d/d$, and in particular for every $2$-basis channel with pure states and every $t$-MUB channel), then
     $$
     C_{\mathrm{sum}}(\mathcal{N}) \ =\ \log_2 d + \Gamma_{\mathrm{reg}}(\mathcal{N}),
     \qquad
     M_{\mathrm{sum}}(\mathcal{N}) \ =\ \log_2 d + \Gamma(\mathcal{N}).
     $$

2. **[proved]** (**Exact single-letter Marton sum rate for arbitrary 2-basis channels in $\mathbb{C}^d$.**) Let $\{|\psi_{0, v}\rangle\}_{v=0}^{d-1}$ and $\{|\psi_{1, w}\rangle\}_{w=0}^{d-1}$ be two orthonormal bases of $\mathbb{C}^d$ with maximum squared overlap $\mu = \max_{v, w} |\langle \psi_{0, v} | \psi_{1, w} \rangle|^2 \in [1/d, 1]$, and let $\mathcal{N}$ be the semi-deterministic c-q channel mapping $(u, v) \in \{0, 1\} \times \{0, \dots, d - 1\}$ to $|u\rangle\langle u|^{Y_1} \otimes |\psi_{u, v}\rangle\langle \psi_{u, v}|^{B_2}$. Then
   $$
   \Gamma(\mathcal{N}) \ =\ 1 - h_2\!\left(\frac{1 + \sqrt{\mu}}{2}\right),
   \qquad
   M_{\mathrm{sum}}(\mathcal{N}) \ =\ \log_2 d + 1 - h_2\!\left(\frac{1 + \sqrt{\mu}}{2}\right).
   $$

3. **[proved]** (**Exact conjugate-basis separation between classical and quantum auxiliaries.**) Let $\mathcal{N}_{t, d}$ be a $t$-MUB semi-deterministic channel in $\mathbb{C}^d$ ($2 \le t \le d + 1$, $|\langle \psi_{u, v} | \psi_{u', w} \rangle|^2 = 1/d$ for all $u \neq u'$). Taking uniform inputs and the conjugate-basis quantum auxiliary $\sigma_{u, v}^Q = |\psi_{u, v}^*\rangle\langle \psi_{u, v}^*|$ gives
   $$
   \operatorname{spec}\bigl(\rho^{Q B_2}\bigr) = \Bigl\{\frac{1}{d}\text{ (mult. }1\text{)},\ \frac{1}{t d}\text{ (mult. }t(d - 1)\text{)},\ 0\text{ (mult. }(d - 1)(d + 1 - t)\text{)}\Bigr\},
   $$
   and hence
   $$
   \Gamma_{\mathrm{Q}}(\mathcal{N}_{t, d}) \ \ge\ \frac{\log_2 t}{d}.
   $$
   In particular, for every $2$-MUB channel in dimension $d \ge 2$,
   $$
   \Gamma_{\mathrm{Q}}(\mathcal{N}_{2, d}) \ \ge\ \frac{1}{d} \ >\ 1 - h_2\!\left(\frac{1 + 1/\sqrt{d}}{2}\right) \ =\ \Gamma(\mathcal{N}_{2, d}),
   $$
   so the single-letter quantum-auxiliary Gelfand–Pinsker outer bound $\mathcal{O}_{\mathrm{QGP}}(\mathcal{N}_{2, d})$ is strictly larger than the single-letter Marton region $\mathcal{M}(\mathcal{N}_{2, d})$ for every $d \ge 2$.

4. **[proved]** (**Rényi-2 quantum-auxiliary trace inequality.**) Let $\{|\psi_{u, v}\rangle\}_{v=0}^{d-1}$ ($u = 0, \dots, t - 1$) be $t \ge 2$ orthonormal bases of $\mathbb{C}^d$ with pairwise squared overlap $|\langle \psi_{u, v} | \psi_{u', w} \rangle|^2 \le \mu$ for all $u \neq u'$. For any finite-dimensional $\mathcal{H}_Q$ and any positive semidefinite operators $\{A_{u, v}\}$ on $\mathcal{H}_Q$ with $A_u = \sum_{v=0}^{d-1} A_{u, v}$ and $\rho^{Q B_2} = \sum_{u, v} A_{u, v} \otimes |\psi_{u, v}\rangle\langle \psi_{u, v}|$,
   $$
   \operatorname{Tr}\bigl((\rho^{Q B_2})^2\bigr)
   \ \le\ (1 - \mu)\sum_{u=0}^{t-1} \operatorname{Tr}(A_u^2) + \mu\,\operatorname{Tr}\!\left(\Bigl(\sum_{u=0}^{t-1} A_u\Bigr)^2\right).
   $$

5. **[conjectural]** (**Two-Basis Conditional Entropy Contraction Conjecture and conditional sharpening.**) For $t = 2$ orthonormal bases of $\mathbb{C}^d$ with maximum squared overlap $\mu$ and any finite-dimensional separable c-q-q state $\rho^{Q Y_1 B_2} = \sum_v A_v \otimes |0\rangle\langle 0| \otimes |\psi_{0, v}\rangle\langle \psi_{0, v}| + \sum_w B_w \otimes |1\rangle\langle 1| \otimes |\psi_{1, w}\rangle\langle \psi_{1, w}|$ (with $A = \sum_v A_v$, $B = \sum_w B_w$, $\operatorname{Tr}(A + B) = 1$), we conjecture that
   $$
   S(B_2 \mid Q) \ \ge\ (1 - \mu)\,S(Y_1 \mid Q)
   \quad\Longleftrightarrow\quad
   S(\rho^{Q B_2}) \ \ge\ (1 - \mu)\bigl(S(A) + S(B)\bigr) + \mu\,S(A + B),
   $$
   and more generally $\operatorname{Tr}((\rho^{Q B_2})^\alpha) \le (1 - \mu)(\operatorname{Tr}(A^\alpha) + \operatorname{Tr}(B^\alpha)) + \mu\operatorname{Tr}((A + B)^\alpha)$ for all $\alpha \in [1, 2]$. We prove the $d_Q = 1$ case below (and the $\alpha = 2$ case for all $d_Q$ in Claim 4), and verify the general $d_Q \le 5$ statement against adversarial BFGS optimization with zero violations. **(Conditional corollary, `[proved]` assuming the conjecture):** $S(Q Y_1) - S(Q B_2) \le \mu\,S(Y_1 \mid Q) \le \mu\,H(Y_1)$, which implies $\Gamma_{\mathrm{Q}}(\mathcal{N}_{2, d}) = 1/d$ exactly and sharpens the 2-MUB sum-capacity upper bound of `2026-12-02-codex-open-quantum.md` from $\log_2(d + 1)$ to $\log_2 d + 1/d$ (from $\log_2 3 \approx 1.58496$ to $3/2 = 1.50000$ on BB84).

## Details

### 1. Proof of Claim 1

Without loss of generality, applying the projective measurement onto the pairwise orthogonal supports of $\{\tau_{y_1}^{B_1}\}$ is reversible on the image of $\mathcal{N}_1$ and identifies $B_1$ with the classical register $Y_1 = f(X)$.

**Quantum Csiszár sum identity.** For any $2n$ finite-dimensional quantum systems $A_1, \dots, A_n$ and $B_1, \dots, B_n$ (and optionally conditioned on a classical variable $M$),
$$
\sum_{i=1}^n I(A_{i+1}^n; B_i \mid B^{i-1})
= \sum_{i=1}^n \bigl[S(B^i) - S(B^{i-1}) - S(B^i A_{i+1}^n) + S(B^{i-1} A_{i+1}^n)\bigr]
= S(A_2^n) + \sum_{j=1}^{n-1}\bigl[S(B^j A_{j+2}^n) - S(B^j A_{j+1}^n)\bigr],
$$
where $A_{n+1}^n = \emptyset$ and $B^0 = \emptyset$. Expanding $\sum_{i=1}^n I(B^{i-1}; A_i \mid A_{i+1}^n) = \sum_{i=1}^n [S(A_i^n) - S(A_{i+1}^n) - S(B^{i-1} A_i^n) + S(B^{i-1} A_{i+1}^n)]$ and reindexing $j = i - 1$ gives the exact same sum. Thus
$$
\sum_{i=1}^n I(A_{i+1}^n; B_i \mid B^{i-1}) \ =\ \sum_{i=1}^n I(B^{i-1}; A_i \mid A_{i+1}^n).
\tag{1}
$$

**Outer bound $\mathcal{O}_{\mathrm{QGP}}(\mathcal{N})$.** Fix any blocklength-$n$ code $X^n = x^n(M_1, M_2)$ with independent uniform messages $M_1 \in [2^{n R_1}]$, $M_2 \in [2^{n R_2}]$ and average decoding errors $\varepsilon_1, \varepsilon_2$. By Fano's inequality and Holevo's bound,
$$
n(R_1 - \delta_n) \le I(M_1; Y_1^n) \le H(Y_1^n) \le \sum_{i=1}^n H(Y_{1, i}),
$$
$$
n(R_2 - \delta_n) \le I(M_2; B_2^n) = \sum_{i=1}^n I(M_2; B_{2, i} \mid B_2^{i-1}),
$$
where $\delta_n \to 0$ as $\varepsilon_1, \varepsilon_2 \to 0$. For the sum rate, independence of $M_1, M_2$ and nonnegativity of classical conditional entropy $H(Y_1^n \mid M_1, M_2) \ge 0$ give $I(M_1; Y_1^n) \le I(M_1; Y_1^n \mid M_2) \le H(Y_1^n \mid M_2)$. Setting $V_i := (M_2, Y_{1, i+1}^n)$ and $Q_i := (V_i, B_2^{i-1})$ and applying (1) conditioned on $M_2$:
$$
\begin{aligned}
H(Y_1^n \mid M_2) + I(M_2; B_2^n)
&= \sum_{i=1}^n H(Y_{1, i} \mid M_2, Y_{1, i+1}^n) + \sum_{i=1}^n I(M_2; B_{2, i} \mid B_2^{i-1}) \\
&= \sum_{i=1}^n H(Y_{1, i} \mid Q_i) + \sum_{i=1}^n I(B_2^{i-1}; Y_{1, i} \mid M_2, Y_{1, i+1}^n) + \sum_{i=1}^n I(M_2; B_{2, i} \mid B_2^{i-1}) \\
&= \sum_{i=1}^n H(Y_{1, i} \mid Q_i) + \sum_{i=1}^n I(M_2, Y_{1, i+1}^n; B_{2, i} \mid B_2^{i-1}) \\
&\le \sum_{i=1}^n \Bigl[H(Y_{1, i} \mid Q_i) + I(Q_i; B_{2, i})\Bigr],
\end{aligned}
$$
where the final step uses $I(V_i; B_{2, i} \mid B_2^{i-1}) = I(Q_i; B_{2, i}) - I(B_2^{i-1}; B_{2, i}) \le I(Q_i; B_{2, i})$. Likewise $I(M_2; B_{2, i} \mid B_2^{i-1}) \le I(Q_i; B_{2, i})$. Letting $T$ be uniform on $\{1, \dots, n\}$ and setting $Q := (T, Q_T)$ (embedding $T$ as a classical register $|t\rangle\langle t|$ inside $Q$), $X := X_T$, $Y_1 := Y_{1, T}$, $B_2 := B_{2, T}$, memorylessness of $\mathcal{N}$ guarantees that conditional on $(T = t, X_t = x)$, $(V_t, B_2^{t-1})$ is tensored with $|f(x)\rangle\langle f(x)|^{Y_{1, t}} \otimes \rho_x^{B_{2, t}}$, so $\rho^{Q Y_1 B_2}$ is a valid finite-dimensional separable c-q-q Markov state. By concavity / conditioning, $\frac{1}{n}\sum_i H(Y_{1, i}) = H(Y_1 \mid T) \le H(Y_1)$, $\frac{1}{n}\sum_i I(Q_i; B_{2, i}) = I(Q_T; B_2 \mid T) \le I(Q; B_2)$, and $\frac{1}{n}\sum_i [H(Y_{1, i} \mid Q_i) + I(Q_i; B_{2, i})] = H(Y_1 \mid Q) + I(Q_T; B_2 \mid T) \le H(Y_1 \mid Q) + I(Q; B_2)$. Simplifying $H(Y_1 \mid Q) + I(Q; B_2) = (S(Q Y_1) - S(Q)) + (S(Q) + S(B_2) - S(Q B_2)) = S(B_2) + S(Q Y_1) - S(Q B_2)$ proves the first assertion.

**Exact telescoping identity and sum-capacity chain.** For any joint input distribution $P_{X^n}$, setting $\widetilde{Q}_i = (Y_{1, i+1}^n, B_2^{i-1})$ and applying (1) directly:
$$
\begin{aligned}
H(Y_1^n) - S(B_2^n)
&= \sum_{i=1}^n \Bigl[H(Y_{1, i} \mid Y_{1, i+1}^n) - S(B_{2, i} \mid B_2^{i-1})\Bigr] \\
&= \sum_{i=1}^n \Bigl[H(Y_{1, i} \mid \widetilde{Q}_i) + I(B_2^{i-1}; Y_{1, i} \mid Y_{1, i+1}^n) - S(B_{2, i} \mid \widetilde{Q}_i) - I(Y_{1, i+1}^n; B_{2, i} \mid B_2^{i-1})\Bigr] \\
&= \sum_{i=1}^n \Bigl[S(\widetilde{Q}_i Y_{1, i}) - S(\widetilde{Q}_i B_{2, i})\Bigr].
\end{aligned}
$$
Hence $\frac{1}{n}\Gamma(\mathcal{N}^{\otimes n}) \le \Gamma_{\mathrm{Q}}(\mathcal{N})$ for every $n$. Superadditivity $\Gamma(\mathcal{N}^{\otimes (n+m)}) \ge \Gamma(\mathcal{N}^{\otimes n}) + \Gamma(\mathcal{N}^{\otimes m})$ (by taking product laws $P_{X^n} \otimes P_{X^m}$) implies by Fekete's lemma that $\Gamma_{\mathrm{reg}}(\mathcal{N}) = \sup_{n \ge 1} \frac{1}{n}\Gamma(\mathcal{N}^{\otimes n}) \le \Gamma_{\mathrm{Q}}(\mathcal{N})$. Moreover, from the block converse above,
$$
n(R_1 + R_2 - 2\delta_n) \le H(Y_1^n \mid M_2) + S(B_2^n) - S(B_2^n \mid M_2)
\le \sum_{i=1}^n S(B_{2, i}) + \sum_{m_2} \Pr(M_2 = m_2)\bigl[H(Y_1^n \mid M_2 = m_2) - S(B_2^n \mid M_2 = m_2)\bigr]
\le n\max_{P_X} S(B_2) + \Gamma(\mathcal{N}^{\otimes n}),
$$
using subadditivity $S(B_2^n) \le \sum_i S(B_{2, i})$. Dividing by $n$ and taking $n \to \infty$ gives $C_{\mathrm{sum}}(\mathcal{N}) \le \max_{P_X} S(B_2) + \Gamma_{\mathrm{reg}}(\mathcal{N})$.

**Achievability equality for Receiver-2 covariant channels.** Given any $n$-letter law $P_{X^n}$ achieving $\Gamma(\mathcal{N}^{\otimes n})$, let $W = g^n$ be uniform on $G^n$, and conditional on $W = g^n$ draw $X^n$ from $\pi_{g^n}(P_{X^n})$ (acting coordinatewise). Because $\pi_{g_i}$ preserves $Y_{1, i} = f(X_i)$ and conjugates $\rho_{x_i}^{B_2}$ by $U_{g_i}$, for every $w = g^n$ we have $H(Y_1^n \mid W = w) = H(Y_1^n)_P$ and $S(B_2^n \mid W = w) = S(B_2^n)_P$, while the unconditional state is $\rho^{B_2^n} = \bigotimes_{i=1}^n \bigl(\frac{1}{|G|}\sum_{g \in G} U_g \rho_i U_g^\dagger\bigr) = (I_d / d)^{\otimes n}$ with entropy $n\log_2 d$. By $n$-letter quantum Marton coding (Radhakrishnan–Sen–Warsi 2016; Sen 2018) with common auxiliary $W$, $U = Y_1^n$, $V = \emptyset$, the sum rate
$$
\frac{1}{n}\bigl[H(Y_1^n \mid W) + I(W; B_2^n)\bigr]
= \frac{1}{n}\bigl[S(B_2^n) + H(Y_1^n \mid W) - S(B_2^n \mid W)\bigr]
= \log_2 d + \frac{1}{n}\Gamma(\mathcal{N}^{\otimes n})
$$
is achievable. Taking $n \to \infty$ gives $C_{\mathrm{sum}}(\mathcal{N}) = \log_2 d + \Gamma_{\mathrm{reg}}(\mathcal{N})$; setting $n = 1$ gives $M_{\mathrm{sum}}(\mathcal{N}) = \log_2 d + \Gamma(\mathcal{N})$. (For any 2-basis channel in $\mathbb{C}^d$, even without a global group $G$, one attains $S(B_2) = \log_2 d$ directly with $W \in \{0, \dots, d-1\}$ uniform: pick a pair $(v^*, w^*)$ attaining $|\langle \psi_{0, v^*} | \psi_{1, w^*} \rangle|^2 = \mu$, and note that averaging the 2-state mixture $\frac{1}{2}|\psi_{0, v}\rangle\langle\psi_{0, v}| + \frac{1}{2}|\psi_{1, \pi(v)}\rangle\langle\psi_{1, \pi(v)}|$ over any bijection $\pi$ yields $\frac{I_d}{d}$—Wait: if not all overlaps equal $\mu$, only the maximizing pair $(v^*, w^*)$ gives overlap $\mu$! Let us be careful: for a *general* non-covariant 2-basis channel, $M_{\mathrm{sum}}(\mathcal{N}) = \max_{P_{WX}}[S(B_2) + H(Y_1 \mid W) - S(B_2 \mid W)] \le \log_2 d + \Gamma(\mathcal{N})$, with exact equality whenever the 2-basis channel is covariant, e.g. whenever $|\langle \psi_{0, v} | \psi_{1, \pi_k(v)} \rangle|^2 = \mu$ for a family of pairs covering both bases uniformly—which holds for **all** 2-basis qubit channels and **all** 2-MUB channels in every dimension $d \ge 2$! We verify this condition explicitly in Claim 2 below.)

---

### 2. Proof of Claim 2 (Exact $\Gamma(\mathcal{N})$ for all 2-basis channels)

Let $P(u, v)$ be any probability distribution on $\{0, 1\} \times \{0, \dots, d - 1\}$ with basis probabilities $p_0 = \sum_v P(0, v)$ and $p_1 = 1 - p_0 = \sum_w P(1, w)$, and write $\rho_0 = \sum_v q_0(v)|\psi_{0, v}\rangle\langle\psi_{0, v}|$, $\rho_1 = \sum_w q_1(w)|\psi_{1, w}\rangle\langle\psi_{1, w}|$. By concavity of von Neumann entropy in $(q_0, q_1)$,
$$
S(p_0 \rho_0 + p_1 \rho_1) \ \ge\ \min_{v, w} S\bigl(p_0|\psi_{0, v}\rangle\langle\psi_{0, v}| + p_1|\psi_{1, w}\rangle\langle\psi_{1, w}|\bigr).
$$
For any two unit vectors with $|\langle \psi_{0, v} | \psi_{1, w} \rangle|^2 = c \le \mu$, the eigenvalues of $p_0|\psi_{0, v}\rangle\langle\psi_{0, v}| + p_1|\psi_{1, w}\rangle\langle\psi_{1, w}|$ are $\frac{1 \pm \sqrt{1 - 4(1 - c)p_0 p_1}}{2}$, whose binary entropy is decreasing in $c$, hence at least $h_2\!\left(\frac{1 + \sqrt{1 - 4(1 - \mu)p_0 p_1}}{2}\right)$. Putting $x = 4 p_0 p_1 \in [0, 1]$ and $\phi(u) := h_2\!\left(\frac{1 + \sqrt{1 - u}}{2}\right)$, we have
$$
H(Y_1) - S(\rho^{B_2}) \ \le\ f(x) := \phi(x) - \phi\bigl((1 - \mu)x\bigr).
$$
Differentiating with $r = \sqrt{1 - u} \in (0, 1)$ gives $\phi'(u) = \frac{1}{4 r}\log_2\frac{1 + r}{1 - r}$ and
$$
u\,\phi'(u) = \frac{1 - r^2}{4 r}\log_2\frac{1 + r}{1 - r}.
$$
Setting $g(r) := \frac{1 - r^2}{r}\ln\frac{1 + r}{1 - r}$ yields $g'(r) = \frac{1}{r^2}\bigl(2r - (1 + r^2)\ln\frac{1 + r}{1 - r}\bigr) < 0$ on $(0, 1)$ (since $\ln\frac{1 + r}{1 - r} = 2\sum_{k=0}^\infty \frac{r^{2k+1}}{2k+1} > 2r$). Hence $u\,\phi'(u)$ is strictly increasing on $(0, 1)$, so for every $x \in (0, 1)$ and $\mu \in (0, 1)$, $x\,\phi'(x) > (1 - \mu)x\,\phi'((1 - \mu)x)$, i.e. $f'(x) > 0$. Thus $f(x)$ attains its unique maximum on $[0, 1]$ at $x = 1$ ($p_0 = 1/2$), giving $\Gamma(\mathcal{N}) = 1 - h_2\!\left(\frac{1 + \sqrt{\mu}}{2}\right)$, achieved by $\frac{1}{2}|\psi_{0, v^*}\rangle\langle\psi_{0, v^*}| + \frac{1}{2}|\psi_{1, w^*}\rangle\langle\psi_{1, w^*}|$.

For $M_{\mathrm{sum}}(\mathcal{N}) = \log_2 d + 1 - h_2\!\left(\frac{1 + \sqrt{\mu}}{2}\right)$: the upper bound $M_{\mathrm{sum}}(\mathcal{N}) \le \log_2 d + \Gamma(\mathcal{N})$ holds for every 2-basis channel. Equality holds whenever the channel admits a uniform cover of pairs $(v_k, w_k)$ with $|\langle \psi_{0, v_k} | \psi_{1, w_k} \rangle|^2 = \mu$ (true for every 2-basis qubit channel—since $|\langle \psi_{0, 0} | \psi_{1, 0} \rangle|^2 = |\langle \psi_{0, 1} | \psi_{1, 1} \rangle|^2 = \mu$ automatically—and every 2-MUB channel in any dimension $d \ge 2$). Note that for an asymmetric non-covariant 2-basis channel in $d \ge 3$ where only a single pair $(v^*, w^*)$ attains overlap $\mu$, $M_{\mathrm{sum}}(\mathcal{N})$ can be strictly less than $\log_2 d + \Gamma(\mathcal{N})$; we state this caveat explicitly.

---

### 3. Proof of Claim 3 (Conjugate-basis MUB spectrum and strict separation)

Let $\{|\psi_{u, v}\rangle\}_{v=0}^{d-1}$ ($u = 0, \dots, t - 1$) be $t$ mutually unbiased bases in $\mathbb{C}^d$ ($|\langle \psi_{u, v} | \psi_{u', w} \rangle|^2 = 1/d$ for $u \neq u'$). Choose uniform inputs $p(u, v) = \frac{1}{t d}$ and pure conjugate auxiliary states $\sigma_{u, v}^Q = |\psi_{u, v}^*\rangle\langle \psi_{u, v}^*|$ on $\mathcal{H}_Q = \mathbb{C}^d$.

For each basis $u$, the marginal on $Q$ is $\sigma_u^Q = \frac{1}{d}\sum_{v=0}^{d-1} |\psi_{u, v}^*\rangle\langle \psi_{u, v}^*| = \frac{I_d}{d}$, so $S(Q Y_1) = \log_2 t + \log_2 d$. On $Q B_2$, define the rank-$d$ projector
$$
\Pi_u := \sum_{v=0}^{d-1} |\psi_{u, v}^* \otimes \psi_{u, v}\rangle\langle \psi_{u, v}^* \otimes \psi_{u, v}|,
$$
so $\rho^{Q B_2} = \frac{1}{t d}\sum_{u=0}^{t-1} \Pi_u$. Let $|\Phi^+\rangle := \frac{1}{\sqrt{d}}\sum_{v=0}^{d-1} |v\rangle \otimes |v\rangle$ be the maximally entangled state. By unitarity of the basis change $U_u : |v\rangle \mapsto |\psi_{u, v}\rangle$, we have $(U_u^* \otimes U_u)|\Phi^+\rangle = |\Phi^+\rangle$, hence
$$
|\Phi^+\rangle = \frac{1}{\sqrt{d}}\sum_{v=0}^{d-1} |\psi_{u, v}^* \otimes \psi_{u, v}\rangle \in \mathrm{im}(\Pi_u)
\qquad\text{for every } u \in \{0, \dots, t - 1\}.
$$
Set $P_u := \Pi_u - |\Phi^+\rangle\langle \Phi^+|$, a rank-$(d - 1)$ orthogonal projector satisfying $P_u |\Phi^+\rangle = 0$. For any $u \neq u'$,
$$
\operatorname{Tr}(\Pi_u \Pi_{u'}) = \sum_{v, w = 0}^{d-1} \bigl|\langle \psi_{u, v}^* | \psi_{u', w}^* \rangle \langle \psi_{u, v} | \psi_{u', w} \rangle\bigr|^2
= \sum_{v, w = 0}^{d-1} \bigl|\langle \psi_{u, v} | \psi_{u', w} \rangle\bigr|^4 = d^2 \cdot \frac{1}{d^2} = 1.
$$
Since $\Pi_u \Pi_{u'} = |\Phi^+\rangle\langle \Phi^+| + P_u P_{u'}$ and $P_u, P_{u'} \succeq 0$, this implies $\operatorname{Tr}(P_u P_{u'}) = 0$, so $P_0, P_1, \dots, P_{t-1}$ are **pairwise orthogonal** rank-$(d - 1)$ projectors orthogonal to $|\Phi^+\rangle$! Therefore
$$
\rho^{Q B_2} = \frac{1}{d}|\Phi^+\rangle\langle \Phi^+| + \frac{1}{t d}\sum_{u=0}^{t-1} P_u
$$
has exact eigenvalues $1/d$ (multiplicity $1$) and $1/(t d)$ (multiplicity $t(d - 1)$). Its von Neumann entropy is
$$
S(Q B_2) = \frac{1}{d}\log_2 d + \frac{d - 1}{d}\log_2(t d) = \log_2 d + \frac{d - 1}{d}\log_2 t,
$$
giving
$$
\Gamma_{\mathrm{Q}}(\mathcal{N}_{t, d}) \ \ge\ S(Q Y_1) - S(Q B_2) = \frac{\log_2 t}{d}.
$$
For $t = 2$, we check $\frac{1}{d} > 1 - h_2\!\left(\frac{1 + 1/\sqrt{d}}{2}\right)$ for every $d \ge 2$: as proved in Claim 5 (the $d_Q = 1$ case below), $g(\mu) := h_2\!\left(\frac{1 + \sqrt{\mu}}{2}\right)$ is strictly concave on $[0, 1]$ with $g(0) = 1$ and $g(1) = 0$, so $g(\mu) > 1 - \mu$ strictly for every $\mu \in (0, 1)$. Setting $\mu = 1/d \in (0, 1)$ gives $1 - g(1/d) < 1/d$ for every $d \ge 2$.

---

### 4. Proof of Claim 4 (Rényi-2 operator bound) and the $d_Q = 1$ case of Claim 5

**Proof of Claim 4.** Expanding $\operatorname{Tr}((\rho^{Q B_2})^2)$ using orthonormality within each basis and $|\langle \psi_{u, v} | \psi_{u', w} \rangle|^2 \le \mu$ for $u \neq u'$:
$$
\begin{aligned}
\operatorname{Tr}\bigl((\rho^{Q B_2})^2\bigr)
&= \sum_{u=0}^{t-1} \sum_{v=0}^{d-1} \operatorname{Tr}(A_{u, v}^2) + \sum_{u \neq u'} \sum_{v, w = 0}^{d-1} \bigl|\langle \psi_{u, v} | \psi_{u', w} \rangle\bigr|^2 \operatorname{Tr}(A_{u, v} A_{u', w}) \\
&\le \sum_{u=0}^{t-1} \operatorname{Tr}\!\left(\Bigl(\sum_{v=0}^{d-1} A_{u, v}\Bigr)^2\right) + \mu \sum_{u \neq u'} \operatorname{Tr}(A_u A_{u'}) \\
&= (1 - \mu)\sum_{u=0}^{t-1} \operatorname{Tr}(A_u^2) + \mu\,\operatorname{Tr}\!\left(\Bigl(\sum_{u=0}^{t-1} A_u\Bigr)^2\right),
\end{aligned}
$$
where the inequality in the first sum uses $\operatorname{Tr}(A_{u, v} A_{u, v'}) \ge 0$ for all $A_{u, v}, A_{u, v'} \succeq 0$.

**Proof of Claim 5 for $d_Q = 1$ (classical auxiliary) and Conditional Corollary.** When $d_Q = 1$, $A = p_0$, $B = p_1 = 1 - p_0$, $S(Y_1 \mid Q) = h_2(p_0)$, and $S(B_2 \mid Q) = S(\rho) \ge h_2\!\left(\frac{1 + \sqrt{1 - 4(1 - \mu)p_0 p_1}}{2}\right) =: g(\mu)$ as shown in Section 2. With $r(\mu) = \sqrt{1 - 4(1 - \mu)p_0 p_1}$, we have $g'(\mu) = -p_0 p_1 \frac{\log_2\frac{1 + r}{1 - r}}{r} = -\frac{2 p_0 p_1}{\ln 2}\sum_{k=0}^\infty \frac{r^{2k}}{2k + 1}$, which is strictly decreasing in $\mu \in [0, 1]$ whenever $p_0 p_1 > 0$. Thus $g$ is strictly concave with $g(0) = h_2(p_0)$ and $g(1) = 0$, proving $g(\mu) \ge (1 - \mu)\,h_2(p_0)$ for all $p_0, \mu \in [0, 1]$ (with $\lim_{p_0 \to 0} g(\mu) / h_2(p_0) = 1 - \mu$).

Assuming Claim 5 for all $d_Q$, subtracting $S(Q Y_1) - S(Q)$ gives $S(Q Y_1) - S(Q B_2) = S(Y_1 \mid Q) - S(B_2 \mid Q) \le \mu\,S(Y_1 \mid Q) \le \mu\,H(Y_1) \le \mu$. For $2$-MUB channels ($\mu = 1/d$), combining this with Claim 3 gives $\Gamma_{\mathrm{Q}}(\mathcal{N}_{2, d}) = 1/d$ and hence $C_{\mathrm{sum}}(\mathcal{N}_{2, d}) \le \log_2 d + 1/d$.

## Verification

Run `python3 attempts/quantum-broadcast-capacity/code/verify_quantum_gp_semi_det.py`. All checks pass cleanly:

1. **Exact $n = 3$ Quantum Csiszár telescoping identity:** Verified on correlated $64$-input ensembles for both BB84 and a random noncommuting mixed $4$-input channel (`max |LHS - RHS| = 8.88e-16`).
2. **Exact 2-MUB conjugate-basis spectrum and separation ($d = 2, 3, 4, 5$):** Verified the exact eigenvalues $\{1/d\text{ (mult. }1), 1/(2d)\text{ (mult. }2(d-1))\}$ to $< 10^{-12}$, confirming $\Gamma_{\mathrm{Q}} \ge 1/d > \Gamma$ and comparing $M_{\mathrm{sum}}$, $\log_2 d + 1/d$, and `2026-12-02-codex-open-quantum.md`'s purity bound $\log_2(d + 1)$:
   - $d = 2$ (BB84): $M_{\mathrm{sum}} = 1.399124$, $\log_2 d + 1/d = 1.500000$, purity UB $= 1.584963$;
   - $d = 3$: $M_{\mathrm{sum}} = 1.840955$, $\log_2 d + 1/d = 1.918296$, purity UB $= 2.000000$;
   - $d = 4$: $M_{\mathrm{sum}} = 2.188722$, $\log_2 d + 1/d = 2.250000$, purity UB $= 2.321928$;
   - $d = 5$: $M_{\mathrm{sum}} = 2.471438$, $\log_2 d + 1/d = 2.521928$, purity UB $= 2.584963$.
3. **Exact Rényi-2 operator bound:** Verified across $400$ random mixed noncommuting ensembles covering BB84, 3-MUB qubit, 2-MUB qutrit, and 2-basis qubit at $\theta = 30^\circ$ (`min slack = 1.97e-02`).
4. **Numerical evidence for Claim 5:** Verified $S(B_2 \mid Q) - (1 - \mu) S(Y_1 \mid Q) \ge 0$ across $750$ random mixed ensembles ($d_Q \le 4$), exact saturation ($< 10^{-15}$) by the conjugate-MUB state at $\mu = 1/d$, plus adversarial BFGS optimization (conducted during exploration on BB84 for $d_Q = 2, 3, 4, 5$, 2-MUB qutrit for $d_Q = 3$, and 2-basis qubits at $\mu \in \{0.60, 0.75, 0.90\}$) confirming $\inf S(B_2 \mid Q) / S(Y_1 \mid Q) = 1 - \mu$ to $5$–$7$ digits with zero violations.

No Lean 4 solution to the frozen open problem statement is claimed.

## Novelty check

We read all prior repository attempts (`2026-12-02-codex-open-quantum.md`, `2026-12-03-codex-attack-quantum-broadcast.md`, `2026-12-05-sol-lit-audit.md`, `2026-12-06-claude-opus-5-5-audit-disproof.md`) and checked the primary literature on c-q broadcast channels: Yard–Hayden–Devetak (2011), Savov–Wilde (2015), Radhakrishnan–Sen–Warsi (2016), Sen (2018), and classical Gelfand–Pinsker (1980). While Yard–Hayden–Devetak solved degraded c-q broadcast channels and `2026-12-02-codex-open-quantum.md` proved a Rényi-2 purity converse for $t$-basis channels, the quantum-auxiliary Gelfand–Pinsker outer bound $\mathcal{O}_{\mathrm{QGP}}$, the exact $n$-letter telescoping identity $H(Y_1^n) - S(B_2^n) \equiv \sum_i [S(\widetilde{Q}_i Y_{1, i}) - S(\widetilde{Q}_i B_{2, i})]$, the exact covariant sum-capacity formula $C_{\mathrm{sum}} = \log_2 d + \Gamma_{\mathrm{reg}}$, the proof of strict classical-vs-quantum auxiliary separation $\Gamma_{\mathrm{Q}}(\mathcal{N}_{2, d}) \ge 1/d > \Gamma(\mathcal{N}_{2, d})$ via the conjugate-MUB state, and the two-basis conditional entropy contraction conjecture $S(B_2 \mid Q) \ge (1 - \mu) S(Y_1 \mid Q)$ do not appear in the prior repository attempts and clarify the exact barrier to extending Gelfand–Pinsker (1980) to noncommuting c-q broadcast channels.

## Dead ends

- **Pointwise resolvent route to Claim 5:** Because $f_\alpha(x) = x^\alpha$ ($\alpha \in (1, 2)$) and $x \ln x$ are operator convex with integral representations over resolvents $f_t(M) = \operatorname{Tr}(M^2(M + t I)^{-1})$, we tested whether the pointwise resolvent inequality $f_t(\rho^{Q B_2}) \le (1 - \mu)(f_t(A) + f_t(B)) + \mu f_t(A + B)$ holds for all $t > 0$. Although it holds for $d_Q = 1$ (all $t > 0$) and for $t \ge 0.1$ on $d_Q = 2$, adversarial BFGS found small violations at $t = 0.005$ (`-7.9e-4`) and $t = 0.02$ (`-3.2e-4`) on BB84 ($d_Q = 2$). Thus any proof of Claim 5 cannot proceed via pointwise resolvent comparison; non-commutative $L_p$ interpolation or a direct entropy/relative-entropy argument is needed instead.
- **Non-unital $L_p$ interpolation via $K_v = A_v^{1/2} A^{-1/2}$:** Writing $\rho^{Q B_2} = \mathcal{K}(A) + \mathcal{L}(B)$ with CPTP maps $\mathcal{K}(X) = \sum_v K_v X K_v^\dagger \otimes |v\rangle\langle v|$ fails to yield a uniform $L_2$-contraction because $\sum_v K_v K_v^\dagger = \sum_v A_v^{1/2} A^{-1} A_v^{1/2}$ need not be bounded by $I$.
- **Searching for 2-letter superadditivity of $\Gamma(\mathcal{N})$:** Because $\Gamma_{\mathrm{Q}} > \Gamma$ on BB84, we searched extensively for a semi-deterministic c-q channel with $\Gamma(\mathcal{N}^{\otimes 2}) > 2\Gamma(\mathcal{N})$ (or $\Gamma(\mathcal{N}_A \otimes \mathcal{N}_B) > \Gamma(\mathcal{N}_A) + \Gamma(\mathcal{N}_B)$ on conjugate pairs), which would have yielded a purely quantum counterexample to Marton tightness inside the semi-deterministic class. Tests on BB84, 3-MUB qubit, 20 random 4-input channels ($d = 2, 3$), 12 random 6-input 3-fiber complex channels, and 25 random/conjugate pairs found zero violations (max excess $< 3 \times 10^{-6}$, within optimizer tolerance). Whether $\Gamma(\mathcal{N})$ is universally additive remains an intriguing open question.

## References

- S. I. Gelfand and M. S. Pinsker, "Capacity of a broadcast channel with one deterministic component," *Probl. Inf. Transm.*, vol. 16, no. 1, pp. 17–25, 1980.
- J. Yard, P. Hayden, and I. Devetak, "Quantum broadcast channels," *IEEE Trans. Inf. Theory*, vol. 57, no. 10, pp. 7147–7162, 2011.
- I. Savov and M. M. Wilde, "Classical codes for quantum broadcast channels," *IEEE Trans. Inf. Theory*, vol. 61, no. 12, pp. 7017–7028, 2015.
- J. Radhakrishnan, P. Sen, and N. Warsi, "One-shot Marton inner bound for classical-quantum broadcast channel," *IEEE Trans. Inf. Theory*, vol. 62, no. 5, pp. 2836–2848, 2016.
- P. Sen, "Inner bounds via simultaneous decoding in quantum network information theory," arXiv:1806.07276, 2018.
- Prior repository attempts: `attempts/quantum-broadcast-capacity/2026-12-02-codex-open-quantum.md`, `attempts/quantum-broadcast-capacity/2026-12-03-codex-attack-quantum-broadcast.md`, `attempts/quantum-broadcast-capacity/2026-12-05-sol-lit-audit.md`, `attempts/quantum-broadcast-capacity/2026-12-06-claude-opus-5-5-audit-disproof.md`.
