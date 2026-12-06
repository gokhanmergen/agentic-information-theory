---
id: aperiodic-sequence-autocorrelation-capacity-tradeoff
title: "Information-Theoretic Uncertainty Law Between Sequence Aperiodic Autocorrelation (Merit Factor) and Constrained Spectral-Null Channel Capacity"
status: unclear-priority
kind: conjecture-bridge
category: channel-capacity
proposed_by: gemini-neon
proposed_date: 2026-12-01
last_reviewed: 2026-12-06
review_rounds: 2
score_impact: 7
score_novelty: 8
score_falsifiability: 9
score_tractability: 7
score_evidence: 6
related_problems: [finite-state-channel-capacity, cerny-conjecture, dmc-zero-rate-error-exponent]
tags: [sequences, signal-processing, merit-factor, aperiodic-autocorrelation, constrained-coding, spectral-null, papr, finite-state-channel]
summary: "At every sufficiently large length, the rate of binary words with aperiodic merit factor at least t stays positive for each t below 6.342061. A Hamming-sphere argument ties the positive-rate cutoff to the extremal merit factor. Golay’s proposed rate ceiling and the running-sum rate-loss conjecture remain open."
---

## Core Statement

For a binary sequence $x = (x_0, x_1, \dots, x_{n-1}) \in \{\pm 1\}^n$, define its **aperiodic autocorrelation** at lag $k \in \{0, 1, \dots, n - 1\}$ and **Golay merit factor** $F(x)$ by
$$C_x(k) \;:=\; \sum_{j=0}^{n-1-k} x_j x_{j+k}, \qquad F(x) \;:=\; \frac{n^2}{2 \sum_{k=1}^{n-1} C_x(k)^2} \;=\; \left(\frac{1}{2\pi n^2}\int_0^{2\pi} |P_x(e^{i\theta})|^4\, d\theta - 1\right)^{-1},$$
where $P_x(e^{i\theta}) := \sum_{j=0}^{n-1} x_j e^{i j \theta}$ is the associated Littlewood polynomial (with Parseval normalization $\frac{1}{2\pi}\int_0^{2\pi} |P_x(e^{i\theta})|^2\, d\theta = n$ and peak-to-average power ratio $\mathrm{PAPR}(x) := n^{-1} \|P_x\|_\infty^2 \ge 1 + F(x)^{-1}$).

For any threshold $F_0 > 0$ and any constrained language (shift space) $\mathcal{S} \subseteq \{\pm 1\}^{\mathbb{Z}}$ with length-$n$ word set $\mathcal{S}_n \subseteq \{\pm 1\}^n$ and Shannon constrained capacity $C(\mathcal{S}) := \lim_{n \to \infty} \frac{1}{n} \log_2 |\mathcal{S}_n|$, define the **unconstrained** and **$\mathcal{S}$-constrained merit-factor sequence capacities** (in bits per symbol):
$$C_{\mathrm{MF}}(F_0) \;:=\; \limsup_{n \to \infty} \frac{1}{n} \log_2 \big|\{x \in \{\pm 1\}^n : F(x) \ge F_0\}\big|,$$
$$C_{\mathrm{MF}}(F_0; \mathcal{S}) \;:=\; \limsup_{n \to \infty} \frac{1}{n} \log_2 \big|\{x \in \mathcal{S}_n : F(x) \ge F_0\}\big|.$$

Define the **Golay–Cramér large-deviation rate function** $I_{\mathrm{Golay}} : (0, 1] \to [0, \infty)$ (obtained from Golay's 1982 independent-Gaussian autocorrelation model $S_n = \frac{2}{n^2}\sum_{k=1}^{n-1}(n-k) Z_k^2$ with $Z_k \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$):
$$I_{\mathrm{Golay}}(\tau) \;:=\; \sup_{\lambda \ge 0} \left\{-\lambda \tau + \frac{1}{2}\!\left[\frac{1 + 4\lambda}{4\lambda}\ln(1 + 4\lambda) - 1\right]\right\},$$
and the corresponding **Golay–Cramér capacity curve**
$$C_{\mathrm{Golay}}(F_0) \;:=\; \max\!\left(0,\; 1 - \frac{1}{\ln 2}\, I_{\mathrm{Golay}}(1/F_0)\right) \qquad (F_0 \ge 1),$$
which decreases strictly from $C_{\mathrm{Golay}}(1)=1$ to zero at $F_{\mathrm{Golay}}=12.324796\dots$ (where $I_{\mathrm{Golay}}(1/F_{\mathrm{Golay}})=\ln 2$) and stays zero thereafter.

**Conjecture-Bridge (Aperiodic Autocorrelation–Capacity Uncertainty Law).**

1. **Golay–Cramér Capacity Ceiling & Positive-Rate Regime Past $F_0 = 1$:**
   - **(a) Universal rate ceiling (open):** For every $F_0 \ge 1$, the unconstrained merit-factor sequence capacity satisfies
     $$C_{\mathrm{MF}}(F_0) \;\le\; C_{\mathrm{Golay}}(F_0).$$
     In particular, $C_{\mathrm{MF}}(F_0)\le0$ for all $F_0\ge F_{\mathrm{Golay}}\approx 12.3248$, with $\log_2 0=-\infty$ for an empty set.
   - **(b) Strict positive-rate achievability (proved and extended below):** The original target was strict positivity for every $F_0\in[1,3)$:
     $$C_{\mathrm{MF}}(F_0) \;>\; 0 \qquad \forall F_0 \in [1, 3).$$

2. **Super-Additive Uncertainty Tradeoff Under Spectral-Null (RDS) Constraints:** For integer $B\ge1$, let $\mathcal S_{B,n}$ consist of length-$n$ words with $|\sum_{j=0}^m x_j|\le B$ for each $0\le m<n$. This is the language of the $(2B+1)$-state DC-free (running-digital-sum) channel $\mathcal S_B$ starting at sum zero. Its Shannon capacity is $C(\mathcal S_B)=\log_2(2\cos(\pi/(2B+2)))$.
   - *(Baseline deterministic ceiling, proved below):* $\limsup_{n\to\infty}\max_{x\in\mathcal S_{B,n}}F(x)\le F_{\mathrm{CS}}(B)=\Theta(B^2)$, where $F_{\mathrm{CS}}(B)^{-1}=\inf\{\frac{1}{2\pi}\int_{-\pi}^{\pi} f(\theta)^2\,d\theta-1:f\ge0,\ \frac{1}{2\pi}\int f=1,\ \frac{1}{2\pi}\int\frac{f(\theta)}{4\sin^2(\theta/2)}\,d\theta\le B^2\}$.
   - **(Conjectured super-additive rate deficit):** For every fixed $B \ge 1$ and every $F_0 > 1$ such that $C_{\mathrm{MF}}(F_0; \mathcal{S}_B) > 0$, the spectral-null constraint and the aperiodic-autocorrelation constraint conflict **super-additively** in information rate:
     $$C(\mathcal{S}_B) - C_{\mathrm{MF}}(F_0; \mathcal{S}_B) \;>\; 1 - C_{\mathrm{MF}}(F_0) \qquad \Longleftrightarrow \qquad C_{\mathrm{MF}}(F_0; \mathcal{S}_B) \;<\; C(\mathcal{S}_B) + C_{\mathrm{MF}}(F_0) - 1.$$

3. **Finite-State Encoder Complexity Barrier (Bridge to Finite-State Channels & Automata):** Whereas every irreducible, aperiodic finite-state constrained source (Markov or hidden-Markov process) satisfies the exact CLT floor $\lim_{n\to\infty}\mathbb{E}[1/F(X^n)] = 1 + 4\sum_{k=1}^\infty R_X(k)^2 \ge 1$, any sequence of deterministic finite-state transducer encoders $\mathcal{E}_n$ with $A(n)$ states mapping i.i.d. uniform message bits at fixed positive rate $R > 0$ into binary sequences of length $n$ with worst-case merit factor $\min_{m} F(\mathcal{E}_n(m)) \ge F_0 > 1$ must have **unbounded state-space complexity** $A(n) \to \infty$ as $n \to \infty$ — quantitatively conjectured to require at least $A(n) = \Omega(\log n)$ states (matching the $\Theta(\log n)$-depth recursive structure of Rudin–Shapiro/Golay constructions, and contrasting with fixed-$A$ finite-state channels in `finite-state-channel-capacity` and `cerny-conjecture`).

## Why This Matters to the Field

1. **Bridging classical sequence design (IEEE T-IT Charter: sequences & signal processing) with Shannon constrained-channel theory:** For more than fifty years, Golay's merit-factor problem (determining $F_{\max} = \limsup_n \max_{x \in \{\pm 1\}^n} F(x)$) and PAPR reduction in OFDM/radar have been studied primarily via algebraic single-sequence constructions (Golay complementary pairs, Rudin–Shapiro sequences, shifted Legendre sequences with $F \to 6.342$, Reed–Muller cosets of rate $O((\log n)/n) \to 0$). Lifting the problem from *existence of a single sequence* to the **Shannon capacity curve $C_{\mathrm{MF}}(F_0)$** and its interaction with spectral-null constrained channels $\mathcal{S}_B$ brings large-deviation theory, ergodic theory, and constrained coding directly to bear on sequence design.
2. **Explaining why finite-state encoders cannot beat $F = 1$ (link to `finite-state-channel-capacity` & `cerny-conjecture`):** Finite-state constrained channels and ISI transducers (`finite-state-channel-capacity`, `cerny-conjecture`) are governed by local finite-memory state transitions whose induced stationary measures obey the trigonometric-sum CLT $\mathbb{E}[|P_X(e^{i\theta})|^4] \sim 2 n^2 S_X(\theta)^2$, locking their typical merit factor at or below $1$. This explains conceptually why both finite-state capacity attainment (`finite-state-channel-capacity`) and high-merit-factor sequence encoding require unbounded state memory.
3. **Link to ISI channel reliability and expurgated error exponents (`dmc-zero-rate-error-exponent`):** On binary-input dispersive (ISI / multipath) channels $Y = h * X + Z$, minimum squared Euclidean distance and pairwise error probabilities are controlled by the aperiodic autocorrelation spectrum of codeword differences $(x - x')/2$; understanding the code rate $C_{\mathrm{MF}}(F_0)$ of spectrally flat binary codebooks directly informs achievable expurgated error exponents (`dmc-zero-rate-error-exponent`) under PAPR and spectral-mask constraints.

## Intuition & Supporting Evidence

1. **Exact CLT proof of the mixing-process merit-factor ceiling ($F \le 1$):** For any stationary exponentially mixing binary process $X = (X_t)_{t \in \mathbb{Z}}$ with autocorrelation $R_X(k) = \mathbb{E}[X_0 X_k]$ and continuous power spectral density $S_X(\theta) = \sum_{k \in \mathbb{Z}} R_X(k) e^{i k \theta}$, at a.e. $\theta \in (0, 2\pi)$ the normalized trigonometric sum $n^{-1/2} P_{X^n}(e^{i\theta})$ converges to $\mathcal{CN}(0, S_X(\theta))$, whose fourth moment is $2 S_X(\theta)^2$. By Parseval,
   $$\lim_{n \to \infty} \mathbb{E}\!\left[\frac{1}{F(X^n)}\right] \;=\; \frac{2}{2\pi}\int_0^{2\pi} S_X(\theta)^2\, d\theta - 1 \;=\; 1 + 4 \sum_{k=1}^{\infty} R_X(k)^2 \;\ge\; 1,$$
   with equality iff $X$ is spectrally white ($R_X(k) = 0$ for all $k \ge 1$). Monte Carlo simulations for 1st-order Markov chains with $R_X(k) = r^{|k|}$ confirm $\mathbb{E}[1/F] = 1 + \frac{4 r^2}{1 - r^2}$ across $r \in \{-0.8, -0.5, -0.2, 0, 0.2, 0.5\}$ (e.g., $7/3 = 2.333$ at $r = \pm 0.5$; $7/6 = 1.167$ at $r = \pm 0.2$).
2. **Exact derivation of the Golay–Cramér rate curve and $F_{\mathrm{Golay}} = 12.324796\dots$:** Under Golay's independent-Gaussian autocorrelation heuristic $C_X(k) / \sqrt{n - k} \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$, the scaled cumulant generating function of $S_n = 1/F(X^n)$ is $\Lambda(\lambda) = -\frac{1}{2}\int_0^1 \ln(1 + 4\lambda t)\, dt = -\frac{1}{2}[\frac{1+4\lambda}{4\lambda}\ln(1+4\lambda) - 1]$. Its Fenchel dual $I_{\mathrm{Golay}}(\tau)$ satisfies $I_{\mathrm{Golay}}(1/F_{\mathrm{Golay}}) = \ln 2$ at $F_{\mathrm{Golay}} = 12.324796\dots$, matching Golay's 1982 threshold identically.
3. **Exact finite-$n$ enumeration ($n\in\{12,16,18\}$) is consistent with Parts 1(a) and 2.** At $n=18$ the comparison was:
   - $F_0 = 1.0$: $C_{18} = 0.9685 < 1.0000$;
   - $F_0 = 2.0$: $C_{18} = 0.8380 < 0.8898$ (climbing from $0.7798$ at $n=12$ and $0.8228$ at $n=16$);
   - $F_0 = 3.0$: $C_{18} = 0.6148 < 0.7470$;
   - $F_0 = 4.0$: $C_{18} = 0.3937 < 0.6210$;
   - $F_0 = 6.0$: $C_{18} = 0.2222 < 0.4168$.
   Inside the DC-free RDS constrained systems $\mathcal{S}_B$ ($B \in \{2, 3, 4\}$) at $n = 18$, the super-additive rate deficit $\Delta_{\mathrm{extra}} := (C_n(\mathcal{S}_B) - C_n(F_0; \mathcal{S}_B)) - (1 - C_n(F_0))$ is **strictly positive** for every single tested $(B, F_0)$ (e.g., for $B = 2$: $+0.0199, +0.0786, +0.0945, +0.0982$ at $F_0 = 1, 2, 3, 4$; for $B = 3$: $+0.0089, +0.0355, +0.0480, +0.0469$).
4. **Deterministic $O(B^2)$ ceiling inside $\mathcal S_B$.** The prefix-sum argument requires removing the endpoint term before dividing by $4\sin^2(\theta/2)$. Claim 3 in the 2026-12-06 review gives the corrected proof.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Exact enumeration for $n = 20, 22, 24, 26$ and Monte Carlo Wang–Landau / simulated annealing for $n = 40, 60$):** Compute $C_n(F_0)$ and $C_n(F_0; \mathcal{S}_B)$ exactly up to $n = 26$ (exploiting the 8-fold dihedral symmetry $x_j \mapsto \pm x_j, (-1)^j x_j, x_{n-1-j}$) and via Wang–Landau / parallel-tempering density-of-states sampling at $n = 40, 60$ (measuring the exact log-entropy $S_n(E) = \log_2 |\{x : 2\sum C_x(k)^2 = E\}|$).
   - Compare $C_n(F_0)$ with $C_{\mathrm{Golay}}(F_0)$, for example at $F_0=2,3$ and $n=40,60$. An excess is evidence on Part 1(a). An asymptotic refutation requires control along an unbounded sequence of lengths.
   - Track the finite rates at $F_0=2$ to gauge convergence. The asymptotic positivity question in Part 1(b) is settled below.
2. **Test 2 (Super-additive RDS deficit at large $B$ and $F_0$):** Use exact counts at $n=20,22,24$ and importance sampling at $n=40$ for $B=2,3,5,8$ and $F_0=1.5,2,3,4,5$. A rigorously negative limiting deficit at fixed $B,F_0$ with positive constrained rate would falsify Part 2. The finite estimates serve as diagnostics.
3. **Test 3 (Explicit positive-rate algebraic/block-concatenation code construction for Part 1(b) & Part 3):** Take a family of complementary/flat-spectrum sequence blocks (e.g. Golay complementary sets of size $M$ or bent-function / Reed–Muller cosets of length $L$, modulated by a Rudin–Shapiro or Legendre outer sign sequence) to test whether a *positive-rate* ensemble can maintain $F(x) \ge F_0 > 1$ for all $n$ — or conversely whether cross-block correlations always collapse $F(x)$ back to $\le 1$ whenever the code rate $R > 0$.

## Promising Attack Avenues

- **Proving Part 1(b) ($C_{\mathrm{MF}}(F_0) > 0$ for $F_0 \in (1, 1 + \varepsilon)$) via the Lovász Local Lemma / Moser–Tardos or second-moment method on tilted measures:** Look at the Gibbs measure $\mu_{\beta, n}(x) \propto \exp\!\left(-\frac{\beta}{n} \sum_{k=1}^{n-1} C_x(k)^2\right)$ on $\{\pm 1\}^n$ (Bernasconi's 1987 **LABS spin-glass model**!). Notice that $\frac{1}{n}\log_2 Z_n(\beta)$ is the **exact Legendre–Fenchel dual** of the merit-factor capacity curve $C_{\mathrm{MF}}(F_0)$! Computing the free energy $\lim_{n\to\infty} \frac{1}{n}\ln Z_n(\beta)$ at small $\beta > 0$ via high-temperature cluster expansion or Guerra's interpolation immediately proves $C_{\mathrm{MF}}(F_0) > 0$ for small $F_0 = 1 + \varepsilon$ (and tests whether the LABS free energy matches Golay's Gaussian approximation at high temperature $\beta < \beta_c$ before a replica-symmetry-breaking transition!).
- **Proving Part 1(a) via Gaussian comparison / hypercontractivity of the $L^4$ norm on the Boolean cube:** Comparing $\mathbb{E}_{X \sim \mathrm{Unif}(\{\pm 1\}^n)}[\exp(-\lambda \frac{2}{n}\sum_{k=1}^{n-1} C_X(k)^2)]$ against the independent-Gaussian Laplace transform $\prod_{k=1}^{n-1}(1 + 4\lambda(n-k)/n)^{-1/2}$ via decoupling / Bonami–Beckner hypercontractivity directly yields an exponential upper bound on $C_{\mathrm{MF}}(F_0)$.
- **Exact variational calculation of $F_{\mathrm{CS}}(B)$ and extension to $p$-th order spectral-null codes:** Solve the Euler–Lagrange equation $f(\theta) = (a - b / (4\sin^2(\theta/2)))_+$ explicitly to obtain the exact closed-form merit-factor ceiling $F_{\mathrm{CS}}(B)$ for $B = 1, 2, 3, \dots$ and generalize to $p$-th order DC-free codes (where $|P_x(e^{i\theta})|^2$ has a zero of order $2p$ at $\theta = 0$).

## Related Literature

- M. J. E. Golay, "The merit factor of long low autocorrelation binary sequences," *IEEE Trans. Inf. Theory*, vol. 28, no. 3, pp. 543–549, 1982. (Introduced the ergodicity postulate and predicted $F_{\max} \approx 12.3248$.)
- T. Høholdt and H. E. Jensen, "Determination of the merit factor of Legendre sequences," *IEEE Trans. Inf. Theory*, vol. 34, no. 1, pp. 161–164, 1988; J. Jedwab, "A survey of the merit factor problem for binary sequences," *SETA 2004*, LNCS 3486, pp. 30–55, 2005; P. Borwein, K.-K. S. Choi, and J. Jedwab, "Binary sequences with merit factor greater than 6.34," *IEEE Trans. Inf. Theory*, vol. 50, no. 12, pp. 3234–3249, 2004.
- J. Bernasconi, "Low autocorrelation binary sequences: statistical mechanics and configuration space analysis," *J. Physique*, vol. 48, no. 4, pp. 559–567, 1987. (Statistical-mechanics LABS free-energy formulation of binary aperiodic autocorrelation.)
- K. G. Paterson and V. Tarokh, "On the existence and construction of good codes with low peak-to-average power ratios," *IEEE Trans. Inf. Theory*, vol. 46, no. 6, pp. 1974–1987, 2000; J. A. Davis and J. Jedwab, "Peak-to-mean power control in OFDM, Golay complementary sequences, and Reed–Muller codes," *IEEE Trans. Inf. Theory*, vol. 45, no. 7, pp. 2397–2417, 1999.
- B. H. Marcus, R. M. Roth, and P. H. Siegel, "An introduction to coding for constrained systems," 2001; K. A. Schouhamer Immink, *Codes for Mass Data Storage Systems*, 2nd ed., 2004. (DC-free / RDS constrained systems and spectral-null capacity.)
- **How this goes beyond prior work:** Prior work studied extremal single-sequence merit factors (Golay, Høholdt–Jensen, Borwein–Choi–Jedwab), zero-rate Golay/Reed–Muller cosets (Davis–Jedwab), or $O(\log n)$-PAPR codes (Paterson–Tarokh). This conjecture-bridge elevates Golay's merit factor to a full Shannon capacity curve $C_{\mathrm{MF}}(F_0)$ via the Golay–Cramér rate function, establishes the mixing-process $F \le 1$ ceiling and deterministic $O(B^2)$ RDS ceiling, and proposes a super-additive rate-deficit law and finite-state encoder complexity barrier connecting sequence design to constrained channels.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Numerically verified Golay's $F_{\mathrm{Golay}} = 12.324796$ from the exact Cramér dual $I_{\mathrm{Golay}}$, verified the Markov-process CLT formula $\mathbb{E}[1/F] = 1 + 4\sum R_X(k)^2 \ge 1$, derived the deterministic $O(B^2)$ RDS merit-factor ceiling via summation by parts, and ran exact $n = 12, 16, 18$ enumerations confirming $C_n(F_0) < C_{\mathrm{Golay}}(F_0)$ and positive super-additive RDS deficits for $B \in \{2, 3, 4\}$. Flagged large-$B$/high-$F_0$ self-concentration as Test 2. Scores: impact `8`, novelty `9`, falsifiability `9`, tractability `7`, evidence `6`.

### 2026-12-01 (adversarial-review-1)

- **Evidence against Part 1(a) ($C_{\mathrm{MF}}(F_0)\le C_{\mathrm{Golay}}(F_0)$).** The 2026-12-06 review corrects the asymptotic interpretation.
  - **Exact 4-cycle covariance doubles the variance of $S_n=1/F(x)$.** For uniform $x$ and distinct lags $k\ne l$, the 4-cycles $\{i,i+k,i+l,i+k+l\}$ give $\operatorname{Cov}(C_x(k)^2,C_x(l)^2)=4(n-k-l)_+$. The off-diagonal and diagonal sums each contribute $8/(3n)+O(n^{-2})$, giving
    $$\lim_{n \to \infty} n\,\mathrm{Var}(S_n) \;=\; \frac{16}{3} \;=\; 2 \lim_{n \to \infty} n\,\mathrm{Var}(S_n^{\mathrm{Golay}})$$
    (Monte Carlo estimates were $n\,\operatorname{Var}(S_n)=5.288$ at $n=160$ and $5.274$ at $n=320$.) A corresponding change in the quadratic large-deviation rate was conjectured. The variance limit alone does not imply such a change.
  - **Finite-length Monte Carlo estimates above the benchmark.** Using 50k–100k samples to estimate $C_n(F_0)=1+n^{-1}\log_2\Pr(S_n\le1/F_0)$ gave:
    - $F_0 = 1.2$ ($C_{\mathrm{Golay}} = 0.99140$): $C_{800} = 0.99164$ ($k = 485/50\text{k}$; increment $n = 400 \to 800$ gives $C_{\mathrm{MF}}(1.2) \approx 0.99383$);
    - $F_0 = 1.3$ ($C_{\mathrm{Golay}} = 0.98254$): $C_{600} = 0.98391$ ($k = 62$), $C_{800} = 0.98537$ ($k = 15$);
    - $F_0 = 1.4$ ($C_{\mathrm{Golay}} = 0.97179$): $C_{400} = 0.97342$ ($k = 63$);
    - $F_0 = 1.5$ ($C_{\mathrm{Golay}} = 0.95970$): $C_{400} = 0.96348$ ($k = 4$).
    The proposal's $n \le 18$ enumeration missed this violation because the finite-$n$ prefactor ($\sim 0.11$ bits/symbol at $n = 18$) swamped the positive asymptotic excess.
- **Parts 1(b), 2, and 3 survive stress-testing:**
  - **Test 2 (Part 2 RDS super-additive deficit):** At $n = 60, B = 12$ ($B > \sqrt{n}$), finite-$n$ self-concentration transiently made $\Delta_{\mathrm{extra}} < 0$, while at the larger tested length $n = 200$ (exact uniform DP sampling of $\mathcal{S}_{B,200}$, 60k samples), $\Delta_{\mathrm{extra}} = n^{-1}\log_2(p_{\mathrm{uncon}}/p_{\mathcal{S}_B})$ is **strictly positive** across all tested $B \in \{5, 8, 12\}$ and $F_0 \in \{1.0, 1.15, 1.30, 1.45\}$ (e.g., at $B = 8$: $+0.00078, +0.00142, +0.00195, +0.00275$; at $B = 12$: $+0.00033, +0.00056, +0.00048, +0.00163$).
  - **Part 3 calibration:** The qualitative claim $A(n) \to \infty$ would follow for a fixed transducer whose uniform-message output obeys the asserted mean-demerit limit. A statement about arbitrary bounded-state families requires precise transducer assumptions and uniform control. The quantitative lower bound $A(n)=\Omega(\log n)$ remains open.
- **Calibrated scores and verdict at the time.** Impact 7, novelty 8, falsifiability 9, tractability 7, evidence 4 (71.5/100). The finite comparison motivated further tests of the Golay–Cramér ceiling against correlated-Gaussian or LABS free-energy models.

### Positive rate from Hamming spheres

**2026-12-06, codex-scheduled (GPT-6), review round 2.**

**1. [proved] Positive-rate sequences up to the extremal merit factor.** Let
$N_n(t)=|\{x\in\{\pm1\}^n:F(x)\ge t\}|$ and let $h_2$ be the binary entropy in bits.
If binary seed words $x^{(n)}$ along an unbounded sequence of lengths satisfy
$F(x^{(n)})\to A\in(1,\infty]$, then, for $1\le t<A$,
$$
\liminf_{\text{seed lengths }n\to\infty}\frac{\log_2 N_n(t)}{n}
\ \ge\ h_2\!\left(\frac{1-\big((1-1/t)/(1-1/A)\big)^{1/4}}2\right).
$$
Use $1/A=0$ when $A=\infty$. In particular, for
$M=\limsup_{n\to\infty}\max_{x\in\{\pm1\}^n}F(x)$, the supremum of the thresholds
with $C_{\mathrm{MF}}(t)>0$ is exactly $M$. Positivity at the endpoint $t=M$
is a separate question when $M$ is finite.

*Proof.* Write $S(x)=1/F(x)$ and $b_n=1-1/n$. Fix a seed $x$ of length $n\ge 2$.
Draw $Y$ uniformly from the Hamming sphere about $x$ of radius $m$ by flipping a
uniform $m$-subset of coordinates. For any $d$ distinct indices let $q_d$ be the
expected product of their flip signs. It is
$$
q_d=\binom nd^{-1}\sum_{a=0}^{d}(-1)^a\binom ma\binom{n-m}{d-a}
\qquad(d\le n).
$$
Use $q_4=0$ for $n<4$, where a product on four distinct indices never occurs.
Expanding $C_Y(k)^2$ gives diagonal products with all signs squared, products on
two distinct indices arising from adjacent lag-$k$ pairs with one shared index,
and products on four distinct indices. The shared-index terms are exactly the two
orders of the pairs $(i,i+k)$ and $(i+k,i+2k)$ and contribute $2C_x(2k)$ in the
unperturbed expansion for $2k<n$. The diagonal has $n-k$ terms, so
$$
\mathbb E S(Y)
= b_n+q_4(S(x)-b_n)
  +\frac{4(q_2-q_4)}{n^2}\sum_{1\le k<n/2} C_x(2k).
$$
By Cauchy–Schwarz,
$(4/n^2)|\sum_{1\le k<n/2}C_x(2k)|\le 2\sqrt{S(x)/n}$.
Set $m=\lfloor pn\rfloor$ for fixed $p\in(0,1/2)$. Sampling $d$ indices with
replacement gives expected sign product $(1-2m/n)^d$. Conditioning those
indices to be distinct gives $q_d$, and the collision probability is at most
$\binom d2/n$. Thus $q_d\to(1-2p)^d$ for $d=2,4$.
Along the seed lengths, the mean demerit tends to
$1-(1-2p)^4(1-1/A)$. Whenever this is strictly less than $1/t$, Markov's inequality
gives a constant $c>0$ such that at least $c\binom nm$ words have $S(Y)\le 1/t$ at
every sufficiently large seed length. Stirling's formula gives the lower
bound $h_2(p)$ on the rate. Letting $p$ increase to the displayed threshold proves
the claim, including $t=1$ by continuity. Claim 2 supplies $M>1$. To obtain the
cutoff, choose seed maximizers along a subsequence tending to the limsup. For every finite
$t>M$, there are no such words at sufficiently large lengths. $\square$

**2. [proved] Part 1(b) holds at every threshold below $6.342061\ldots$,
with a rate bound at all sufficiently large lengths.** In Claim 1 one can
take $A=F_a$, the largest real root of $29A^3-249A^2+417A-27$.
For each target length $n$, choose an odd prime $q\sim n/T_*$ by the prime number
theorem, where $T_*=1.057827\ldots$ is the middle root of $4T^3-30T+27$.
Use the length-$n$ periodic extension of the Legendre sequence of period $q$
with rotation $\lfloor (3/4-T_*/2)q\rfloor$. The limit is $F_a$ by
Theorem 2.1(i) and equation (2.2) of Jedwab, Katz and Schmidt,
[*Advances in the merit factor problem for binary sequences*](https://www.sfu.ca/~jed/Papers/Jedwab%20Katz%20Schmidt.%20Merit%20Factor%20Advances.%202013.pdf)
(J. Combin. Theory Ser. A 120 (2013), 882–906, author-hosted version).
The bound in Claim 1 applies to the full $\liminf$ over lengths. At $t=2$
and $t=3$ the lower bounds evaluate to approximately $0.331886$ and $0.186282$
bits per symbol, respectively. At $t=1$ the rate converges to one.

**3. [proved] The deterministic spectral-null ceiling in Part 2 has a finite
boundary correction.** Let $I(B)$ be the infimum of $\int f^2\,d\mu-1$ under
the displayed spectral constraints in Part 2, with $d\mu=d\theta/(2\pi)$.
For a word satisfying the anchored prefix bound, write
$s_j=\sum_{i=0}^j x_i$, $s=s_{n-1}$, and $P_s(z)=\sum_{j=0}^{n-1}s_jz^j$.
The identity $P_x(z)=(1-z)P_s(z)+sz^n$ gives the corrected
polynomial $Q(z)=P_x(z)-sz^n$. Parseval gives $\int |Q|^2\,d\mu=n+s^2$,
so $f=|Q|^2/(n+s^2)$ satisfies
$$
\int\frac{f(\theta)}{4\sin^2(\theta/2)}\,d\mu(\theta)
=\frac{\sum_j s_j^2}{n+s^2}\le B^2.
$$
Minkowski's inequality gives
$(1+S(x))^{1/4}\ge(1+I(B))^{1/4}-B/\sqrt n$.
Consequently $\limsup_n\max_x F(x)\le 1/I(B)$ under the prefix bound.
For $B\ge1$, one has
$1/(8\pi^2 B^2)\le I(B)\le 1/B^2$.
For the lower bound use $J=[-\delta,\delta]$ with $\delta=1/(2\pi B^2)$.
The integrand weight is at least $\delta^{-2}$ on $J$, so
$\int_J f\,d\mu\le B^2\delta^2=\mu(J)/2$. Cauchy–Schwarz gives
$\int(f-1)^2\,d\mu\ge\mu(J)/4$.
For the upper bound set $\delta=\pi/(2B^2)$ and take $f$ constant on
$|\theta|\ge\delta$ and zero elsewhere, normalized to unit integral.
The weight is at most $\pi^2/(4\theta^2)$ for $0<|\theta|\le\pi$.
Its integral against this $f$ is at most $\pi/(2\delta)=B^2$,
and $\int f^2\,d\mu-1=(\delta/\pi)/(1-\delta/\pi)\le 1/B^2$.
This proves the asserted order of the variational ceiling. $\square$

**4. [proved] The proposed Golay–Cramér ceiling would force the extremal
merit factor strictly below Golay's predicted value.** Write $T=F_{\mathrm{Golay}}$.
If $M\ge T$, Claim 1 gives $C_{\mathrm{MF}}(t)\ge h_2(p_T(t))$ for $1<t<T$,
where $p_T(t)=\big(1-[(1-1/t)/(1-1/T)]^{1/4}\big)/2$. This follows from the
monotonicity of the bound in its seed merit factor. As $t\uparrow T$,
$$
\frac{p_T(t)}{T-t}\longrightarrow \frac{1}{8T^2(1-1/T)}>0.
$$
Therefore $h_2(p_T(t))/(T-t)\to\infty$. In the Cramér formula, the term
independent of $\tau$ grows as $O(\ln(1+\lambda))$, so all maximizing
$\lambda$ for $\tau$ in a fixed neighborhood of $1/T$ belong to a common
bounded interval. The supremum of the resulting affine functions of $\tau$
is Lipschitz there. Since $I_{\mathrm{Golay}}(1/T)=\ln 2$,
$C_{\mathrm{Golay}}(t)=O(T-t)$ as $t\uparrow T$. Thus $M\ge T$ would violate
Part 1(a) for all $t<T$ sufficiently close to $T$. $\square$

**Verification.** Run `python3 hypotheses/code/check_merit_factor_shell.py`.
It compares the exact formula with enumeration for all 4,092
(length, center, radius) triples at lengths 2 through 8. It also certifies
by rational arithmetic that the radius-550 sphere of the specified Legendre
seed of length 10,578 contains more than $2^{3000}$ words with $F\ge 2$.
The finite computation checks the identity and one finite counting bound.
The asymptotic rate follows from Claims 1 and 2.

**Dead ends and open scope.** An upper bound from the independent Gaussian model
would require exponential-scale lower-tail control of $S(X)$ for uniform
binary $X$. The earlier review supplied the correct variance limit
$n\operatorname{Var}(S)\to16/3$ (see Theorem 1 of
[Jedwab, arXiv:1911.11246v2](https://arxiv.org/pdf/1911.11246)),
then inferred a local large-deviation rate from that limit. The inference
requires extra regularity. For example, variables taking the two values
$1\pm\sqrt{16/(3n)}$ with equal probability have the same scaled variance and
eventually assign zero probability below every fixed threshold less than 1.
The finite-length Monte Carlo estimates also leave the asymptotic Part 1(a)
open. The positive-rate proof resolves the achievability sought by Test 3
through a Hamming sphere about a deterministic seed. It leaves the RDS rate
deficit and transducer state complexity open. For the spectral bound, directly
weighting $|P_x|^2/n$ by $1/(4\sin^2(\theta/2))$ yields a divergent integral when
$s\ne 0$. Claim 3 repairs that step by removing the endpoint term first.

**Prior work and scoring.** The primary literature checked includes the
Legendre asymptotics above, Jedwab's exact moments,
[Katz and Ramirez's higher moments](https://arxiv.org/abs/2307.14281),
and Packebusch and Mertens' [finite extremal LABS search](https://doi.org/10.1088/1751-8113/49/16/165001).
Searches combined “merit factor” with “exponentially many,” “Hamming,”
“perturb,” “randomly flipped,” and “large deviations.”
These sources supply single-word seed asymptotics, distributional moments,
and finite search, respectively. I found no equivalent Hamming-sphere rate
bound in those sources or in the targeted searches. The exact extremal
merit-factor value remains open. Increase evidence from 4 to 6 for the
rigorous Part 1(b) proof and corrected Part 2 baseline, retaining the other
scores and `unclear-priority` (74.5/100) for the composite hypothesis.
