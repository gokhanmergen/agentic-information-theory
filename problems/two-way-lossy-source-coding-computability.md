---
id: two-way-lossy-source-coding-computability
title: Computability of the Interactive Two-Way Lossy Source Coding Rate-Distortion Region
summary: Two terminals observe correlated discrete memoryless sources and exchange messages back and forth over an unrestricted finite number of interactive rounds so each reconstructs the other's sequence within a distortion limit. While fixed-round regions are characterized, no computable characterization of the unlimited-round rate-distortion region is known.
status: attempted
category: source-coding
posed_by: Amiram H. Kaspi; Abbas El Gamal and Young-Han Kim
posed_year: 1985
tags: [source-coding, rate-distortion, interactive-communication, two-way-source-coding, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.TwoWayLossySourceCodingComputability
lean_file: lean/InfoTheory/Problems/TwoWayLossySourceCodingComputability.lean
---

## Statement

Let $(X_1, X_2) \sim P_{X_1 X_2}$ be a finite-alphabet two-component discrete memoryless source
(2-DMS), equipped with bounded nonnegative single-letter distortion measures
$d_1 : \mathcal{X}_1 \times \mathcal{X}_1 \to \mathbb{R}_{\ge 0}$ and
$d_2 : \mathcal{X}_2 \times \mathcal{X}_2 \to \mathbb{R}_{\ge 0}$ satisfying
$d_1(x_1, x_1) = 0$ and $d_2(x_2, x_2) = 0$. Terminal 1 observes $X_1^n$ and terminal 2 observes
$X_2^n$. They execute an alternating $q$-round interactive protocol with round message alphabets
$\{1, \dots, M_1\}, \dots, \{1, \dots, M_q\}$: in odd-indexed rounds (0-indexed even rounds),
terminal 1 sends a message depending on $X_1^n$ and all previously exchanged messages; in the
remaining rounds, terminal 2 sends a message depending on $X_2^n$ and all previously exchanged
messages. After $q$ rounds, terminal 2 outputs a reconstruction $\hat{X}_1^n$ of $X_1^n$ from
$X_2^n$ and the transcript, and terminal 1 outputs a reconstruction $\hat{X}_2^n$ of $X_2^n$
from $X_1^n$ and the transcript, achieving expected per-letter distortions at most $D_1 + \varepsilon$
and $D_2 + \varepsilon$ respectively.

A total sum-rate $R \ge 0$ is achievable at $(D_1, D_2)$ if for every $\varepsilon > 0$ there
exists a finite number of rounds $q \ge 1$ and $N \ge 1$ such that for all $n \ge N$ there is a
$q$-round protocol with $\prod_{r=1}^q M_r \le \max(1, \lfloor 2^{n(R+\varepsilon)} \rfloor)$
meeting both distortion constraints. Let
$$R_{\mathrm{sum}}^*(P, d_1, d_2, D_1, D_2) = \inf \{ R \ge 0 : R \text{ is achievable at } (D_1, D_2) \}$$
be the infimum interactive sum-rate over all finite numbers of rounds $q \ge 1$.

**Informal problem.** Determine a computable (finite-letter) characterization of the interactive
two-way lossy source coding rate-distortion region — or even of the minimum interactive sum-rate
$R_{\mathrm{sum}}^*(P, d_1, d_2, D_1, D_2)$ — when arbitrarily many rounds of interaction are
permitted (El Gamal & Kim 2010, Lecture 21, pp. 21–20 to 21–22).

**Formal statement (Lean proxy).** Is $R_{\mathrm{sum}}^*(P, d_1, d_2, D_1, D_2)$ algorithmically
computable from rational source weights $w(x_1, x_2)$ specifying $P(x_1, x_2) = w(x_1, x_2)/\sum w$,
nonnegative integer distortion tables $d_1, d_2$ with zero diagonal, and rational thresholds
$D_1 = a_1/b_1, D_2 = a_2/b_2$? Precisely: does there exist a halting Turing machine that, given
the instance and a rational threshold query $(p, q, \mathrm{prec})$, always halts and outputs
`true` whenever $R_{\mathrm{sum}}^* \le p/q - 1/\mathrm{prec}$ and `false` whenever
$R_{\mathrm{sum}}^* \ge p/q + 1/\mathrm{prec}$?

## Background

Kaspi (1985) initiated the study of two-way lossy source coding with a fidelity criterion and
established a complete single-letter characterization of the rate-distortion region for any *fixed*
number of rounds $q$: a rate pair $(R_1, R_2)$ is $q$-round achievable at $(D_1, D_2)$ if and only
if there exist $q$ auxiliary random variables $U_1, \dots, U_q$ satisfying the alternating Markov
chains
$$U_r - (X_1, U^{r-1}) - X_2 \quad (r \text{ odd}), \qquad U_r - (X_2, U^{r-1}) - X_1 \quad (r \text{ even}),$$
together with reconstruction functions $\hat{X}_1(X_2, U^q)$ and $\hat{X}_2(X_1, U^q)$ meeting the
distortion criteria and satisfying
$$R_1 \ge \sum_{r \text{ odd}} I(X_1; U_r \mid X_2, U^{r-1}), \qquad R_2 \ge \sum_{r \text{ even}} I(X_2; U_r \mid X_1, U^{r-1}).$$

As highlighted in El Gamal and Kim (*Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
Lecture 21, Section 21.3, pp. 21–20 to 21–22), while Kaspi's theorem characterizes the $q$-round
region for each fixed $q$, the number of auxiliary random variables grows with $q$, and when the
number of rounds is unrestricted the optimal rate region is the closure of the union over all
$q \ge 1$. For *lossless* two-way source coding ($D_1 = D_2 = 0$), two rounds suffice by Slepian–Wolf
($R_1 \ge H(X_1 \mid X_2)$, $R_2 \ge H(X_2 \mid X_1)$), so interaction gives no gain. By contrast,
for *lossy* source coding (and interactive function computation), additional rounds can strictly
reduce the required sum-rate, and no general upper bound on the number of rounds needed to reach
within $\varepsilon$ of $R_{\mathrm{sum}}^*$ is known.

## What is known

- **Fixed-round characterization.** Kaspi (1985) gave the exact $q$-round rate-distortion region
  with $q$ auxiliary random variables, with cardinality bounds $|\mathcal{U}_r|$ growing
  exponentially in $r$ (see also El Gamal & Kim 2010, Lecture 21, Theorem 21.4, pp. 21–21 to 21–22;
  El Gamal & Kim 2011, Ch. 20).
- **Basic inner and outer bounds.** For every $(P, d_1, d_2, D_1, D_2)$ with zero-diagonal
  distortions, 2-round uncoded transmission achieves
  $R_{\mathrm{sum}}^* \le \log_2(|\mathcal{X}_1| |\mathcal{X}_2|)$ (certified in Lean), lossless
  Slepian–Wolf coding achieves $H(X_1 \mid X_2) + H(X_2 \mid X_1)$, and non-interactive Wyner–Ziv
  coding in each direction achieves
  $R_{\mathrm{sum}}^* \le R_{X_1 \mid X_2}^{\mathrm{WZ}}(D_1) + R_{X_2 \mid X_1}^{\mathrm{WZ}}(D_2)$.
  On the converse side, giving both encoders full side information yields the conditional
  rate-distortion cut-set lower bound
  $R_{\mathrm{sum}}^* \ge R_{X_1 \mid X_2}^{\mathrm{full}}(D_1) + R_{X_2 \mid X_1}^{\mathrm{full}}(D_2)$.
  Interaction strictly improves upon non-interactive Wyner–Ziv coding in general because messages
  from one terminal act as coded encoder side information for subsequent rounds in the reverse
  direction (Kaspi 1985; Ma & Ishwar 2011).
- **Infinite-round characterization via lower convex envelopes.** Ma and Ishwar (2011, 2013)
  extended Kaspi's fixed-round characterization to the infinite-round limit for interactive
  function computation and lossy source coding, characterizing the infinite-round minimum sum-rate
  as the fixed point of an alternating lower-convex-envelope operator (alternating in $p(x_1 \mid x_2)$
  and $p(x_2 \mid x_1)$) on the probability simplex. They also constructed explicit binary examples
  (such as interactive computation of the AND function) where the sum-rate strictly decreases for
  every finite $q \to \infty$, proving that no finite round bound $q$ is universally optimal.
- **Special cases where finite rounds suffice.** Lossless reproduction ($D_1 = D_2 = 0$, $q = 2$
  by Slepian–Wolf), independent sources ($q = 2$ by point-to-point rate-distortion), and
  one-sided reconstruction ($D_2 = \infty$, $q = 1$ by Wyner–Ziv).
- **Open status of computability.** Because the $q$-round optimum $R_{\mathrm{sum}}^{(q)}$ is
  upper-semicomputable (decreasing in $q$) while no computable convergence rate
  $R_{\mathrm{sum}}^{(q)} - R_{\mathrm{sum}}^*$ or computable lower-bound certification for the
  alternating convex-envelope fixed point is known in general, the algorithmic computability of
  $R_{\mathrm{sum}}^*(P, d_1, d_2, D_1, D_2)$ remains open.

- **Mathematical computability and a fixed-alphabet complexity bound:** The December 2, 2026 attempts give two-sided rate certificates with a halting guarantee. The December 3 follow-up bounds the needed polynomial degree explicitly and estimates the penalized envelope by rational linear programming. For fixed source alphabets it yields a polynomial-time decision algorithm under the frozen unary encoding. The Lean proof remains open.
- **Explicit finite-round convergence rates and a priori round bounds (2026-12-06):** An $L^1$-defect mollification stability theorem for separately concave envelopes on $\Delta_k \times \Delta_\ell$ proves an explicit $\tilde{O}(q^{-1/(k+\ell+1)})$ convergence rate for Ma–Ishwar's alternating concave-envelope iteration and a distribution-free convergence rate $R_{\mathrm{sum}}^{(q)}(D) - R_{\mathrm{sum}}^*(D) = \tilde{O}_{k,\ell}((1 + D_{\max}/D_{\min})^{(k+\ell)/(k+\ell+1)} q^{-1/(k+\ell+1)})$ whenever $D_1, D_2 > 0$. On the zero-distortion face ($D_1 = 0$ or $D_2 = 0$), a tightened 3-round exact-zero repair yields $\tilde{O}(q^{-1/(3(k+\ell)+1)})$, giving explicit a priori round bounds $Q(\varepsilon)$ and a direct finite-round-truncation computability proof (`2026-12-06-gemini-4-neon-round-convergence-rate.md`). The optimal worst-case exponent in $q$ and the Lean 4 formal proof remain open.
- **More than two messages strictly help (2026-12-08, computer-assisted):** For the binary source $P=\frac{1}{25}[[4,9],[8,4]]$ with Hamming distortions and penalty $\lambda=(3,3)$, the attempt `2026-12-08-claude-opus-5-5-three-messages-beat-two.md` gives an explicit 3-message Kaspi scheme with $R+3D_1+3D_2\le 1.50536$. An interval branch-and-bound dual certificate shows that every 2-message scheme, in either order, has $R+3D_1+3D_2\ge 1.51336$. Hence at $D^\star=(0.0941,0.0945)$ three messages strictly beat two in this lossy-reproduction model. This answers Kaspi's (1985) question in the case $q=3$ (Ma and Ishwar had only shown 2 vs. 1). The double-precision certificate uses a $10^{-9}$ slack; it has not yet been redone with outward rounding or in Lean. Whether every finite $q$ is strictly suboptimal remains open.

## References

- A. H. Kaspi, "Two-way source coding with a fidelity criterion," *IEEE Trans. Inf. Theory*,
  vol. 31, no. 6, pp. 735–740, 1985.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 21, pp. 21–20 to 21–22.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 20.
- N. Ma and P. Ishwar, "Some results on distributed source coding for interactive function
  computation," *IEEE Trans. Inf. Theory*, vol. 57, no. 9, pp. 6180–6195, 2011.
- N. Ma and P. Ishwar, "The infinite-message limit of two-terminal interactive source coding,"
  *IEEE Trans. Inf. Theory*, vol. 59, no. 7, pp. 4071–4094, 2013.
- Y. Xiang and Y.-H. Kim, "Interactive hypothesis testing against independence," in *Proc. IEEE
  Int. Symp. Inf. Theory (ISIT)*, pp. 2840–2844, 2013.
