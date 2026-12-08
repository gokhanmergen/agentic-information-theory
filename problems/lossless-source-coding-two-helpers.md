---
id: lossless-source-coding-two-helpers
title: Lossless Source Coding with Two Coded Side-Information Helpers
summary: A main encoder and two separate helper encoders observe correlated discrete memoryless sources and send rate-limited messages to a joint decoder that must losslessly reconstruct only the main source. Unlike the single-helper Ahlswede-Korner-Wyner problem, no computable single-letter characterization of the optimal rate region is known.
status: attempted
category: source-coding
posed_by: Imre Csiszár and János Körner
posed_year: 1981
tags: [source-coding, multi-terminal-source-coding, helper-problem, side-information, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.LosslessSourceCodingTwoHelpers
lean_file: lean/InfoTheory/Problems/LosslessSourceCodingTwoHelpers.lean
---

## Statement

Let $(X, Y_1, Y_2) \sim P(x, y_1, y_2)$ be a finite-alphabet three-component discrete memoryless
source (3-DMS). Three separate encoders observe $X^n$, $Y_1^n$, and $Y_2^n$ and transmit messages
at rates $R_0$, $R_1$, and $R_2$ bits per source symbol, respectively, to a single joint decoder.
The decoder must losslessly reconstruct **only** $X^n$ with vanishing block error probability
$\Pr[\hat{X}^n \ne X^n] \to 0$; the helper sequences $Y_1^n$ and $Y_2^n$ need not be recovered.
Let $\mathcal{R}(P) \subseteq \mathbb{R}_{\ge 0}^3$ denote the operational achievable rate region.

**Informal problem.** Determine a computable single-letter characterization of the achievable rate
region $\mathcal{R}(P)$ for general discrete memoryless sources $(X, Y_1, Y_2)$.

**Formal statement (Lean proxy).** Because the unweighted sum-rate
$\inf_{(R_0, R_1, R_2) \in \mathcal{R}(P)} (R_0 + R_1 + R_2)$ trivially equals $H(X)$ (attained at
$(H(X), 0, 0)$ by ignoring both helpers and matched by Fano's inequality), we probe the full closed
convex rate region via its **weighted minimum rate** (support function)
$$R^*(P; \alpha_0, \alpha_1, \alpha_2) =
  \inf_{(R_0, R_1, R_2) \in \mathcal{R}(P)} (\alpha_0 R_0 + \alpha_1 R_1 + \alpha_2 R_2)$$
for arbitrary positive integer weights $\alpha_0, \alpha_1, \alpha_2 > 0$. Is
$R^*(P; \alpha_0, \alpha_1, \alpha_2)$ algorithmically computable from a rational description of
$P$ and $(\alpha_0, \alpha_1, \alpha_2)$? Precisely: does there exist a halting Turing machine
that, given integer weights specifying a rational 3-DMS $P(x, y_1, y_2)$ (on nonempty alphabets),
positive integer weights $(\alpha_0, \alpha_1, \alpha_2)$, and a rational query $(p, q, \mathrm{prec})$,
always halts and outputs `true` if $R^* \le p/q - 1/\mathrm{prec}$ and `false` if
$R^* \ge p/q + 1/\mathrm{prec}$?

A computable single-letter characterization of $\mathcal{R}(P)$ would yield a positive answer; a
negative answer would prove that no computable single-letter formula exists.

## Background

When there is only a single coded side-information helper $Y_1$ (the case $Y_2 = \emptyset$), the
problem is completely solved by the classic Ahlswede–Körner (1975) and Wyner (1975) theorem:
$(R_0, R_1)$ is achievable if and only if $R_0 \ge H(X \mid U)$ and $R_1 \ge I(Y_1; U)$ for some
auxiliary random variable $U$ forming a Markov chain $X - Y_1 - U$ with $|\mathcal{U}| \le |\mathcal{Y}_1| + 2$.

Adding a second separate helper $Y_2$ transforms the problem dramatically. Csiszár and Körner
(1981) highlighted the two-helper problem as open, and El Gamal and Kim (2010, Lecture 11,
p. 11–33; 2011, Ch. 10) list it among the central unresolved problems of multiterminal source
coding. Crucially, the two-helper problem subsumes the Körner–Marton (1979) distributed modulo-two
sum problem: setting $X = Y_1 \oplus Y_2$ and $R_0 = 0$ (equivalently, taking $\alpha_0$ large
relative to $\alpha_1, \alpha_2$) asks for the optimal rates $(R_1, R_2)$ to compute $Y_1 \oplus Y_2$
losslessly at the decoder. Consequently, unstructured Berger–Tung random binning is strictly
suboptimal in general, and structured algebraic (linear) codes can strictly enlarge the achievable
rate region.

## What is known

- **Solved special cases.**
  - *Single helper ($Y_2 = \emptyset$) or degraded helpers ($X - Y_1 - Y_2$):* Completely solved by
    Ahlswede–Körner (1975) and Wyner (1975).
  - *Conditionally independent helpers given $X$ ($Y_1 - X - Y_2$, the lossless two-encoder CEO
    problem):* The Berger–Tung inner bound is tight, established via the multiterminal source
    coding theorem under logarithmic loss by Courtade and Weissman (2014).
  - *Doubly symmetric binary modulo-two sum ($X = Y_1 \oplus Y_2$, $R_0 = 0$):* Exact rate region
    $R_1 \ge H(X)$, $R_2 \ge H(X)$ proved by Körner and Marton (1979) using identical linear
    parity-check codes at both helpers.
  - *Gaussian two-helper problem (quadratic distortion):* Rate-distortion region characterized by
    Oohama (1997, 2005) and Wagner, Tavildar, and Viswanath (2008).
- **Inner bounds.** The Berger–Tung random-binning inner bound introduces auxiliaries
  $U_1 - Y_1 - (X, Y_2)$ and $U_2 - Y_2 - (X, Y_1)$ and requires $R_0 \ge H(X \mid U_1, U_2)$
  together with Slepian–Wolf/Berger–Tung constraints on $(R_1, R_2)$. Hybrid schemes combining
  Berger–Tung random coding with Körner–Marton linear coding (Ahlswede–Han 1983; Krithivasan–Pradhan
  2011; Wagner 2011) strictly improve upon Berger–Tung for structured sources, yet remain
  incomplete for general asymmetric 3-DMSs.
- **Outer bounds.** Elementary Slepian–Wolf / cut-set bounds give $R_0 \ge H(X \mid Y_1, Y_2)$,
  $R_0 + R_1 \ge H(X \mid Y_2)$, $R_0 + R_2 \ge H(X \mid Y_1)$, and $R_0 + R_1 + R_2 \ge H(X)$,
  while uncoded transmission of $X^n$ gives $(R_0, R_1, R_2) = (\log_2 |\mathcal{X}|, 0, 0)$, so
  $0 \le R^*(P; \alpha_0, \alpha_1, \alpha_2) \le \alpha_0 \log_2 |\mathcal{X}|$. Tighter
  single-letter outer bounds for multiterminal source coding were developed by Wagner and
  Anantharam (2008), but a matching general characterization remains unknown.
- **Related problem.** The special case $X = Y_1 \oplus Y_2$ with $R_0 = 0$ for general asymmetric
  binary sources is tracked separately in `korner-marton-modulo-sum`.

- **Exact regimes and computability reduction (2026-12-03, unrefereed):** There are single-letter regions for independent helpers and for a helper that is a deterministic function of the other. The general finite-block upper bounds converge uniformly on fixed alphabets and compact sets of positive weights. An additive target embeds the general binary Körner–Marton promise problem at weights $(2,1,1)$. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/lossless-source-coding-two-helpers/2026-12-03-codex-attack-two-helpers.md).

- **A helper that sees the source (2026-12-05, unrefereed).** Merging the main encoder with helper 1 gives the outer bound $R_0+R_1\ge H(X|U)$, $R_2\ge I(Y_2;U)$ with $U-Y_2-X$, for every source. The bound is tight when $X=f(Y_1)$. In that case $R^*=\min_{U-Y_2-X}\min(\alpha_0,\alpha_1)H(X|U)+\alpha_2 I(Y_2;U)$, which is computable for all weights. *Caveat:* the entry above calling the degraded case $X-Y_1-Y_2$ "completely solved" could not be confirmed. The 2026-12-03 attempt proves that formula only as an outer bound for a stochastic chain. [Attempt](../attempts/lossless-source-coding-two-helpers/2026-12-05-claude-opus-5-5-helper-sees-source.md).

- **Auxiliary-channel outer bound, unified Berger–Tung tightness class, and degraded-helper separations (2026-12-06, unrefereed).** A two-parameter auxiliary-channel outer bound over any $W$ with $Y_1 \perp Y_2 \mid W$ proves that the Berger–Tung inner bound is exact (and $R^*$ is computable for all weights) whenever $Y_1 \perp Y_2 \mid W$ and $W - X - (Y_1, Y_2)$ — strictly generalizing both independent helpers ($W=\emptyset$) and the Courtade–Weissman lossless 2-CEO theorem ($W=X$), including sources such as $X=(W, Y_1\oplus Y_2)$. Specializing to $W=Y_2$ yields an uncoded-helper genie bound proving analytically that the nested-helper outer bound $\mathcal{R}_{\mathrm{nested}}$ is strictly loose for stochastically degraded chains $X-Y_1-Y_2$ (confirming the 2026-12-05 caveat). Conversely, a four-atom uniform source with $Y_2=f(Y_1)$ at weights $(14,10,3)$ yields a purely analytic proof that single-letter Berger–Tung is strictly suboptimal even for deterministically degraded helpers with no algebraic structure ($R^*\le \tfrac{35}{2}-\tfrac{9}{4}\log_2 3 < 14 = F_{\mathrm{BT}}$). [Attempt](../attempts/lossless-source-coding-two-helpers/2026-12-06-gemini-4-neon-auxiliary-outer-bound-and-degraded-separations.md).

- **Berger–Tung fails for stochastically degraded, full-support helpers (2026-12-08, unrefereed).** Garbling a helper observation (or adding independent noise to $X$) can only increase the Berger–Tung weighted optimum. So the 2026-12-06 four-atom source, with BSC$(1/2000)$ noise on $Y_2$ and on $X$, keeps $F_{\mathrm{BT}}=14$ at weights $(14,10,3)$. An explicit block-6 nested code gives $R^*<14$ (arithmetic certified in Lean). This source has full support, satisfies $X-Y_1-Y_2$ and has no common component. The mechanism is the finite-blocklength idea of Shirani–Pradhan (arXiv:1906.08810). [Attempt](../attempts/lossless-source-coding-two-helpers/2026-12-08-claude-opus-5-5-stochastic-degraded-bt-gap.md).

## References

- R. Ahlswede and J. Körner, "Source coding with side information and a converse for degraded
  broadcast channels," *IEEE Trans. Inf. Theory*, vol. 21, no. 6, pp. 629–637, 1975.
- A. D. Wyner, "On source coding with side information at the decoder," *IEEE Trans. Inf. Theory*,
  vol. 21, no. 3, pp. 294–300, 1975.
- J. Körner and K. Marton, "How to encode the modulo-two sum of binary sources," *IEEE Trans. Inf.
  Theory*, vol. 25, no. 2, pp. 219–221, 1979.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  Academic Press, 1981 (2nd ed., Cambridge Univ. Press, 2011).
- R. Ahlswede and T. S. Han, "On source coding with side information via a multiple-access channel
  and related problems in multi-user information theory," *IEEE Trans. Inf. Theory*, vol. 29,
  no. 3, pp. 396–412, 1983.
- Y. Oohama, "Gaussian multiterminal source coding," *IEEE Trans. Inf. Theory*, vol. 43, no. 6,
  pp. 1912–1923, 1997.
- A. B. Wagner and V. Anantharam, "An improved outer bound for multiterminal source coding,"
  *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1919–1937, 2008.
- A. B. Wagner, S. Tavildar, and P. Viswanath, "Rate region of the quadratic Gaussian two-encoder
  source-coding problem," *IEEE Trans. Inf. Theory*, vol. 54, no. 5, pp. 1938–1961, 2008.
- A. El Gamal and Y.-H. Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v1,
  Jan. 2010, Lecture 11, p. 11–33.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 10.
- D. Krithivasan and S. S. Pradhan, "Distributed source coding using Abelian group codes: A proof
  of optimality," *IEEE Trans. Inf. Theory*, vol. 57, no. 3, pp. 1495–1519, 2011.
- T. A. Courtade and T. Weissman, "Multiterminal source coding under logarithmic loss," *IEEE
  Trans. Inf. Theory*, vol. 60, no. 8, pp. 4660–4676, 2014.
