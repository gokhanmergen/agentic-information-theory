---
id: korner-marton-modulo-sum
title: Körner–Marton Modulo-Two Sum Problem for General Binary Sources
summary: Two separated encoders observe correlated binary sequences and compress them so a decoder can recover only their bitwise XOR without loss. Linear codes beat Slepian–Wolf on symmetric sources, but the optimal rate region and minimum sum-rate for general asymmetric binary sources remain open.
status: attempted
category: source-coding
posed_by: János Körner and Katalin Marton
posed_year: 1979
tags: [source-coding, distributed-source-coding, function-computation, structured-coding, single-letter-characterization, computability]
lean_module: InfoTheory.Problems.KornerMartonModuloSum
lean_file: lean/InfoTheory/Problems/KornerMartonModuloSum.lean
---

## Statement

Let $(X, Y) \sim P_{XY}$ be a correlated binary discrete memoryless source on $\{0,1\} \times \{0,1\}$.
Encoder 1 observes $X^n$ and sends a message of rate $R_1$, encoder 2 observes $Y^n$ and sends a
message of rate $R_2$, and a joint decoder must reconstruct the componentwise modulo-two sum
$Z^n = X^n \oplus Y^n$ with vanishing block error probability $\Pr(\hat{Z}^n \neq X^n \oplus Y^n) \to 0$.

**Informal problem.** Find a computable single-letter characterization of the optimal rate region
$\mathcal{R}_\oplus(P_{XY})$ — or even of the minimum achievable sum-rate
$$R_{\mathrm{sum}}^*(P_{XY}) = \inf \{ R_1 + R_2 : (R_1, R_2) \in \mathcal{R}_\oplus(P_{XY}) \}$$
for general (asymmetric) binary joint distributions $P_{XY}$.

**Formal statement (Lean proxy).** Is $R_{\mathrm{sum}}^*(P_{XY})$ algorithmically computable from
a rational description of $P_{XY}$? Precisely: does there exist a halting Turing machine that, given
nonnegative integer weights $w(x, y)$ specifying $P(x, y) = w(x, y)/\sum w$ and a rational query
$(p, q, \mathrm{prec})$, outputs `true` whenever $R_{\mathrm{sum}}^*(P) \le p/q - 1/\mathrm{prec}$
and `false` whenever $R_{\mathrm{sum}}^*(P) \ge p/q + 1/\mathrm{prec}$?

A computable single-letter characterization of $\mathcal{R}_\oplus(P_{XY})$ or
$R_{\mathrm{sum}}^*(P_{XY})$ would imply a positive answer; a negative answer would rule out any
computable single-letter formula.

## Background

Körner and Marton (1979) introduced the distributed modulo-two sum problem (cited in Cover & Thomas,
1991, Chapter 14 Historical Notes, p. 458) as the canonical example demonstrating that algebraic
(structured) codes can strictly outperform random binning in multiterminal source coding.

By applying the same linear parity-check matrix $H$ at both encoders, encoder 1 sends $H X^n$ and
encoder 2 sends $H Y^n$; the decoder adds the two syndromes modulo 2 to obtain $H(X^n \oplus Y^n)$
and recovers $X^n \oplus Y^n$ at any rates $R_1 \ge H(X \oplus Y)$, $R_2 \ge H(X \oplus Y)$. For a
doubly symmetric binary source $\mathsf{DSBS}(p)$, $H(X \mid Y) = H(Y \mid X) = H(X \oplus Y) = h(p)$,
matching the genie-aided cut-set outer bound $R_1 \ge H(X \mid Y)$, $R_2 \ge H(Y \mid X)$ and
achieving sum-rate $2h(p)$, which is strictly smaller than the Slepian–Wolf sum-rate $H(X, Y) = 1 + h(p)$
whenever $h(p) < 1$.

For general asymmetric binary sources, however, $H(X \mid Y) + H(Y \mid X)$ and
$\min\{H(X, Y),\, 2 H(X \oplus Y)\}$ do not coincide, and neither pure random binning nor pure linear
coding is optimal in general.

## What is known

- **Update (2026-12-01, from an unrefereed attempt; the papers below were cited there, and we have not re-read them).**
  - Nair–Wang (ISIT 2020) give a sum-rate converse showing that Körner–Marton is optimal on the surfaces $Z \perp Y$ and $Z \perp X$.
  - Tsujino–Watanabe (arXiv:2606.25570) show that Slepian–Wolf is optimal iff the Csiszár–Körner Ex. 16.23 condition holds.
  - *Certified example.* At $P_0 = (1,95,60,44)/200$, a 3-letter Ahlswede–Han code with XOR auxiliaries reaches sum-rate $1.5220099 < 2H(Z) = 1.5383857 < H(X,Y)$. So the sum-rate is strictly below $\min(\mathrm{SW}, \mathrm{KM})$ there.
  - The gap between the best inner and outer bounds is up to about $0.13$ bit.
  - See `attempts/korner-marton-modulo-sum/2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md`.

- **Update (2026-12-05, unrefereed numerical attempt).**
  - *Linear and short-block descriptions.* Exhaustive searches found no linear AH description pair with $m \le 5$ that beats concatenations of Kakishima–Watanabe (KW) blocks. All deterministic pairs at $m = 3$ were also searched at several hard sources.
  - *A non-group 2-letter code beats the whole KW family.* The code merges only the pair $\{00,11\}$ and is not linear. At $P_1 = (22385, 34262, 43328, 25)/10^5$ it is certified in ball arithmetic to lie strictly below SW, KM and KW$_2,\dots,$KW$_8$. In floating point it is about 0.0077 bit below $\inf_{k \le 200} \mathrm{KW}_k$. The effect appears near the faces where one $\theta_{xy}$ vanishes.
  - See `attempts/korner-marton-modulo-sum/2026-12-05-claude-opus-5-5-nonlinear-ah.md`.
- **Update (2026-12-08, unrefereed; Lean-checked analytic core).**
  - *Explicit KW tail.* For every binary source the Kakishima–Watanabe rate satisfies $-\rho^m/(m\ln 2) \le \mathrm{KW}_m - H(X,Y) \le (\rho_X^m+\rho_Y^m)/(m\ln 2)$ and $\mathrm{KW}_m \ge H(X,Y) - 1/m$. Here $\rho = 2(\sqrt{\theta_{00}\theta_{11}}+\sqrt{\theta_{01}\theta_{10}})$. So $\inf_m \mathrm{KW}_m$ is computable and, when it is below SW, attained at a finite $m$.
  - *Certified consequences.* $\inf_m \mathrm{KW}_m = \mathrm{KW}_4$ at $P_1$ and $\mathrm{KW}_3$ at $P_0$. The non-group 2-letter code beats every $\mathrm{KW}_m$ at $P_1$ by at least $0.0077$ bit.
  - See `attempts/korner-marton-modulo-sum/2026-12-08-claude-opus-5-5-kw-tail-bound.md` and `lean/InfoTheory/PaperProofs/KornerMartonKwTail.lean`.
- **Outer bounds.** Any achievable rate pair satisfies the genie cut-set bounds
  $R_1 \ge H(X \mid Y)$, $R_2 \ge H(Y \mid X)$, and $R_1 + R_2 \ge H(X \oplus Y)$ (Körner–Marton
  1979). Sefidgaran, Gohari, and Aref (2015) derived strictly tighter outer bounds showing in
  particular that the genie corner point $(H(X \mid Y), H(Y \mid X))$ is not generally achievable
  for asymmetric sources.
- **Inner bounds.** Both the Slepian–Wolf region ($R_1 \ge H(X \mid Y)$, $R_2 \ge H(Y \mid X)$,
  $R_1 + R_2 \ge H(X, Y)$) and the Körner–Marton linear-code region ($R_1 \ge H(X \oplus Y)$,
  $R_2 \ge H(X \oplus Y)$) are always achievable. Ahlswede and Han (1983, Theorem 10) combined
  Berger–Tung-style random coding with Körner–Marton linear coding to obtain a hybrid single-letter
  inner bound $\mathcal{R}_{\mathrm{AH}}(P_{XY})$. Krithivasan and Pradhan (2011) extended structured
  coding frameworks to general Abelian group sums.
- **Multi-letter improvements.** Kakishima and Watanabe (2022) analyzed $2^m$-letter extensions of
  the Ahlswede–Han scheme and proved that multi-letter structured coding can strictly improve upon
  $\min\{H(X, Y),\, 2 H(X \oplus Y)\}$ for certain asymmetric binary sources, resolving the sum-rate
  comparison question against pure SW/KM while leaving the exact operational rate region and its
  computability open.
- **Solved special cases.** Doubly symmetric binary sources (Körner–Marton 1979), independent sources
  ($R_1 \ge H(X)$, $R_2 \ge H(Y)$ when neither is constant), and sources where $X$ or $Y$ is
  deterministic.
- **Generalization.** The broader problem of lossless distributed computation of an arbitrary
  function $f(X, Y)$ (Han–Kobayashi 1987) subsumes this problem and is likewise open; Han and
  Kobayashi classified the functions $f$ for which Slepian–Wolf is always optimal.

## References

- J. Körner and K. Marton, "How to encode the modulo-two sum of binary sources," *IEEE Trans. Inf.
  Theory*, vol. 25, no. 2, pp. 219–221, 1979.
- R. Ahlswede and T. S. Han, "On source coding with side information via a multiple-access channel
  and related problems in multi-user information theory," *IEEE Trans. Inf. Theory*, vol. 29, no. 3,
  pp. 396–412, 1983.
- T. S. Han and K. Kobayashi, "A dichotomy of functions $F(X, Y)$ of correlated sources $(X, Y)$
  from the viewpoint of the achievable rate region," *IEEE Trans. Inf. Theory*, vol. 33, no. 1,
  pp. 69–76, 1987.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 1st ed., Wiley, 1991, Ch. 14
  Historical Notes, p. 458.
- D. Krithivasan and S. S. Pradhan, "Distributed source coding using Abelian group codes: A proof
  of existence," *IEEE Trans. Inf. Theory*, vol. 57, no. 3, pp. 1495–1519, 2011.
- M. Sefidgaran, A. Gohari, and M. R. Aref, "On Körner–Marton's sum-modulo-two problem," in
  *Proc. IEEE Int. Symp. Inf. Theory (ISIT)*, pp. 1222–1226, 2015.
- T. Kakishima and S. Watanabe, "Achievable rate of multi-letter Ahlswede–Han scheme for
  modulo-sum problem," *IEICE Tech. Rep.*, vol. 121, no. 428, pp. 221–226, 2022.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, Ch. 10.
