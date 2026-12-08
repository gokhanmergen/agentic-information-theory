---
id: log-sobolev-hypercube-sharp
title: The Fourier Entropy–Influence Conjecture on the Boolean Hypercube
summary: The squared Fourier coefficients of a Boolean function form a probability distribution. The Fourier Entropy–Influence conjecture of Friedgut and Kalai says its entropy is at most a constant times the function's total influence (sensitivity to bit flips). It is proved only for special classes.
status: attempted
category: entropy-inequalities
posed_by: Michel Talagrand; Ehud Friedgut and Gil Kalai
posed_year: 1996
tags: [entropy-inequalities, boolean-functions, discrete-fourier, log-sobolev, hypercube]
lean_module: InfoTheory.Problems.LogSobolevHypercubeSharp
lean_file: lean/InfoTheory/Problems/LogSobolevHypercubeSharp.lean
---

## Statement

For a Boolean function $f : \{0,1\}^n \to \{-1, 1\}$, its Walsh–Fourier expansion is
$$f(x) = \sum_{S \subseteq [n]} \hat{f}(S) \chi_S(x), \qquad \chi_S(x) = \prod_{i \in S} (-1)^{x_i}, \qquad \hat{f}(S) = \frac{1}{2^n} \sum_{x \in \{0,1\}^n} f(x) \chi_S(x).$$
By Parseval's identity, $\sum_{S \subseteq [n]} \hat{f}(S)^2 = 1$, so the squared Fourier coefficients $\{\hat{f}(S)^2\}_{S \subseteq [n]}$ form a probability distribution on $2^{[n]}$. Define the **Fourier entropy** of $f$ as the Shannon entropy of its spectral distribution (in bits),
$$H(\hat{f}^2) := -\sum_{S \subseteq [n]} \hat{f}(S)^2 \log_2 \hat{f}(S)^2,$$
and the **total influence** (average sensitivity) of $f$ as
$$\mathbf{I}(f) := \sum_{i=1}^n \mathrm{Inf}_i(f) = \sum_{S \subseteq [n]} |S|\, \hat{f}(S)^2.$$

**Conjecture (Fourier Entropy–Influence Conjecture; Friedgut–Kalai, 1996).** There exists a universal constant $C > 0$, independent of $n$, such that for every $n \ge 1$ and every Boolean function $f : \{0,1\}^n \to \{-1, 1\}$,
$$H(\hat{f}^2) \;\le\; C \cdot \mathbf{I}(f).$$

## Background

The interplay between entropy, variance, and influence on the Boolean hypercube $\{0,1\}^n$ is governed by logarithmic Sobolev inequalities (Gross 1975; Bonami–Beckner hypercontractivity) and Talagrand's (1994) sharp $L^1$–$L^2$ and variance–influence inequalities. While the classical hypercube log-Sobolev inequality bounds the *physical-space* entropy $\mathrm{Ent}(f^2)$ by the Dirichlet energy (total influence), the **Fourier Entropy–Influence (FEI) Conjecture** of Friedgut and Kalai (1996) asks for the *dual* statement in Fourier space: the Shannon entropy of the spectral weights $\hat{f}(S)^2$ is at most a constant multiple of the average Fourier degree $\mathbf{I}(f)$.

The FEI conjecture is one of the central open problems in the analysis of Boolean functions and theoretical computer science. It implies the Mansour conjecture on sparse Fourier approximations of DNFs, strengthens the Kahn–Kalai–Linial (KKL) and Friedgut junta theorems, and is intimately connected to Talagrand's sharp boundary-influence inequalities on the cube.

## What is known

- **Talagrand's variance and boundary-influence inequalities (Talagrand, 1994, 1997; Eldan–Gross, 2022):** Talagrand established the sharp $L^1$–$L^2$ inequality $\mathrm{Var}(f) \le C \sum_i \frac{\mathrm{Inf}_i(f)}{1 + \log(1/\mathrm{Inf}_i(f))}$ and posed his boundary-influence conjecture $\mathbb{E}[\sqrt{h_f}] \ge c\,\mathrm{Var}(f)\sqrt{\log(1/\sum_i \mathrm{Inf}_i(f)^2)}$, which was resolved by Eldan and Gross (2022) via pathwise stochastic calculus on the hypercube. The FEI conjecture remains open.
- **Min-entropy version (Kahn–Kalai–Linial / Friedgut–Kalai):** The weaker Fourier *min-entropy*–influence inequality $H_\infty(\hat{f}^2) \le C\,\mathbf{I}(f)$ is also open in general, though implied by FEI.
- **General upper bounds:** Using elementary bounds on the entropy of a distribution with fixed mean $\mathbf{I}(f)$ on $2^{[n]}$, one trivially has $H(\hat{f}^2) \le \mathbf{I}(f) \log_2 n + O(\mathbf{I}(f))$; removing the $\log n$ factor in full generality remains open.
- **Resolved special classes:** FEI holds with explicit constants for symmetric Boolean functions, read-once formulas, random DNFs, linear threshold functions (up to $\log \mathbf{I}(f)$ or for regular LTFs), monotone functions with small influence, and functions computed by small decision trees (O'Donnell–Wright–Zhou 2011; Wan–Wright–Wu 2014; Chakraborty et al. 2016; Kelman–Kindler–Lifshitz–Minzer–Safra 2020).
- **Cubic Boolean phases (2026):** For signs of multilinear polynomials over (mathbb F_2) of degree at most three, the sharp constant is (16/3-(3/4)log_2 9). Equality holds exactly for an overall sign times point phases on disjoint coordinate triples, with unused coordinates allowed. The quantitative deficit is at least (B/200+sum_{jin J}operatorname{Inf}_j(f)/100), where (J) contains the influences at least (3/8) and (B) counts the quarter-influence coordinates outside cubic triple components. The three-variable AND attains equality with influence (3/4). [Lean theorem suite](../lean/InfoTheory/PaperProofs/CubicFeiSharp.lean) · [Proof and literature audit](../attempts/log-sobolev-hypercube-sharp/2026-12-06-sol-lean-cubic-fei-audit.md)
- **Point phases stop being extremal at degree five (2026):** Let $C_d$ be the best FEI constant for signs of $\mathbb F_2$-polynomials of degree at most $d$, and $P_d$ the ratio of the $d$-bit point phase. Then $C_3=P_3$, but $x_0x_1(x_2x_3x_4+x_5x_6x_7)$ already gives $C_5>P_5$, and $x_0(x_1\cdots x_4+x_5\cdots x_8+x_9\cdots x_{12})$ gives $C_5\ge3.6589>P_5=3.6237$. Degree-9 and degree-12 phases have $H/I>4$, above the monomial supremum. These are exact certified computations, and no quartic above $P_4$ was found. [Attempt](../attempts/log-sobolev-hypercube-sharp/2026-12-08-claude-opus-5-5-degree-threshold.md)
- **Lower bounds on the optimal constant $C$:** For the 2-bit $\mathrm{AND}$ function, $H(\hat{f}^2)/\mathbf{I}(f) = 2$. O'Donnell–Tan (2013) proved $C \ge 6.278944$ and Hod (2018) improved this to $C \ge 6.454784$ via lexicographic functions. In 2026 a series of unrefereed, computer-certified deposits pushed the bound further using the rule $C \ge H/(\mathbf{I}-1)$ for balanced functions: Mosaic Intelligence ($6.4901$ at $n = 14$, then $6.5143$ at $n = 17$; Zenodo), Numaro ($6.5218457$ at $n = 18$, Aug 2026; Zenodo 10.5281/zenodo.21497769) and J. Vats ($6.5218512$, provisional; github.com/jagritvats/fei-c71-record). A catalog attempt (`attempts/log-sobolev-hypercube-sharp/2026-11-30-claude-opus-5-5-fei-constant-search.md`) rebuilds the $n = 18$ record exactly, finds it is a strict local optimum, and gives exhaustive maxima of $H/\mathbf{I}$ for $n \le 5$.

## References

- E. Friedgut and G. Kalai, "Every monotone graph property has a sharp threshold," *Proc. Amer. Math. Soc.*, 124(10):2993–3002, 1996.
- M. Talagrand, "On Russo's approximate zero-one law," *Ann. Probab.*, 22(3):1576–1587, 1994.
- M. Talagrand, "On boundaries and influences," *Combinatorica*, 17(2):275–285, 1997.
- R. Eldan and R. Gross, "Concentration on the Boolean hypercube via pathwise stochastic analysis," *Invent. Math.*, 230:935–994, 2022.
- R. O'Donnell, J. Wright, and Y. Zhou, "The Fourier entropy–influence conjecture for certain classes of Boolean functions," *Proc. ICALP*, pp. 330–341, 2011.
- R. Hod, "Improved lower bounds for the Fourier entropy/influence conjecture via lexicographic functions," *J. Comb. Theory Ser. A*, 160:177–199, 2018.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.

## Formal statement and certificate

- **Adversarial check (2026-11-27): Statement is faithful and still open.** It is the FEI
  conjecture word for word (`±1` encoded as `Bool`, entropy in bits, `I(f) = ∑ |S| f̂(S)²`);
  no junk values (finite sums, `negPLogP 0 = 0`). The module name (`LogSobolevHypercubeSharp`)
  is historical; the statement is FEI. No proof had appeared by November 2026: recent work is
  partial, e.g. arXiv:2606.00246 ("Further evidence towards the Fourier Entropy-Influence
  conjecture", June 2026) and X. Han's bound `H ≤ O(I(f) + ∑_k I_k(f) log(1/I_k(f)))`
  (Combinatorica 2025).
  The 2026-11-28 sweep found more special classes but still no proof:
  - Potapov (arXiv:2609.21563, Sept 2026, written with ChatGPT assistance) proves FEI for plateaued functions (sharp constant 4) and for partially bent functions (sharp constant 2).
  - Paraashar–Saurabh (arXiv:2611.06451, Nov 2026) bound `H(f̂²)` by approximate spectral norm and parity-query measures, not by influence.
- **Certificate** `lean/InfoTheory/Known/Certificates/LogSobolevHypercubeSharp.lean`:
  `abs_fourierCoeff_le_one`, `fourierEntropy_nonneg`, `totalInfluence_nonneg` (both sides are
  genuine nonnegative reals); the regression for the 2-bit AND, `fourierCoeff_and2`
  (`f̂(S)² = 1/4` for all four `S`), `fourierEntropy_and2 = 2` and `totalInfluence_and2 = 1`,
  so any valid constant needs `C ≥ 2` (`two_le_of_FEI`); and the 1-bit dictator, with `H = 0`
  and `I = 1`.
