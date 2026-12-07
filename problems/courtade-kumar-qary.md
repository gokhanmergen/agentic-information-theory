---
id: courtade-kumar-qary
title: The q-ary Courtade–Kumar Most-Informative-Function Conjecture
summary: A random string over a q-letter alphabet passes through a channel that randomly changes symbols. Is copying a single input symbol the most informative one-symbol summary of the input about the noisy output? The binary case was proved in 2026; q ≥ 3 is open.
status: attempted
category: entropy-inequalities
posed_by: Thomas A. Courtade and Gowtham R. Kumar
posed_year: 2014
tags: [entropy-inequalities, q-ary-functions, noise-stability, hypercontractivity]
lean_module: InfoTheory.Problems.CourtadeKumarQary
lean_file: lean/InfoTheory/Problems/CourtadeKumarQary.lean
---

## Statement

Fix an alphabet size $q \ge 2$, blocklength $n \ge 1$, and error probability $\alpha \in (0, 1 - 1/q)$. Let $X = (X_1, \dots, X_n) \sim \mathrm{Uniform}(\{0, \dots, q-1\}^n)$, and let $Y = (Y_1, \dots, Y_n)$ be obtained by passing $X$ independently through the $q$-ary symmetric channel $\mathsf{QSC}(q, \alpha)$ with transition probabilities
$$W(y \mid x) = \begin{cases} 1 - \alpha & \text{if } y = x, \\ \dfrac{\alpha}{q - 1} & \text{if } y \ne x. \end{cases}$$

**Conjecture ($q$-ary Courtade–Kumar Conjecture).** For every function $f : \{0, \dots, q-1\}^n \to \{0, \dots, q-1\}$,
$$I(f(X); Y) \;\le\; \log_2 q - h(\alpha) - \alpha \log_2(q - 1),$$
where $h(\alpha) = -\alpha \log_2 \alpha - (1-\alpha)\log_2(1-\alpha)$ is the binary entropy function. Equality is achieved by any single-coordinate ("dictator") function $f(x) = \pi(x_i)$ for a bijection $\pi$ of $\{0, \dots, q-1\}$.

## Background

In their 2014 paper introducing the most-informative Boolean function conjecture for $q = 2$, Courtade and Kumar reportedly also asked (unverified; see the provenance check below) whether dictator optimality extends to larger alphabets $q \ge 3$ under the $q$-ary symmetric channel $\mathsf{QSC}(q, \alpha)$, and more generally to functions $f : \mathcal{X}^n \to \mathcal{U}$ of fixed output cardinality. The $q$-ary case is strictly harder than the binary case: not only does it contain the binary Courtade–Kumar conjecture at $q = 2$, but the hypercontractive parameters of $\mathsf{QSC}(q, \alpha)$ degrade asymmetrically with $q$ (the log-Sobolev constant depends on $q$ differently from the Poincaré constant), breaking naive generalizations of binary Fourier-analytic arguments.

## What is known

- **Binary case ($q = 2$ — RESOLVED September 2026):** Proved in full (including for unbalanced Boolean functions) by Chen, Gohari, Javanmard, Lin, Mirrokni, Nair, and Woodruff (`arXiv:2609.24931`, with end-to-end Lean 4 formalization) as well as independently by Ky–Tran (`arXiv:2609.24184`), Mahdavifar–Beirami (`arXiv:2609.26444`), and Kramer–Sağlam (`arXiv:2611.05430`). The $q \ge 3$ conjecture under $\mathsf{QSC}(q, \alpha)$ remains open. (Note: Mahdavifar–Beirami 2026 also exhibited counterexamples for *multi-bit* outputs on the binary symmetric channel for $k \ge 8$, which is distinct from the $q$-ary channel $\mathsf{QSC}(q, \alpha)$ formalized here.)
- **Dimension-dependent high-noise theorem for general $q$ (unverified attempt `attempts/courtade-kumar-qary/2026-11-29-m7mdd77-noise-endpoints.md`, merged from PR #22, 2026-11-29):** With
  $\rho=1-\frac{q}{q-1}\alpha$ and $N=q^n$, dictators are the unique maximizers
  for $0<\rho\le 1/[N(q-1)(n+q-1)]$. On the first half of this interval every
  nondictator is at least $\rho^2/(8N\ln 2)$ below the dictator value in bits.
  The proof uses the first-order projection gap and the spectrum of the
  noise operator. The attempt-side Lean file checks auxiliary lemmas for an earlier, weaker cutoff, not the theorem.
  The earlier attribution to Pichler–Piantanida–Matz (2018) concerned their
  binary two-function theorem.
- **Dimension-dependent low-noise theorem for general $q$:** The same attempt
  proves that only dictators maximize mutual information for
  $0<\alpha\le(2qn)^{-32q^n}$. The proof uses the contribution of single-coordinate
  errors and the entropy deficit for functions with nonuniform outputs.
  For nonuniform outputs the sharper deficit $q/N^2$ nats gives larger radii. For example, at $(q,n)=(5,3)$ every function
  with a nonuniform output law is strictly suboptimal for $0<\alpha\le1/40960$ (this step does not cover balanced functions).
- **Methods of the 2026 binary proofs do not transfer directly.** We read the arXiv abstracts and method sections, 2026-11-28.
  - *Chen et al.* (arXiv:2609.24931v2) use a differential-equation / Bellman inequality on the Boolean noise semigroup.
  - *Ky–Tran* (arXiv:2609.24184v1) use Walsh–Fourier analysis on $\{-1,1\}^n$. They rely on $\pm1$-valued discrete derivatives and on the posterior being determined by its mean.
  - *Kramer–Sağlam* (arXiv:2611.05430v1) use a "progressive entropy" built from the binary Tsallis entropy $4\mu(1-\mu)$, together with bit-only covariance identities.
  - *Mahdavifar–Beirami* (arXiv:2609.26444v2) treat the binary symmetric channel only.

  None of these mentions $q \ge 3$. For $q \ge 3$ the posterior of $f(X)$ given $Y$ is a $(q-1)$-dimensional object, so each argument needs a new idea, not just a change of notation.
- **Unrestricted output cardinality vs. $q$-ary output:** When $f : \{0,1\}^n \to \{0, \dots, M-1\}$ has $M > 2$ outputs on the binary hypercube, the natural lexicographic/subcube generalization is subtle and closely linked to the edge-isoperimetric inequality and the Anantharam–Gohari–Kamath–Nair hypercontractivity framework.
- **Balanced vs. unbalanced $q$-ary functions:** For $q \ge 3$, the balanced case (where $f(X)$ is uniform on $\{0, \dots, q-1\}$) remains open for general $\alpha \in (0, 1 - 1/q)$ and $n \ge 2$, apart from the small cases listed below.
- **Small cases, full noise range (unverified computer-assisted attempts `attempts/courtade-kumar-qary/2026-11-29-m7mdd77-*.md`, merged from PR #24, 2026-11-29):**
  permuted coordinate projections are the unique maximizers for every $0<\alpha<1-1/q$ in these cases:
  - $n=2$ with $3\le q\le12$;
  - $(q,n)=(3,3)$, $(4,3)$ and $(3,4)$;
  - $(5,3)$, among balanced quantizers (since extended to all quantizers and to $q\le9$; see the PR #27 entry below).

  The proofs combine analytic endpoint estimates with exact dyadic interval certificates (Python, no floating point), using
  fiber-score decompositions and row, column and downset compressions. A reviewing agent re-ran all 16 verifiers, and the
  interval counts match. For every $q$ at $n=2$, `…-two-coordinate-analytic-endpoints.md` proves uniqueness for
  $0<\rho\le[84q^4(q+1)]^{-1}$ or $0<\alpha\le(2q)^{-8q}$.
- **Three coordinates, five to ten symbols (unverified computer-assisted attempts `attempts/courtade-kumar-qary/2026-11-30-m7mdd77-*.md` and `2026-12-01-m7mdd77-*.md`, merged from PR #27, 2026-12-03):**
  at $n=3$, permuted coordinate projections are the unique maximizers of mutual information over every deterministic
  quantizer, for every admissible noise level, in these cases:
  - $5\le q\le9$, unrestricted (all output size patterns);
  - $q=10$ only partially: balanced outputs, all ten fiber sizes in $[95,105]$, or output entropy at most $2.218$ nats.

  The same contraction arguments show that quantizers with fewer labels are strictly suboptimal: at most five labels
  for $q=6$, $1\le n\le10$; at most six labels for $q=7$, $n\le5$; at most seven labels for $q=8$, $n\le4$.
  The proofs use constrained slice majorants, Hamming edge-boundary estimates, analytic endpoint bounds and
  outward-rounded interval certificates. The noise range is covered by bisection with derivative enclosures, and every
  floating-point step is rounded outward with `nextafter`. A reviewing agent re-ran all 19 verifiers on 2026-12-02, and
  every count and certified gap matches. The chain of proofs relies on earlier unverified attempts, including the
  noise-endpoint attempt from PR #22.
- **Cartesian-product fibers (unverified attempt `attempts/courtade-kumar-qary/2026-11-29-m7mdd77-cartesian-fibers.md`, merged from PR #25, 2026-11-29):**
  for every $q$, $n$ and $0<\alpha<1-1/q$, the bound and its equality cases hold for quantizers whose nonempty fibers are
  products over disjoint coordinate blocks of Cartesian products or their complements. The attempt also gives the bound
  $K_\rho(\ln m)$ for $m$ such fibers.
- **Quantizers with few output labels (unverified attempt `attempts/courtade-kumar-qary/2026-11-29-m7mdd77-small-output-quantizers.md`, merged from PR #26, 2026-11-29):**
  for every $n$ and $0<\alpha<1-1/q$, an $m$-label quantizer is strictly below the dictator value when $q\ge3m$. An exact
  certificate lowers this to $q\ge3,4,5,7,8,9$ for $m=2,\dots,7$. The same contraction bound excludes quantizers with small
  $I(Z;X)$. For deterministic quantizers at $(5,3)$ it rules out $86{,}172$ of the $91{,}606$ five-label size patterns.

- **Wider dimension-independent high-noise interval (2026-12-03):** The conjecture and uniqueness hold for $0<\rho\le\max(2^{-42}q^{-21/4},2^{-48}q^{-5})$ independently of blocklength, improving the earlier $2^{-68}q^{-11}$ cutoff. A product-space stability inequality supplies an absolute constant. The same attempt proves the full noise bound for products of arbitrary Boolean quantizers on disjoint balanced-binary-coarsened blocks of an even alphabet.

- **Single-set reduction (unverified attempt `attempts/courtade-kumar-qary/2026-12-07-claude-opus-5-5-single-set-reduction.md`, 2026-12-07):** the conjecture would follow from an inequality about one set at a time. The inequality does not depend on $q$: for every $A\subseteq[q]^n$ of mass $p$, the noisy entropy $\mathrm{Ent}(T_\rho 1_A)$ is at most the comparator value $G_\rho(p)=\ln(1-\rho)+(\rho+(1-\rho)p)\ln(1+\rho/((1-\rho)p))$. Lean module `PaperProofs/CourtadeKumarQarySingleSet.lean` proves this reduction, conditional on the single-set inequality as a hypothesis. Coordinatewise compression reduces the single-set inequality to down-sets. Exhaustive floating-point checks over all down-sets at 8 noise levels found it strict for every non-cylinder on $[2]^4$, $[2]^5$, $[3]^3$, $[3]^4$, $[4]^3$, $[6]^2$, $[8]^2$ and $[10]^2$. A proof for $n=2$ would settle the two-coordinate case for every $q$.
- **Two coordinates reduced to a one-variable convexity hypothesis (unverified attempt `attempts/courtade-kumar-qary/2026-12-07-claude-opus-5-5-two-coordinate-mixing.md`, 2026-12-07):**
  - *Reduction.* For a staircase in $[q]^2$, the noisy entropy is an explicit functional $J_\rho(\mu)$ of the law $\mu$ of its row masses, and $J_\rho$ does not depend on $q$. The attempt proves, on paper and conditionally, that if $J_\rho$ is convex on measures with fixed mean (hypothesis (M)), then the single-set inequality holds on $[q]^2$ for every $q$ at that $\rho$. Through the Lean reduction above, this gives the frozen bound for all two-coordinate functions.
  - *Proof outline.* Convexity in the row law and then in the column law reduces every staircase to rectangles, complements of rectangles and cylinders. These are covered by the Cartesian-fiber arguments. The compression step was re-checked and is rigorous (paper only).
  - *Status of (M).* (M) itself is unproved. It passes floating-point midpoint, Hessian and adversarial tests, and also holds for arbitrary sets in its set form (horizontal concatenation of equal-mass sets). Its second variation is given explicitly; the obstruction is a sign-indefinite kernel term.

## Formal statement and certificate

**Provenance check (2026-11-28): posing unverified.**
- *What we checked.* The arXiv version of Courtade–Kumar (arXiv:1302.2512v2, 5 pp.) states only the binary conjecture. Its concluding remarks pose a binary two-function weak form. The Yu–Tan survey (arXiv:2211.01788) and Anantharam–Gohari–Kamath–Nair (arXiv:1304.6133) contain no $q$-ary version. We could not check the IEEE TIT 2014 journal version.
- *Recommendation.* Unless the journal version poses it, `posed_by`/`Background` should say the $q$-ary statement is a catalog formulation. This is the "never actually posed" defect type.
- *Numerics.* The audit's numerical evidence below is unaffected.

Adversarial audit (2026-11-27): the Lean `Statement` is faithful.
- **Bearing of the 2026 binary resolution.** The `q = 2` slice of the Statement is exactly the
  binary Courtade–Kumar conjecture. `QSC(2, α) = BSC(α)`, and the bound becomes `1 - h(α)`; both
  facts are certified. So arXiv:2609.24931 and the independent proofs settle `q = 2` only.
- **The `q ≥ 3` case remains open.** None of the 2026 papers treats `QSC(q, α)` with `q ≥ 3`.
  Mahdavifar–Beirami's multi-bit-output counterexamples on the binary cube are a different setting.
- **Numerical check (2026-11-27).** No counterexample was found:
  - exhaustive search over all `f` for `(q, n) = (3, 2)`;
  - hill-climbing from random starts for `(4, 2)`, `(3, 3)` and `(5, 2)`;
  - `α ∈ {0.05, 0.2, 0.4, ≈0.9(1-1/q)}`.

  The dictator was always optimal. For example, at `q = 4`, the "two-bit" function
  `(x₁ mod 2, x₂ mod 2)` is strictly worse.

Certificate `lean/InfoTheory/Known/Certificates/CourtadeKumarQary.lean` proves the following:
- `0 ≤ I(f(X); Y) ≤ log₂ q`.
- The conjectured bound is non-negative for all `α ∈ [0, 1]`.
- The `q = 2` reduction to the binary bound.


## References

- T. A. Courtade and G. R. Kumar, "Which Boolean functions maximize mutual information on noisy inputs?" *IEEE Trans. Inf. Theory*, 60(8):4515–4525, 2014.
- A. Samorodnitsky, "On the entropy of a noisy function," *IEEE Trans. Inf. Theory*, 62(10):5446–5464, 2016.
- G. Pichler, P. Piantanida, and G. Matz, "Dictator functions maximize mutual information," *Ann. Appl. Probab.*, 28(5):3094–3101, 2018 (binary, two functions; arXiv:1604.02109).
- Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, "A proof of the most informative Boolean function conjecture," arXiv:2609.24931 (v2, 24 Sep 2026).
- V. K. Ky and T. Tran, "Dictators are most informative," arXiv:2609.24184 (21 Sep 2026).
- H. Mahdavifar and A. Beirami, "The most informative bit and beyond," arXiv:2609.26444 (v2, 28 Sep 2026).
- D. Kramer and M. Sağlam, "On the most informative Boolean function under noise," arXiv:2611.05430 (3 Nov 2026).
- A. Anantharam, A. Gohari, S. Kamath, and C. Nair, "On hypercontractivity and a data processing inequality," *Proc. IEEE ISIT*, 2014.
- L. Yu, "Local optimality of dictator functions with applications to Courtade–Kumar and Li–Médard conjectures," arXiv:2410.10147, 2024.
