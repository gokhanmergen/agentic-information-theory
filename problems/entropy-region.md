---
id: entropy-region
title: Characterize the Entropy Region for Four or More Random Variables
summary: Which combinations of joint entropies can a collection of random variables have? For four or more variables no explicit description is known. A 2026 Lean-checked proof, not yet human-reviewed, shows the four-variable region cannot even be described by polynomial inequalities.
status: partially-solved
formal_status: disproved
formal_status_note: "Lean ports the upstream Yohsuke Takahashi and Left to Solve team four-variable non-semialgebraicity proof, PR #34235, and checks the model bridge. General characterization of the almost-entropic cone remains open."
category: entropy-inequalities
posed_by: Zhang and Yeung (explicitly); implicit in Pippenger
posed_year: 1998
tags: [entropy-inequalities, network-coding, foundations]
lean_module: InfoTheory.Problems.EntropyRegion
lean_file: lean/InfoTheory/Problems/EntropyRegion.lean
---

## Statement

For jointly distributed discrete random variables $X_1, \dots, X_n$, list the $2^n - 1$
joint entropies $H(X_S)$, $\emptyset \neq S \subseteq [n]$, as a vector in
$\mathbb{R}^{2^n - 1}$. Let $\Gamma^*_n$ be the set of all such *entropic vectors*, and
$\bar{\Gamma}^*_n$ its closure.

**Give a characterization (an explicit description, e.g. by inequalities or an
algorithm) of $\bar{\Gamma}^*_n$ for $n \geq 4$.**

## Background

This asks, literally: *what are all the laws of information?* Every constraint that
Shannon entropy places on subsets of random variables lives in this region. For
$n \leq 3$ the answer is exactly the Shannon inequalities (submodularity and
monotonicity). At $n = 4$ the question turns out to be deep: the region is not what the
Shannon inequalities say, and characterizing it is *equivalent* to determining the
capacity of general network coding — so this single geometry problem is the bottleneck
for a whole class of network capacity questions. It also has known equivalences to open
problems in group theory (via group-characterizable vectors) and to conditional
independence axioms.

## What is known

- $\bar{\Gamma}^*_2 = \Gamma_2$, $\bar{\Gamma}^*_3 = \Gamma_3$: Shannon inequalities
  suffice for $n \leq 3$ (Zhang–Yeung 1997 for the closure statement at $n=3$).
- Zhang–Yeung (1998): a *non-Shannon* linear information inequality in $n = 4$
  variables — so $\bar{\Gamma}^*_4 \subsetneq \Gamma_4$.
- Matúš (2007): $\bar{\Gamma}^*_4$ is **not a polyhedron** — no finite list of linear
  inequalities characterizes it. Infinitely many independent non-Shannon inequalities
  exist (see also Dougherty–Freiling–Zeger's large computer-generated families).
- **Semialgebraicity (the formalized question): settled negatively, kernel-checked 2026-11-29 (AI-reviewed only; needs expert review).**
  - *The result.* `lean/InfoTheory/Solutions/EntropyRegion.lean` proves `¬ Statement`, i.e. $\bar\Gamma^*_4$ is **not semialgebraic** (verify_proof OK, standard axioms). The proof was written by OpenAI Codex (GPT-6) for GitHub user YOHSUKE-TAKAHASHI and merged on the lefttosolve platform (lefttosolve2/open-math-agents PR #34235, against the statement in PR #25155 by nnkostov). It was ported here, and a bridge proves our `Statement` implies that platform's statement. The bridge handles the extra $\emptyset$ coordinate (it is always 0) and our closed-set $\{0\le P\}$ form of semialgebraicity.
  - *The argument.* Write $V=-\mathrm{Ingleton}_{AB}$ and $P=I(A;C|B)+I(B;C|A)+I(A;D|B)+I(B;D|A)$. Up to relabeling, these four terms are the conditions of the GMM/Boege conditional Ingleton inequality. The proof has three steps.
    1. A Behrend/Vandermonde incidence construction over $\mathbb F_q$ gives finite distributions with $V/P$ unbounded. So the conditional Ingleton inequality is *essentially conditional*, which answers the question Boege called "one of the most alluring open questions in this area".
    2. Dougherty–Freiling–Zeger's Theorem 10 family, proved in Lean by conditional copies, caps $V \le 2^{-1/(8P)}$ on a 2-parameter slice.
    3. A doubly-exponentially flat boundary is impossible for a semialgebraic set.
  - *Status of the claim.* No published proof was found for 2016–2026. The search was AI-only and needs human confirmation. A search snippet mentions a second proof on lefttosolve (Cárdenes Wuttig and Tindall), which we could not open. See `attempts/entropy-region/2026-11-29-claude-opus-5-5-lefttosolve-nonsemialgebraic.md`.
  - *History (before 2026-11-29: open):*
  - *The withdrawn claim.* Mejía and Montoya's arXiv:1510.02658 ("The almost-entropic regions are not semialgebraic") was **withdrawn** by the authors in v3 (22 Feb 2016), "due to a flaw in the proof of the main result".
  - *The GMM strategy.* Gómez, Mejía, and Montoya (*Int. J. Inf. Coding Theory* 4(1), 2017, Thm 22) show that non-semialgebraicity would follow if a specific conditional inequality were *essentially conditional*. That inequality is $I(A{:}C|D) = I(A{:}D|C) = I(B{:}C|D) = I(B{:}D|C) = 0 \Rightarrow H(A{:}B|C{:}D) \ge 0$ (Boege's notation for an Ingleton-type functional). Boege (arXiv:2502.20355, Feb 2025) states that "the question whether $H_4^*$ is semialgebraic is still open".
  - *Gaussian analogue.* Boege and Bouthat (arXiv:2606.23632, June 2026) solve the GMM problem for $4 \times 4$ positive definite matrices. They prove that the cone of absolutely bounded ratios of products of principal minors (the Gaussian analogue) is not polyhedral, and is **not semialgebraic over $\mathbb{Q}$**. Its semialgebraicity over $\mathbb{R}$ stays open. They note that "not enough is known about $\varphi_k$" to settle the entropic case.
  - *Bearing on the Lean statement.* `IsSemialgebraic4` allows real coefficients, so even a "not semialgebraic over $\mathbb{Q}$" result for $\bar\Gamma^*_4$ would not settle `Statement`.
  - *Note for the statement owner.* The docstring of `Problems/EntropyRegion.lean` still describes arXiv:1510.02658 as a live claim. That paper is withdrawn. Only the docstring needs a fix; `Statement` itself is unaffected.
- $\bar{\Gamma}^*_n$ is always a closed convex cone (Yeung); entropic vectors are
  asymptotically equivalent to group-characterizable vectors (Chan–Yeung 2002).
- Equivalence with network coding capacity regions (Yan–Yeung–Zhang implicit
  characterization) and consequences for secret sharing rates are well developed; the
  *explicit* characterization is open even for $n = 4$, and it is open whether
  membership in $\bar{\Gamma}^*_4$ is decidable.

## Literature and scope audit

The frozen proposition is real-coefficient semialgebraicity of the four-variable almost-entropic cone. Its disproof invokes the upstream theorem from Yohsuke Takahashi and the Left to Solve team, merged November 28, and transfers it across the coordinate and semialgebraicity conventions. It rules out finite semialgebraic descriptions, while a general characterization of the cone remains open. Mejía–Montoya’s withdrawn preprint is historical context. The later Gómez–Mejía–Montoya paper is a separate published contribution. Its detailed theorem numbering was not independently checked in this audit.

[Upstream PR #34235](https://github.com/lefttosolve2/open-math-agents/pull/34235) · [Gómez–Mejía–Montoya, published record](https://www.inderscience.com/info/inarticle.php?artid=81456)

[Audit record](../attempts/entropy-region/2026-12-05-sol-lit-audit.md)

## References

- Z. Zhang and R. W. Yeung, "On characterization of entropy function via information
  inequalities," IEEE Trans. Inf. Theory, 1998.
- F. Matúš, "Infinitely many information inequalities," Proc. IEEE ISIT, 2007.
- R. Dougherty, C. Freiling, and K. Zeger, "Non-Shannon information inequalities in
  four random variables," arXiv:1104.3602, 2011.
- T. H. Chan and R. W. Yeung, "On a relation between information inequalities and
  group theory," IEEE Trans. Inf. Theory, 2002.
- R. W. Yeung, *Information Theory and Network Coding*, Springer, 2008.
- C. Mejía and J. A. Montoya, "The almost-entropic regions are not semialgebraic," arXiv:1510.02658 (**withdrawn**, v3, 22 Feb 2016).
- A. Gómez, C. Mejía, and J. A. Montoya, "Defining the almost-entropic regions by algebraic inequalities," *Int. J. Inf. Coding Theory* 4(1):1–18, 2017 (as cited by Boege; not fetched).
- T. Boege, "The entropy profiles of a definable set over finite fields," arXiv:2502.20355 (Feb 2025).
- T. Boege and L. Bouthat, "Sharp inequalities for products of principal minors of positive definite matrices," arXiv:2606.23632 (June 2026).
