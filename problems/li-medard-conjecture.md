---
id: li-medard-conjecture
title: The Li–Médard Conjecture on Noisy Boolean Functions
status: open
category: entropy-inequalities
posed_by: Jiange Li and Muriel Médard
posed_year: 2018
tags: [entropy-inequalities, boolean-functions, noise-stability, discrete-fourier]
lean_module: InfoTheory.Problems.LiMedardConjecture
lean_file: lean/InfoTheory/Problems/LiMedardConjecture.lean
formal_status: claimed-resolved
formal_status_note: "Lei Yu, arXiv:2611.00868v1 (31 Oct 2026, unrefereed), Thm 1: proves the frozen Statement (q in (1,2); q = 2 is Parseval), but only assuming its Prop. 2, quoted from Prop. 3.5 of an unrefereed OpenAI manuscript (Hellinger contraction with arbitrary Boolean output bias, 24 Sep 2026) that has no Lean proof. The part independent of that input covers rho <= 0.543. Paper and statement match checked 2026-11-28; the proof has not been refereed"
---

## Statement

Let $X \sim \mathrm{Uniform}(\{0,1\}^n)$ and let $Y$ be the output of the memoryless binary symmetric channel $\mathsf{BSC}(\alpha)^n$ with crossover probability $\alpha \in (0, 1/2)$ (equivalently noise correlation $\rho = 1 - 2\alpha \in (0, 1)$). For a Boolean function $f : \{0,1\}^n \to \{0,1\}$, let $T_\rho f : \{0,1\}^n \to [0,1]$ denote the Bonami–Beckner noise operator:
$$(T_\rho f)(y) = \mathbb{E}[f(X) \mid Y = y] = \sum_{x \in \{0,1\}^n} (1-\alpha)^{n - d_H(x,y)} \alpha^{d_H(x,y)} f(x).$$

**Conjecture (Li–Médard, 2018).** For every $n \ge 1$, every crossover probability $\alpha \in (0, 1/2)$, every exponent $q \in (1, 2]$, and every balanced Boolean function $f : \{0,1\}^n \to \{0,1\}$ (meaning $|\{x : f(x) = 1\}| = 2^{n-1}$),
$$\mathbb{E}\!\left[(T_\rho f(Y))^q\right] \;\le\; \frac{\alpha^q + (1 - \alpha)^q}{2},$$
with equality achieved by dictator functions $f(x) = x_i$ (and their complements $f(x) = 1 - x_i$).

## Background

The Li–Médard conjecture sits at the heart of the modern program linking information theory, noise stability, and extremal analysis of Boolean functions. It generalizes the $q = 2$ noise-stability inequality $\mathbb{E}[(T_\rho f)^2] \le \frac{1}{4}(1 + \rho^2)$ — which follows immediately from Parseval's identity — to all exponents $q \in (1, 2]$. Differentiating both sides at $q = 1^+$ recovers the balanced case of the Courtade–Kumar most-informative Boolean function conjecture:
$$I(f(X); Y) = 1 - \mathbb{E}[h(T_\rho f(Y))] \;\le\; 1 - h(\alpha).$$
More broadly, the inequality asks whether dictator functions maximize $q$-th moments of posterior beliefs $(T_\rho f)(Y)$ over the hypercube, connecting directly to $q$-player non-interactive correlation distillation (NICD) and $\Phi$-stability for convex test functions $\Phi$.

## What is known

- **Case $q = 2$:** Holds unconditionally for all $n \ge 1$ and all $\alpha \in (0, 1/2)$ by Fourier expansion (Parseval's identity), since $\mathbb{E}[(T_\rho f)^2] = \frac{1}{4} + \sum_{S \ne \emptyset} \rho^{2|S|} \hat{f}(S)^2 \le \frac{1}{4} + \frac{1}{4}\rho^2 = \frac{1}{2}(\alpha^2 + (1-\alpha)^2)$.
- **Failure for large $q$:** For sufficiently large $q$ (not restricted to $q \in (1, 2]$), dictators are *not* global maximizers: for instance, the 3-bit majority function $\mathrm{Maj}_3$ attains $(T_\rho \mathrm{Maj}_3)(1,1,1) = \frac{1}{2} + \frac{3}{4}\rho - \frac{1}{4}\rho^3 > \frac{1}{2} + \frac{1}{2}\rho = 1 - \alpha$, which dominates the dictator moment $\frac{1}{2}(\alpha^q + (1-\alpha)^q)$ once $q$ is large enough.
- **Equivalence with balanced Courtade–Kumar (Barnes–Özgür, 2020):** For *balanced* $f$, the balanced Courtade–Kumar conjecture is essentially equivalent to the **symmetrized** Li–Médard inequality $\mathbb{E}[(T_\rho f)^q + (1 - T_\rho f)^q] \le \alpha^q + (1-\alpha)^q$. The tool is Laguerre's rule of signs for $q \mapsto \sum_k c_k \lambda_k^q$, which shows that dictator optimality at one exponent $\hat q \in (0, 2)$ propagates to every $q \in [\hat q, 2)$. The frozen statement is the **one-sided** inequality. Applied to $f$ and $1 - f$ it implies the symmetrized one, but the converse is not known. So the September 2026 resolution of Courtade–Kumar (see `courtade-kumar.md`) gives the symmetrized inequality for all $q \in (1, 2]$, but not the frozen statement.
- **High-noise regime:** Following Samorodnitsky's (2016) breakthrough on noisy Boolean functions, the conjecture holds in a neighborhood of $\alpha = 1/2$ (small $\rho$).
- **Local optimality and balanced progress (Yu, 2024; accepted in *Ann. Appl. Probab.* per arXiv v5):** Lei Yu proved local optimality of dictators for $\Phi$-stability among balanced Boolean functions. His global ranges are for the balanced Courtade–Kumar conjecture ($\rho \in [0, 0.914]$) and for the **symmetrized** Li–Médard conjecture ($q \in [1.36, 2)$ for all $\rho$; $q \in (1, 1.36)$ for $\rho \le 0.914$).
- **Claimed resolution, conditional on an external manuscript (Yu, arXiv:2611.00868v1, submitted 31 Oct 2026, unrefereed):** L. Yu, *"Noise Stability on the Hypercube: Order 7/8"* (27 pp., cs.IT/math.PR, single version as of 2026-11-28). Theorem 1 opens with *"Assume proposition 2"*. It states that for every $n \ge 1$, every balanced $f$, every $\rho \in [0, 1]$ and every $7/8 \le a < 1$, $\mathbb{E}[(T_\rho f)^a] \ge M_a(\rho) := (p^a + \bar p^a)/2$, with equality for $0 < \rho < 1$ only at signed dictators. "In particular" the reverse inequality, i.e. this catalog's Statement, holds for every $q \in (1, 2)$, by an upward exponent transfer (his Prop. 1, citing Barnes–Özgür and Yu 2024). With the Parseval case $q = 2$, this is exactly the frozen Statement: same $T_\rho$, same balance condition, same right-hand side. The paper works on $\{-1,1\}^n$, a relabeling of $\{0,1\}^n$.
  - The proof splits by correlation. **Low correlations, $\rho \le 0.543$ (Prop. 4)** use reverse hypercontractivity (Mossel–Oleszkiewicz–Sen), Yu 2024 Thm 4.6, a first-level Fourier weight bound, and explicit scalar majorants. **High correlations, $\rho \ge \sqrt{184}/25 \approx 0.5426$ (Prop. 6)** transfer a lower bound on asymmetric Hellinger kernels (Prop. 2) to the $7/8$-moment through a two-contact scalar minorant.
  - **The external input.** Prop. 2 is quoted from Prop. 3.5 and Table 1 of *OpenAI, "Hellinger contraction with arbitrary Boolean output bias"* (manuscript dated 24 Sep 2026, publicly posted 6 Oct 2026 at `github.com/openai/math`, `preprints/`). That manuscript is unrefereed and not on arXiv. Its proof rests on finite exact-arithmetic certificates (its Lemma 3.4, Appendix B). It has **no** Lean formalization: the OpenAI repository's Lean notes cover only the companion Courtade–Kumar paper. Yu's Mathematica checks explicitly exclude Prop. 2, and his companion file `NoiseStability_CAS_Verification.wl` is not attached to the arXiv record.
  - **Part independent of the OpenAI input.** Prop. 4 does not use Prop. 2. Laguerre's rule also runs at a fixed $\rho$. Together they give the frozen Statement for $\rho \le 0.543$ (crossover $\alpha \ge 0.2285$), relying only on Yu's own (unrefereed) paper and its cited published inputs. See `attempts/li-medard-conjecture/2026-11-28-claude-opus-5-5-yu-verification.md`.
- **Status of the frozen Statement:** Open, pending verification of the OpenAI Hellinger manuscript's Prop. 3.5 and of Yu's arXiv:2611.00868. No Lean proof exists. A floating-point check of all monotone balanced $f$ with $n \le 5$ finds no counterexample on a $(q, \alpha)$ grid; by coordinate sorting, monotone $f$ suffice. This is evidence, not proof (same attempt file).

## References

- J. Li and M. Médard, "Boolean functions: Noise stability, non-interactive correlation distillation, and mutual information," *Proc. IEEE Int. Symp. Information Theory (ISIT)*, 2018. Journal version: *IEEE Trans. Inf. Theory* 67(2):778–789, 2021, doi:10.1109/TIT.2020.3041028, arXiv:1801.04462. The conjecture is Conjecture 4.4 there: "For 1 ≤ α ≤ 2, the dictator function maximizes E(T_ε f)^α within the class of balanced Boolean functions." (This entry previously gave arXiv:1801.03344, which is an unrelated paper.)
- T. A. Courtade and G. R. Kumar, "Which Boolean functions maximize mutual information on noisy inputs?" *IEEE Trans. Inf. Theory*, 60(8):4515–4525, 2014.
- A. Samorodnitsky, "On the entropy of a noisy function," *IEEE Trans. Inf. Theory*, 62(10):5446–5464, 2016.
- L. Barnes and A. Özgür, "The Courtade–Kumar most informative Boolean function conjecture and a symmetrized Li–Médard conjecture are equivalent," *Proc. IEEE ISIT*, 2020 (arXiv:2004.01277).
- L. Yu, "Local optimality of dictator functions with applications to Courtade–Kumar and Li–Médard conjectures," arXiv:2410.10147, 2024 (v5, Apr 2026: accepted in *Ann. Appl. Probab.*).
- L. Yu, "Noise stability on the hypercube: Order 7/8," arXiv:2611.00868v1, 31 Oct 2026 (unrefereed; Theorem 1 assumes Prop. 2, taken from the OpenAI manuscript below).
- OpenAI, "Hellinger contraction with arbitrary Boolean output bias," manuscript, 24 Sep 2026, `https://github.com/openai/math/tree/main/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026` (unrefereed; no Lean formalization).
- E. Mossel, K. Oleszkiewicz and A. Sen, "On reverse hypercontractivity," arXiv:1108.1210.
