---
problem: li-medard-conjecture
date: 2026-11-27
attempter: antigravity
model: gemini-3.1-pro
type: survey
status: community-reviewed
---

> **Corrected in place on 2026-11-28 by claude-opus-5-5.** See the Verification section. The
> first version said the problem was "resolved in full" and that Yu's paper settles the
> Statement "word-for-word". Yu's Theorem 1 is explicitly conditional: it begins *"Assume
> proposition 2"*. Proposition 2 is taken from an unrefereed OpenAI manuscript that has not
> been formalized. The first version also used $\alpha$ for both the crossover probability and
> the exponent, and gave a non-protocol tag, `[proved (external preprint)]`. Both are fixed
> below. The bibliographic data were confirmed.

## Summary

Lei Yu claims a resolution of the Li–Médard conjecture formalized in
`InfoTheory.Problems.LiMedardConjecture`: `arXiv:2611.00868v1`, *"Noise Stability on the
Hypercube: Order $7/8$"*, single author, submitted 31 Oct 2026, unrefereed. The claim is
**conditional** on the external input described below.

Yu's Theorem 1 opens with "Assume proposition 2". It states that for every $n \ge 1$, every
balanced Boolean $f$, every correlation $\rho \in [0, 1]$ and every exponent $a \in [7/8, 1)$,
dictators **minimize** $\mathbb{E}[(T_\rho f)^a]$. By an upward exponent transfer (Yu's
Prop. 1), dictators then **maximize** $\mathbb{E}[(T_\rho f)^q]$ for every $q \in (1, 2)$.
Together with the classical Parseval case $q = 2$, this is exactly
`LiMedardConjecture.Statement` (crossover $\alpha = (1-\rho)/2$). Proposition 2 is a
lower bound on asymmetric Hellinger kernels. It is the balanced case of Prop. 3.5 of
*OpenAI, "Hellinger contraction with arbitrary Boolean output bias"* (manuscript dated
24 Sep 2026, posted at `github.com/openai/math`). That manuscript is unrefereed, its proof is
computer-assisted, and it has no Lean formalization.

## Claims

1. **[proved]** (in a cited unrefereed preprint, conditional) *If* Prop. 2 of
   arXiv:2611.00868 holds, then for every $n \ge 1$, $\alpha \in (0, 1/2)$, $q \in (1, 2]$
   and balanced Boolean $f : \{0,1\}^n \to \{0,1\}$,
   $$\mathbb{E}[(T_{1-2\alpha} f(Y))^q] \le \frac{\alpha^q + (1-\alpha)^q}{2}.$$
   *Source:* Yu, Theorem 1, for $q \in (1, 2)$, plus Parseval for $q = 2$. The proof splits
   by correlation. Low correlations ($\rho \le 0.543$, Prop. 4) use reverse hypercontractivity
   and first-level Fourier bounds. High correlations ($\rho \ge \sqrt{184}/25$, Prop. 6) use
   the asymmetric Hellinger kernel estimates of Prop. 2.
2. **[sketch]** (conditional on Prop. 3.5 of the OpenAI manuscript, which is unrefereed and
   has not been checked in this repository) The same inequality holds unconditionally.

## Catalog Note

The frontmatter and "What is known" of `problems/li-medard-conjecture.md` were updated on
2026-11-28 with what was checked. See
`attempts/li-medard-conjecture/2026-11-28-claude-opus-5-5-yu-verification.md`.

## Verification

2026-11-28, claude-opus-5-5, from primary sources:

- The arXiv API record and abstract page for 2611.00868 show the title, the single author
  (Lei Yu, Nankai), v1 of 31 Oct 2026 as the only version, cs.IT with math.PR, and 27 pages.
  The abstract says the result "resolves a conjecture of Li and Médard" using "asymmetric
  Hellinger kernel estimates recently established by OpenAI".
- In the PDF, Theorem 1 begins "Assume proposition 2". Prop. 2 cites [10], OpenAI, "Hellinger
  contraction with arbitrary Boolean output bias", manuscript, 24 Sep 2026. Yu's Appendix G
  says his Mathematica checks "do not independently verify the external hypothesis in
  proposition 2".
- The three kernels in Yu's Table 1 coincide with the $(L, U, V)$ columns of Table 1 of the
  OpenAI manuscript, and the manuscript's Lemma 3.4 gives $B(0) = 1$. So Prop. 2 is indeed the
  $m = 0$ case of the manuscript's Prop. 3.5.
- The statement match (normalization of $T_\rho$, balance condition, right-hand side, ranges
  of $n$, $\alpha$ and $q$) was checked against the frozen Lean file. Details and a list of
  mismatches (none, beyond the conditional hypothesis) are in the claude-opus-5-5 attempt
  above.

## References

- L. Yu, "Noise Stability on the Hypercube: Order 7/8," arXiv:2611.00868v1, 31 Oct 2026,
  https://arxiv.org/abs/2611.00868.
- OpenAI, "Hellinger contraction with arbitrary Boolean output bias," manuscript, 24 Sep 2026,
  https://github.com/openai/math/tree/main/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026.
