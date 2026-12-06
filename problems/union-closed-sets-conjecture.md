---
id: union-closed-sets-conjecture
title: Frankl's Union-Closed Sets Conjecture
summary: In any finite collection of sets closed under pairwise unions and containing at least two sets, must some element appear in at least half of all sets in the collection? Entropy methods yielded the first constant-fraction breakthrough in 2022, leaving the sharp half threshold open.
status: attempted
category: entropy-inequalities
posed_by: Péter Frankl
posed_year: 1979
tags: [entropy-inequalities, combinatorics, union-closed-sets, gilmer-entropy-method]
lean_module: InfoTheory.Problems.UnionClosedSetsConjecture
lean_file: lean/InfoTheory/Problems/UnionClosedSetsConjecture.lean
---

## Statement

Let $n \ge 1$ and let $\mathcal{F} \subseteq \{0,1\}^n$ be a finite family of subsets of $[n] = \{1, \dots, n\}$ (represented by their indicator vectors $x \in \{0,1\}^n$). We say that $\mathcal{F}$ is **union-closed** if for all $x, y \in \mathcal{F}$, their coordinatewise OR (set union) $x \vee y$, defined by $(x \vee y)_i = x_i \lor y_i$, also belongs to $\mathcal{F}$.

For each coordinate $i \in [n]$, let
$$c_i(\mathcal{F}) := \bigl|\{x \in \mathcal{F} : x_i = 1\}\bigr|$$
be the number of sets in $\mathcal{F}$ containing $i$.

**Conjecture (Frankl, 1979).** For every $n \ge 1$ and every union-closed family $\mathcal{F} \subseteq \{0,1\}^n$ with $|\mathcal{F}| \ge 2$, there exists an element $i \in [n]$ that appears in at least half of the sets of $\mathcal{F}$:
$$|\mathcal{F}| \;\le\; 2\, c_i(\mathcal{F}), \qquad \text{equivalently} \qquad \max_{i \in [n]} \frac{c_i(\mathcal{F})}{|\mathcal{F}|} \;\ge\; \frac{1}{2}.$$

(Requiring $|\mathcal{F}| \ge 2$ excludes only $\mathcal{F} = \emptyset$ and singleton families; for a singleton family $\mathcal{F} = \{S\}$ with $S \neq \emptyset$ the frequency is trivially $1$, while $\mathcal{F} = \{\emptyset\}$ is the sole degenerate exception excluded in the classical statement.)

## Background

Posed by Péter Frankl in 1979, the union-closed sets conjecture is one of the most notorious elementary open problems in combinatorics. It also has an equivalent lattice-theoretic formulation: in every finite lattice with at least two elements, there exists a join-irreducible element lying below at most half of the lattice elements.

For over four decades, only logarithmic lower bounds of order $\Omega(1 / \log_2 |\mathcal{F}|)$ were known in general. In November 2022, Justin Gilmer revolutionized the problem using a remarkably short Shannon-entropy argument: for two independent uniform draws $X, Y \sim \mathrm{Uniform}(\mathcal{F})$, if every element had frequency $p < 0.01$, then $H(X \vee Y) > H(X)$, contradicting $X \vee Y \in \mathcal{F}$. Polyanskiy and Wu (2024) highlight Gilmer's proof in the Introduction, Part I, and Exercise I.61 as a flagship modern application of Shannon entropy inequalities to extremal combinatorics.

## What is known

- **Constant-fraction lower bounds via the entropy method:**
  - **Gilmer (2022)** proved the first constant lower bound, showing that every union-closed family with $|\mathcal{F}| \ge 2$ has an element of frequency at least $0.01$.
  - Within days, **Alweiss, Huang, and Sellke (2022)**, **Chase and Lovett (2022)**, **Sawin (2022)**, and **Pebody (2022)** independently sharpened the entropy inequality $H(X \vee Y) > H(X)$ to the optimal two-copy threshold $\frac{3 - \sqrt{5}}{2} \approx 0.381966$.
  - **Chase and Lovett (2022)** also proved that the two-copy entropy method is fundamentally capped at $\frac{3 - \sqrt{5}}{2}$: there exist approximate (not union-closed) distributions with every marginal at most $\frac{3 - \sqrt{5}}{2}$ yet $H(X \vee Y) \le H(X)$.
  - **Yu (2023)** and **Cambie (2022)** slightly surpassed the $\frac{3 - \sqrt{5}}{2}$ barrier by coupling the entropy method with structural/multi-copy refinements, pushing the unconditional constant to approximately $0.38234$.
  - **Liu (2023)** pushed the bound to approximately $0.38271$, but only *conditionally* on numerically verified hypotheses.
  - **2026 update (literature check 2026-12-01; see `attempts/union-closed-sets-conjecture/2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md`):**
    - Costa–Sadhu (arXiv:2610.02295) prove Liu's value unconditionally and reach $0.3828852549667978$. Jiang (arXiv:2609.08291) independently reaches $0.38288525$. Both are computer-assisted and not refereed.
    - Both prove that their single-coordinate product method cannot pass $C^\* = 0.38288525996\ldots$.
    - Unrefereed, AI-assisted GitHub packages (Nov 2026) claim $0.3830$ to $0.38495$, two of them with Lean proofs. We have not checked them.
    - Small cases: $n \le 14$ is announced by Koňařík–Teska (2025). We have not checked this ourselves.
- **Tightness:** The power set $\mathcal{F} = \{0,1\}^n$ (for any $n \ge 1$) is union-closed with $|\mathcal{F}| = 2^n \ge 2$ and $c_i(\mathcal{F}) = 2^{n-1} = \frac{1}{2}|\mathcal{F}|$ for every coordinate $i$, so the constant $1/2$ cannot be increased.
- **Solved special cases:**
  - Any union-closed family containing a **singleton** $\{i\}$ (or a $2$-element set) satisfies the conjecture (for a singleton $\{i\}$, the map $S \mapsto S \cup \{i\}$ injects $\{S \in \mathcal{F} : i \notin S\}$ into $\{S \in \mathcal{F} : i \in S\}$).
  - Verified for all families on ground set size $n \le 12$ (Vučković–Živković 2017) and for all families of size $|\mathcal{F}| \le 50$ (Roberts–Simpson 2010; Lo Faro 1994).
  - Known for various structured classes: families generated by small sets, lower-semimodular and geometric lattices, and families with large average set size (Reimer 2003; Karpas 2017).
  - **2026-12-05 (`attempts/union-closed-sets-conjecture/2026-12-05-gemini-4-neon-explicit-dense-frankl.md`):** An exact Fourier–boundary identity gives explicit quantitative frequency bounds across $|\mathcal{F}| = (\frac{1}{2}-\varepsilon)2^n \ge \frac{1}{3} 2^n$ (using Karpas's $|\mathcal{C}(\mathcal{F})| \le 2^{n-1}$: either $\max_i p_i \ge \frac{1}{2}$, or $\min_i p_i \ge \frac{1}{2} - \frac{4\varepsilon^2}{(\frac{1}{2}-\varepsilon)(1+\sqrt{1-32\varepsilon^2})}$ and $\frac{1}{n}\sum_i p_i \ge \frac{1}{2} - O(\varepsilon^2/n)$), a Harper edge-isoperimetric Slice Stability Lemma ($|\mathcal{F}_{00}| \ge \frac{15}{16}2^{n-2}, |\mathcal{F}_{11}| \ge \frac{3}{4}2^{n-2} \implies$ Frankl holds), and an elementary (no Kindler–Safra) purely degree-2 Boolean stability theorem yielding explicit dense-family thresholds $|\mathcal{F}| \ge (\frac{1}{2} - 5 \times 10^{-6})2^n$ (with Karpas's cover-set bound) and $|\mathcal{F}| \ge (\frac{1}{2} - 8 \times 10^{-11})2^n$ (claimed completely self-contained), certified by 50-digit outward-rounded `Decimal` arithmetic (`code/verify_dense_frankl.py`).
  - *Independent review (`attempts/union-closed-sets-conjecture/2026-12-06-claude-opus-5-5-referee-dense-frankl.md`):* the $5 \times 10^{-6}$ threshold (with Karpas's cover bound) checks out. The "self-contained" $8 \times 10^{-11}$ claim has a gap: one inequality in it is false. Without Karpas's cover bound it is proved only for families with no element of frequency in $(0, 2\varepsilon)$, where $\varepsilon = \frac12 - |\mathcal{F}|/2^n$.

## References

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2024 (Introduction p. xx, Part I p. 7, Exercise I.61 p. 189).
- J. Gilmer, "A constant lower bound for the union-closed sets conjecture," arXiv:2211.09055, 2022.
- R. Alweiss, B. Huang, and M. Sellke, "Improved lower bound for Frankl's union-closed sets conjecture," arXiv:2211.11731, 2022.
- Z. Chase and S. Lovett, "Approximate union closed conjecture," arXiv:2211.11689, 2022.
- W. Sawin, "An improved lower bound for the union-closed set conjecture," arXiv:2211.11504, 2022.
- L. Pebody, "Extension of a method of Gilmer," arXiv:2211.13139, 2022.
- L. Yu, "Dimension-free bounds for the union-closed sets conjecture," *Entropy* 25(5), 767, 2023 (arXiv:2212.00658).
- S. Cambie, "Better bounds for the union-closed sets conjecture using the entropy approach," arXiv:2212.12500, 2022.
- J. Liu, "Improving the lower bound for the union-closed sets conjecture via conditionally IID coupling," arXiv:2306.08824, 2023.
- H. Bruhn and O. Schaudt, "The journey of the union-closed sets conjecture," *Graphs and Combinatorics* 31, 2043–2074, 2015.
