# Quantitative Inverse-Alphabet High-Noise Optimality of Dictators for the $q$-ary Courtade--Kumar Problem

**Plain-language summary:** When a uniformly random string over a $q$-letter alphabet passes through a memoryless $q$-ary symmetric channel with correlation parameter $\rho = 1 - \frac{q}{q - 1}\alpha$, the $q$-ary Courtade--Kumar problem asks whether copying a single input coordinate always maximizes the mutual information between a $q$-valued summary of the input and the noisy output. We prove this inequality---along with an exact characterization of equality (relabeled coordinate projections) and an explicit fiberwise quantitative stability deficit---for every alphabet size $q \ge 2$ and every blocklength $n \ge 1$ across the inverse-alphabet high-noise interval $0 < \rho \le 2^{-17}/q$. Every fiber of mass $p_z \ge 2^{-9}/q$ contributes at least $\rho^2 \varepsilon_z / (6 p_z)$ nats to the information deficit (where $\varepsilon_z$ is its degree-$\ge 2$ orthogonal energy), while every smaller or empty fiber contributes at least $\rho^2 / 80$ nats. Every theorem, proposition, and lemma is formally verified in Lean 4.

## Files

- `main.tex` — standalone LaTeX manuscript (`IEEEtran`, 12pt single-column).
- `references.bib` — complete BibTeX bibliography.
- `main.pdf` — compiled PDF (`tectonic -X compile main.tex`).
- `REVIEW.md` — editorial review, Lean 4 coverage ledger, and primary-source verification record.
