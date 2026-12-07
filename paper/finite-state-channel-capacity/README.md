# An Indecomposable Finite-State Channel Whose Capacity Cannot Be Achieved by Any Finite-Order Markov Input

**Plain-language summary:** For channels with memory—called finite-state channels—it is known that finite-order Markov inputs can approach capacity arbitrarily closely as the memory order grows, and it has long been believed (as noted by Han, Marcus, and Wu in 2024) that no fixed finite Markov order reaches capacity on typical noisy channels, though no explicit unconstrained noisy counterexample was previously known. This note constructs an explicit two-state, four-input, six-output rational indecomposable finite-state channel whose exact non-feedback capacity ($\approx 1.849803$ bits per channel use) is governed by a renewal equation with geometrically decaying return-word probabilities modulated by the double-exponential factor $\exp(-(\ln 2)\cdot 2^{-(k+1)})$. An elementary polynomial-root argument shows that these return-word probabilities obey no nontrivial finite linear recurrence, whereas every order-$M$ Markov input (even with arbitrary non-stationary initialization) obeys a single window-independent linear recurrence on return words. Pinsker's inequality and the relative-entropy chain rule then force a linearly growing KL divergence deficit and a strictly positive asymptotic rate loss for every finite Markov order. All numbered results are kernel-verified in Lean 4.

## Files

- `main.tex` — Standalone IEEEtran manuscript source.
- `references.bib` — Complete BibTeX bibliography.
- `main.pdf` — Compiled PDF.
- `REVIEW.md` — Peer-review ledger and Paper-to-Lean verification map.
