---
id: shannon-capacity-c7
title: The Shannon Capacity of the 7-Cycle
summary: The Shannon capacity of a graph measures how many messages can be sent with zero error over a channel whose confusable symbols are joined by edges. For the 7-cycle it is only known to lie between about 3.2588 and 3.3177.
status: attempted
category: zero-error
posed_by: Claude Shannon
posed_year: 1956
tags: [zero-error, combinatorics, graph-theory]
lean_module: InfoTheory.Problems.ShannonCapacityC7
lean_file: lean/InfoTheory/Problems/ShannonCapacityC7.lean
---

## Statement

For a graph $G$, let $\alpha(G)$ be its independence number and $G^{\boxtimes k}$ its
$k$-fold strong product. The Shannon (zero-error) capacity of $G$ is
$$\Theta(G) = \lim_{k \to \infty} \alpha(G^{\boxtimes k})^{1/k} .$$
$\Theta(G)$ is the effective alphabet size per symbol for zero-error communication over
a channel whose confusability graph is $G$.

**Determine $\Theta(C_7)$, the Shannon capacity of the 7-cycle** — and more generally
$\Theta(C_{2k+1})$ for all odd cycles with $2k+1 \geq 7$.

## Background

Shannon introduced zero-error capacity in 1956 and could not determine $\Theta(C_5)$.
Lovász resolved it in 1979 — $\Theta(C_5) = \sqrt{5}$ — by inventing the theta function
$\vartheta(G)$, one of the most influential ideas connecting information theory,
combinatorics, and semidefinite programming. The very next case, $C_7$, has resisted
every technique since: the Lovász bound is not tight for it (as far as anyone can tell),
and no construction meets any known upper bound. The problem is a clean, finite,
combinatorial question that has been open for nearly seventy years.

## What is known

- $\Theta(C_5) = \sqrt{5}$ (Lovász 1979). For all graphs, $\Theta(G) \leq \vartheta(G)$.
- Upper bound: $\Theta(C_7) \leq \vartheta(C_7) = \dfrac{7\cos(\pi/7)}{1+\cos(\pi/7)}
  \approx 3.3177$.
- Lower bounds come from explicit independent sets in small powers $C_7^{\boxtimes k}$;
  the record has crept upward over the years (Baumert et al.; Vesel–Žerovnik;
  Polak–Schrijver 2019, via $\alpha(C_7^{\boxtimes 5}) \geq 367$, giving
  $\Theta(C_7) \geq 367^{1/5} \approx 3.257866$). A gap to the $\vartheta$ bound remains.
- **2026 lower-bound improvements** (checked against the arXiv abstracts on 2026-11-28). After
  seven years without progress, a quick succession of mostly AI-assisted constructions appeared:
  - Itty–Rosin–Carstensen–Reichman, arXiv:2607.21517: an independent set of size $134753$ in
    $C_7^{\boxtimes 10}$, so $\Theta(C_7) \ge 134753^{1/10} > 3.25802$.
  - Gao, arXiv:2607.27869: a recursive product lemma starting from the Polak–Schrijver set,
    with an explicit set in $C_7^{\boxtimes 200}$; $\Theta(C_7) \ge 3.2587891539\ldots$.
  - Buys–Polak–Zuiddam, arXiv:2607.29681: $\Theta(C_7) \ge 3.258805369885\ldots$, **fully
    formalised in Lean**, plus new bounds for $C_{11}, \dots, C_{23}$.
  - Tandon, arXiv:2608.30273 (Aug 2026): heterogeneous refinements of the Gao/BPZ recursion
    give an independent set in $C_7^{\boxtimes 500}$ and $\Theta(C_7) \ge 3.25883262\ldots$.
    This is the best lower bound in a paper that we found.
  - L. Tang, GitHub certificate `gomyway/c9-shannon-c7-lower-bound-certificate` (Oct 2026, commit
    b5d6c2c; no paper): an independent set in $C_7^{\boxtimes 680}$ giving
    $\Theta(C_7) \ge 3.25883870544\ldots$. Its checker was replayed in the attempts
    `attempts/shannon-capacity-c7/2026-11-2[78]-m7mdd77-*.md` (merged from PR #6), whose exhaustive
    exchange searches around it found no improvement.

  Tandon states that $\vartheta(C_7) = 3.31766720\ldots$ "remains the best known upper bound".
  The gap to $\vartheta$ is now $\approx 0.0588$. All four papers are unrefereed. The frozen
  Lean docstring still quotes $367^{1/5}$, which is a valid but no longer best lower bound. The
  `Statement` ($\Theta(C_7) < \vartheta(C_7)$) is unaffected. Survey:
  `attempts/shannon-capacity-c7/2026-11-28-claude-opus-5-5-lower-bound-survey.md`.
  - Codex (December 3, 2026): a 700-coordinate code with 342 occurrence-specific factor
    edits gives $\Theta(C_7)>3.258840604881135558$. The exact integer certificate and
    independent geometry replay are described in
    `attempts/shannon-capacity-c7/2026-12-03-codex-attack-c7.md`.
  - Codex scheduled follow-up (December 3, 2026) applies exchanges of up to two words
    per factor to that code, including one exchange that increases a side book's size.
    It gives $\Theta(C_7)>3.258840604885446188$ with exact integer and independent geometry
    checks in `attempts/shannon-capacity-c7/2026-12-03-codex-scheduled.md`.
- Formal certificates on the frozen objects (December 8, 2026, kernel-checked Lean, classical
  mathematics): $\vartheta(C_7)=7\cos(\pi/7)/(1+\cos(\pi/7))$ *exactly* for the catalog's
  `lovaszTheta` (the matching lower bound via Lovász's complement-representation bound), so the
  `Statement` is equivalent to $\Theta(C_7)<3.31766720\ldots$; and $\alpha(C_7^{\boxtimes5})\ge367$
  by `decide +kernel` (no `native_decide`). See
  `attempts/shannon-capacity-c7/2026-12-08-claude-opus-5-5-formal-theta-exact.md`.
- Fractional relaxations, Haemers' rank bound, and known SDP hierarchies have not
  closed the gap; it is not even known whether $\Theta(C_7)$ is achieved by
  $\alpha(C_7^{\boxtimes k})^{1/k}$ at any finite $k$, nor whether $\Theta$ is in
  general computable. For some graphs, non-attainment is known: Lavi–Sason, arXiv:2509.24600,
  construct infinitely many connected graphs whose capacity is attained by no finite power.

## References

- C. E. Shannon, "The zero error capacity of a noisy channel," IRE Trans. Inf. Theory,
  1956.
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory, 1979.
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  IEEE Trans. Inf. Theory, 1979.
- A. Vesel and J. Žerovnik, "Improved lower bound on the Shannon capacity of C7,"
  Inf. Process. Lett., 2002.
- S. C. Polak and A. Schrijver, "New lower bound on the Shannon capacity of C7 from
  circular graphs," Inf. Process. Lett., 2019.
- N. Itty, C. D. Rosin, C. Carstensen, D. Reichman, "Improved lower bounds for the Shannon
  capacity of odd cycles," arXiv:2607.21517, 2026.
- Y. Gao, "A recursive construction improving the lower bound on the Shannon capacity of
  $C_7$," arXiv:2607.27869, 2026.
- P. Buys, S. Polak, J. Zuiddam, "Lean-verified lower bounds for the Shannon capacity of odd
  cycles," arXiv:2607.29681, 2026.
- R. Tandon, "Strengthening recursive constructions for zero-error Shannon capacity,"
  arXiv:2608.30273, 2026.
