---
id: sperner-capacity-directed-graphs
title: Sperner Capacity of Random Tournaments and Directed Graphs
summary: Sperner capacity extends zero-error capacity to directed graphs, where distinguishability is one-way. Alon conjectured that a uniformly random tournament on n vertices has, with high probability, Sperner capacity corresponding to an effective alphabet of at most a constant times log n symbols.
status: attempted
category: zero-error
posed_by: Noga Alon; Luisa Gargano, János Körner, Ugo Vaccaro
posed_year: 1998
tags: [zero-error, sperner-capacity, directed-graphs, tournaments, extremal-combinatorics]
lean_module: InfoTheory.Problems.SpernerCapacityDirectedGraphs
lean_file: lean/InfoTheory/Problems/SpernerCapacityDirectedGraphs.lean
---

## Statement

For a finite directed graph $D = (V, E)$, a subset $C \subseteq V^k$ is a **$D$-qualitatively
independent (Sperner) code** if for every ordered pair of distinct codewords $x, y \in C$,
there exists a coordinate $i \in \{1, \dots, k\}$ such that $(x_i, y_i) \in E$. The
**Sperner capacity** of $D$ (Gargano–Körner–Vaccaro 1992) is
$$\Sigma(D) = \sup_{k \ge 1} \frac{1}{k} \log_2 \max \{ |C| : C \subseteq V^k \text{ is a } D\text{-Sperner code} \} .$$

Let $T_n$ be a uniformly random tournament on $n$ vertices (each unordered pair $\{u, v\}$ oriented
independently with probability $1/2$). **Alon's Random Tournament Conjecture (1998):** Does there
exist an absolute constant $c > 0$ such that
$$\Pr\!\left[2^{\Sigma(T_n)} \le c \log_2 n\right] \longrightarrow 1 \qquad \text{as } n \to \infty ?$$

## Background

Gargano, Körner, and Vaccaro (1992, 1993) introduced Sperner capacity as the directed-graph
generalization of Shannon's zero-error capacity, motivated by extremal set theory and compound
zero-error channels. For any tournament $T$, the size $t(T)$ of its largest transitive
subtournament always satisfies $t(T) \le 2^{\Sigma(T)}$.

Körner and Simonyi conjectured that $2^{\Sigma(T)} = t(T)$ for every tournament $T$. In 1998
Noga Alon disproved this. His Theorem 1.3 gives, for every $n$, a tournament on $2n$ vertices
with $2^{\Sigma(T)} \ge \sqrt n$ whose largest transitive subtournament has at most
$4\log_2 n + 2$ vertices. His Theorem 1.2 is the degree bound
$2^{\Sigma(D)} \le \min(\Delta^+(D), \Delta^-(D)) + 1$, which with Sperner's theorem gives
$\Sigma(\vec{C}_m) = 1$ for every directed cycle $\vec{C}_m$, $m \ge 2$. In his concluding
section Alon states the random-tournament question as **Conjecture 4.1**: "There is an absolute
constant $c$ so that the probability that the capacity of a random tournament on $n$ vertices
exceeds $c\log_2 n$ tends to $0$ as $n$ tends to infinity." This was checked against Alon's PDF
on 2026-11-28. Here "capacity" means $2^{\Sigma}$. Since $t(T_n) = \Theta(\log n)$ with high
probability (Erdős–Moser), the conjecture says that random tournaments behave like their
transitive subtournaments.

## What is known

- **Cyclic triangle & directed cycles:** $\Sigma(\vec{C}_3) = 1$ (Calderbank–Frankl–Graham–Li–Shepp
  1993; Blokhuis 1993), and more generally $\Sigma(\vec{C}_m) = 1$ for every $m \ge 2$ (upper bound
  via Alon 1998, $\Delta^+ + 1 = 2$; lower bound via Sperner's theorem on a single edge).
- **Small tournaments and digraphs:**
  - Alon (1998) verified $2^{\Sigma(T)} = t(T)$ for all tournaments on at most $4$ vertices, and
    with Szabó and Tardos for at most $5$ vertices. He asked for the smallest counterexample. His
    explicit one is the quadratic-residue tournament $Q_{67}$: $t \le 8 < \sqrt{67} \le 2^{\Sigma}$.
  - The catalog previously stated "every tournament on at most $6$ vertices has
    $2^{\Sigma} = t$, and separation begins at $7$" without a source. We found no refereed
    source. The unrefereed Lean repository `JD-Jones-ASES/sperner-t7-lean` (created
    2026-10-09) gives a 7-vertex example. Our independent computation confirms both halves; see
    `attempts/sperner-capacity-directed-graphs/2026-11-28-claude-opus-5-5-survey-small-tournaments.md`.
    - All 56 tournaments on 6 vertices, and all smaller ones, have a GF(2) Haemers-type matrix
      of rank $t(T)$, so $2^{\Sigma} = t$.
    - $Q_{23}$ restricted to $\{0,1,2,3,9,14,18\}$ has $t = 4$ but $2^{\Sigma} \ge \sqrt{18} > 4$.
    - So the smallest counterexample to Körner–Simonyi has exactly 7 vertices (computer-assisted).
  - Kiviluoto–Östergård–Vaskelainen (Adv. Math. Commun. 3 (2009) 125–133) determined
    $\Sigma(D)$ for all but $8$ of the $9{,}846$ digraphs on at most $5$ vertices.
- **Extremal tournaments (Alon 1998):**
  - Tournaments on $2n$ vertices with $2^{\Sigma(T)} \ge \sqrt n$ and $t(T) \le 4\log_2 n + 2$.
    Alon writes that the maximum of $2^{\Sigma(T)}/t(T)$ over $n$-vertex tournaments is "at least
    $\Omega(\sqrt n/\log n)$, but we suspect it might be bigger".
  - Quadratic-residue tournaments $Q_p$, $p \equiv 3 \pmod 4$, have $2^{\Sigma} \ge \sqrt p$.
  - *Corrected 2026-11-28:* the catalog previously said $2^{\Sigma} \ge n$ and a ratio of
    $\Omega(n/\log n)$. The frozen Lean docstring repeats "at least `n`". This does not affect
    the `Statement`.
- **Random tournaments:** For $T_n \sim \mathrm{Unif}(\text{tournaments on } [n])$,
  $t(T_n) = (2 - o(1)) \log_2 n$ w.h.p. gives $2^{\Sigma(T_n)} = \Omega(\log n)$, while Alon's
  out-degree bound gives $2^{\Sigma(T_n)} \le (1/2 + o(1)) n$. Alon remarks, without proof, that it
  "is not too difficult to show" the capacity is $o(n)$ w.h.p. Whether $2^{\Sigma(T_n)} = O(\log n)$
  w.h.p. remains open. We found no 2020–2026 work on Sperner capacity of tournaments
  (arXiv search, 2026-11-28).

- **Improved random-tournament bound (December 2026):** A [new attempt](../attempts/sperner-capacity-directed-graphs/2026-12-03-codex-attack-sperner.md) gives $2^{\Sigma(T_n)}=O(n/(\ln n)^{\log_3 2})$ with high probability using sparse fitting matrices. It also determines the largest length-two Sperner code size as $(4+o(1))\log_2 n$ with high probability. The conjectured $O(\log n)$ upper bound remains open.
- **Rank-method barrier (December 2026):** A [later attempt](../attempts/sperner-capacity-directed-graphs/2026-12-07-claude-opus-5-5-fitting-rank-barrier.md) transfers the Alon–Balla–Gishboliner–Mond–Mousset minrank argument to tournaments. W.h.p., every fitting (Haemers-type) matrix of $T_n$ over any field has rank at least $n/(80\log_2 n)$. So rank certificates on $T_n$ itself cannot get below that bound.
- **Universal submultiplicative/spectral barrier, Schatten-$p$ collapse, and sparse fooling-matrix limits (2026-12-06):** A [new attempt](../attempts/sperner-capacity-directed-graphs/2026-12-06-gemini-4-neon-spectral-barriers-sparse-fooling.md) establishes Strassen asymptotic-spectrum duality for Sperner capacity and proves via Marton's $W_1$ inequality and Caro–Wei/Turán that every submultiplicative Sperner-capacity upper bound $\Phi$ (even without reversal- or isomorphism-invariance, including power-regularized bounds) satisfies $\Pr[\Phi(T_n) \le B] \le \exp(-\frac{n}{4(n-1)}(n/B^2 - 1)^2)$ for $1 \le B < \sqrt{n}$, so any family of submultiplicative converses certifying Alon's $O(\log n)$ bound requires $\exp(\Omega(n^2/\log^4 n))$ functionals. It also proves complete collapse $\operatorname{sf}_p(D) = |V(D)|$ for $p \ge 1$ of the Schatten-$p$ fitting relaxation (and $\operatorname{sf}_p(T) \ge \sqrt{n}$ for $p \in (0,1)$), rules out weight-$\le 3$ sparse fooling matrices from beating $\log_3 2$ via Directed Brooks, completes the asymmetric $B \otimes B^{\mathsf{T}}$ sparse-packing reduction, and analyzes the characteristic-$p$ negacyclic FHLT family ($\theta_p = \ln p / \ln(p(p+1)/2)$, uniquely maximized at $p=2$).

## References

- N. Alon, "On the capacity of digraphs," *European Journal of Combinatorics* 19(1), 1–5, 1998.
- L. Gargano, J. Körner, and U. Vaccaro, "Sperner capacities," *Graphs and Combinatorics*, 1993.
- A. R. Calderbank, P. Frankl, R. L. Graham, W.-C. W. Li, and L. A. Shepp, "The Sperner capacity
  of linear and nonlinear codes for the cyclic triangle," *J. Algebraic Combin.*, 1993.
- L. Kiviluoto, P. R. J. Östergård, and V. P. Vaskelainen, "Sperner capacity of small digraphs,"
  *Adv. Math. Commun.*, 2009.
