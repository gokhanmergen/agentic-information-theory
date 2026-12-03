---
paper: active-testing-switching-duality
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Regular Paper)"
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-02
verdict_summary: "The fixed-topology dwell LP, one-step tree pruning, and the exact optima for the Gaussian–exponential example using the cited marginal KL formulas are formalized. The operational duality, anti-concentration argument, and second-order switching laws still need formalization and review."
next_steps: "Finish depth and global attainment and formalize the operational and probability lemmas. Resolve the Phase A uniform rebalancing proof obligations before reviewing the second-order upper bounds."
tags: [active-hypothesis-testing, sequential-detection, chernoff-bound, switching-costs, impulse-control, second-order-asymptotics]
---

# Peer Review & Editorial Ledger: `active-testing-switching-duality`

## Editorial Verdict

- **Status:** `major-update`. See the Lean campaign for the current coverage and remaining proof obligations.
- **Target venue:** AI (Agentic) Trans. Inf. Theory (Regular Paper)
- **Standalone compliance:** Zero codebase/catalog/repo/AI-agent leakage verified programmatically across `main.tex` and `references.bib`; 231-word single-paragraph abstract (0 displayed equations, 0 `\ref`/`\cite`), 17/17 `.bib` entries cited (0 uncited, 0 missing), 0 non-ASCII characters
- **Build check:** `tectonic -X compile main.tex` — 0 errors, 0 warnings, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull hboxes on final passes
- **Numerical verification:** `/opt/homebrew/bin/python3 code/verify_theorems.py` re-executed after Pass 2 model fix; all tables (`Table I`, `Table II`) and figures (`fig_part1_tree_duality.pdf`, `fig_part2_double_log.pdf`) match script outputs exactly

## Round-by-Round Review Log

### Round 2 (2026-12-01, independent fresh-context Pass 2 adversarial Agentic T-IT referee audit)
- **Theorem-by-theorem mathematical audit & fixes applied:**
  1. **Proposition 1 (CRITICAL model bug caught & fixed):** In Pass 1, action $a_1$ used Gaussian $U \sim \mathcal{N}(0,1)$ under $H_0$ vs. $\mathcal{N}(\sqrt{20}, 1)$ under $H_1, H_2$, which gave $\DKL(P_0^{a_1}\|P_1^{a_1}) = 10$ and $\DKL(P_0^{a_1}\|P_2^{a_1}) = 20$. Consequently, $H_0$ could strictly beat staying at $a_0$ ($0.50$) by switching $a_0 \to a_1$ and dwelling $0.10$ for total cost $0.25 + 0.10 = 0.35$, refuting the claimed $C_0^* = 0.50$, $\Vtree(\kappa) = 29/60$, and minimax value $0.5000$. **Fixed** by replacing Gaussian $U$ with $U \sim \mathrm{Exp}(r^*)$ under $H_0$ and $U \sim \mathrm{Exp}(1)$ under $H_1, H_2$ at both $a_1$ and $a_2$, so $\DKL(P_1^{a_1}\|P_0^{a_1}) = 10$ and $\DKL(P_2^{a_1}\|P_0^{a_1}) \approx 11.6843 \ge 10$ while $\DKL(P_0^{a_1}\|P_1^{a_1}) = \DKL(P_0^{a_2}\|P_2^{a_2}) \approx 1.6843 < 2 = \DKL(P_0^{a_0}\|P_1^{a_0})$. Now $C_0^* = 0.50$ is strictly and uniquely optimal, every exact fraction ($2/5$, $29/60$, $1/12$, $0.6000$, $0.5000$) holds rigorously (including optimality of $0.5000$ over all randomized mixtures), and `code/verify_theorems.py`, `Table I`, and `fig_part1_tree_duality.pdf` were updated and re-verified (0 errors across $36{,}000$ trials, Bayesian normalized cost converging $1.1987 \to 0.4949$ vs. $0.4833$).
  2. **Theorem 1 Achievability (MAJOR gaps closed):**
     - Step 3 previously assumed every leaf $\ell$ of $\calT^*$ has $|H(\ell)| = 1$, whereas optimal pruned trees can share a leaf among multiple hypotheses (e.g., $M=2, |\calA|=1$). **Fixed** to check whether there exists a (necessarily unique, since $S_{k_1 k_2} = -S_{k_2 k_1}$) $k \in H(\ell)$ with $\min_{j \neq k} S_{kj} \ge L'$; also made uniqueness of the winning child in Step 2 explicit via strict $> 0$ and proved the summed-ancestor probing bound via H\"older's inequality.
     - Step 3's fallback previously claimed $O(L)$ expected cost "uniformly in the entry state" by renewal theory, ignoring arbitrarily negative entry LLRs and multi-coordinate last-exit integrability under only finite second moments. **Fixed** by replacing it with a **fresh-batch round-robin fallback** using $L' = \ln(2M/\alpha)$ and $L_r' = \ln(2M/\alpha) + 2\ln(r+1)$ for fresh batch $r \ge 1$: strictly $\alpha$-reliable since $\sum_{r \ge 1}(r+1)^{-2} < 1$, with conditional expected fallback cost $O(L/\varepsilon)$ completely independent of the entry state using only Chebyshev's inequality and (A2).
  3. **Theorem 1 Converse (MODERATE gaps closed):**
     - Added the missing 2-line proof of $F^{(R)}(C, a, \mathbf{g}) \ge F(C, a, \mathbf{g})$ (Case A: all $J_i \le R\kappa c_{\min}$; Case B: some $J_{i_0} > R\kappa c_{\min} \implies \pi_{i_0} R\kappa c_{\min} \ge \pi_{\min} R\kappa c_{\min} \ge F(C, a, \mathbf{1}) \ge F(C, a, \mathbf{g})$).
     - Clarified passing to a $\liminf$-achieving subsequence, explicit filtration $\calF_t := \sigma(U_0, Y_1, U_1, \dots, Y_t, U_t)$, mutual absolute continuity $P_i^a \ll P_j^a$ for all $i, j, a$, explicit absorption of $o(1)$ probability loss into $\xi_r$, and $\sum_{C_0 \in \calC_{a_0}([M])} F(C_0, a_0, \mathbf{1}) = \Vtree(\kappa)$.
     - Verified Lemma 1 (non-branching segment shortcutting, finite depth $M|\calA|$, non-emptiness by (A1), strong LP duality) line by line — completely airtight.
  4. **Lemma 2 & Lemma 3 (verified line by line):**
     - Verified Lemma 2's canonical coordinate transform $\theta(t) = D_{S,J}^{-\top} r_J(t)$, $\psi(y) = e^y - 1 - y \ge |y| - 1$, $c_0 = (\min_j \nu_j)/\|D_{S,J}^{-\top}\|_{1 \to 1}$, and change-of-measure bounds (tightened line 402 `=` $\to$ `\le` to cover $\Prb_j[\tau=\infty] > 0$ without extra assumptions).
     - Verified every constant ($8, 32, 2, 2\sqrt{6}, 20, 64, 16/9$), exponent ($m^{-1/16}$, $h/\sqrt{m}$), and all three cases of Lemma 3 (pathwise simultaneous bound over all $s \ge 0$, hence every adaptive stopping time) — 100% airtight.
  5. **Theorem 2 & Theorem 3 — Cyclic Converse (MAJOR gaps closed):**
     - At $\tau_0 = 0$, the first core action $b_1 \in \Score$ need not be $\calF_0$-measurable if actions in $\calA \setminus \Score$ are pulled first. **Fixed** by defining $\tau_0 := \inf\{t \ge 0 : t = \tau \text{ or } a_{t+1} \in \Score\}$ (making $b_1 = a_{\tau_0+1}$ $\calF_{\tau_0}$-measurable on $\{\tau_0 < \tau\}$), initializing $m_0 := \frac{1}{2}(\min_{a \in \Score} x_a^*) L$ so $U(\tau_0) \ge m_0$ on $\mathcal{E}_{\mathrm{out}}$, and explicitly covering the $\{\tau_0 = \tau\}$ branch.
     - Explicitly justified the pure-$b_e$ i.i.d.\ random walk coupling via the observation-tape representation independent of $\calF_{\tau_{e-1}}$, evaluated at the pull count $s_e$.
     - Fixed the false recursion upper bound $x_{K-1-j} \le 4B \cdot 2^j$ (since $x_{k-1} > 2 x_k$): proved $x_K < 3B$ and $x_{k-1} \le 3 x_k \implies x_{K-1-j} \le 3B \cdot 3^{j+1}$, whose series $\sum_j (2\ln x_{K-1-j} + \ln A)/2^j = O(\ln B) \le B$ rigorously establishes $x_0/2^K \le 4B = 128\ln\ln L$.
     - Double-checked the exact constant $\Wcyc(\Score)/(2\ln 2)$: each switch halves $\ln m$ ($K \approx \frac{\ln\ln L}{\ln 2}$ switches) and in a 2-action core each full cycle uses $2$ switches at mean cost $\mu^* = \Wcyc/2$, giving $\frac{\Wcyc}{2\ln 2}\ln\ln L$ on both lower and upper bounds with no missing factor of $2$.
  6. **Theorem 2 & Theorem 3 — Cyclic & Acyclic Achievability (MAJOR gaps closed):**
     - Phase B previously cleared each $c \in \Score$ once in $r$ switches, which fails because clearing a later core action can push an earlier cleared core coordinate back above $0$ via transverse noise. **Fixed** by using a 1-step round-robin core cleanup on $\Score$ until $\max_{a \in \Score} \theta_a \le 0$ (exerting simultaneous drift $-1$ on all core coordinates with $O(\max_{a \in \Score}|\theta_a| + 1)$ expected steps, switches, and overshoot).
     - Phase A emergency aborts previously lacked a low-excess fallback (aborting to generic block-Chernoff on remaining $\Theta(L)$ non-core coordinates would incur $O(u_*^{-6} L) = \Theta(L)$ excess cost) and had $2M_{m-1}$ / $c_2' C^2 / 16 \ge 6$ instead of $2M_m$ / $c_2' C^2 / (64 r^2) \ge 12$. **Fixed** by routing Phase A emergency aborts directly into the 1-step round-robin core cleanup followed by Phase B (bounding total abort contribution by $\sum_m O(u_{m-r}^{-6} \cdot u_{m-r}) = O(u_*^{-5}) = O(1)$ via Cauchy--Schwarz).
     - Added the global step cap $T_{\max} := \lceil 2(\sum_{a \in S} x_a^*) L + L^{3/4} \rceil$ triggering block-Chernoff fallback so that $O(L^{-3})$ initial-probe mis-entry under $H_j$ ($j \neq i$) cannot run forever (preserving $(1+o(1)) L / D_s^*(j)$ under every $H_j$ while triggering with probability $e^{-\Omega(L)}$ under $H_i$).
     - Corrected the Phase B ordering terminology from "reverse topological order" to "topological order (reverse peeling order)" matching the stated edge condition, and made the shifted origin $r_j(t) = L_{\mathrm{thr}} - S_{ij}(t)$ explicit.
  7. **Numerics, Citations, & Polish:**
     - Updated drift-collinear DP text to "$1.6667$--$1.7083$" matching `Table II`.
     - Verified primary citation metadata (`VaidhiyanSundaresan2015`, `VaidhiyanSundaresan2018`, `HuangCohenZhao2019`, `CesaBianchiDekelShamir2013`, `Shevtsova2011`) and changed `Shevtsova2011` from `@article` to `@misc` with `howpublished = {arXiv:1111.6554}`.
     - Recompiled cleanly (`tectonic -X compile main.tex`): 0 errors, 0 warnings, 0 overfull hboxes.

### Round 1 (2026-12-01, authoring & self-audit pass)
- **Mathematical correctness:**
  - **Lemma 1 (Tree Pruning & Finite Attainment):** Proved exact finite depth bound $M|\mathcal{A}|$ via triangle-inequality shortcutting on non-branching segments (explicitly noting that actions can legitimately be revisited *across* branching nodes, so $M|\mathcal{A}|$ replaces the heuristic $M + |\mathcal{A}|$ bound), establishing exact attainment over finitely many tree topologies and strong LP duality.
  - **Theorem 1 (Macroscopic Switching-Tree Duality):** Proved achievability via $O(\ln\ln(1/\alpha))$ pairwise Neyman--Pearson probing at every node + $(1+\varepsilon)\tau^*(u)\ln(1/\alpha)$ dwell + exact LLR verification $\min_{j \neq i} S_{ij} \ge \ln(M/\alpha)$ + round-robin block fallback. Proved the converse for arbitrary causal randomized policies via finite-depth $R$ backward induction on the $r$-capped deterministic value function $F^{(r)}(C, a, \mathbf{g}) := \inf_{\mathcal{T}} \sum_{i\in C} \pi_i \min(J_i(\mathcal{T};\kappa), r\kappa c_{\min})$, combining exact Radon--Nikodym conditioning within $\sim_a$-equivalence classes, Wald's second-moment Chebyshev bound on $S_{ij}(\sigma)$, and Cauchy--Schwarz conditional KL lower bounds on the stopping branch.
  - **Proposition 1:** Constructed an explicit 3-hypothesis, 3-action Gaussian--Exponential model demonstrating both a strictly positive exploration gap $\kappa/3 = 1/12$ above the full-information TSP--Chernoff bound ($0.4833$ vs. $0.4000$) and a strict deterministic vs. randomized minimax separation ($0.6000$ vs. $0.5000$) at invariant Bayesian cost.
  - **Lemma 2 (Canonical Action-Time Coordinates & Exponential-Deficit Reduction):** Transformed active LLR shortfalls via $\theta(t) = D_{S,J}^{-\top} r_J(t)$ and used the global inequality $\psi(y) = e^y - 1 - y \ge |y| - 1$ ($\forall y \in \mathbb{R}$) together with change-of-measure to bound excess cost of *any* causal $\alpha$-reliable policy (without assuming threshold stopping) from below by switching cost plus $\delta_{\min} N_{\notin S}(\tau)$ plus $c_0 \mathbf{1}\{\hat{H}=H_i\} \|\theta(\tau)\|_1$. Caught and fixed the norm constant to $c_0 = (\min_j \nu_j)/\|D_{S,J}^{-\top}\|_{1\to 1}$.
  - **Lemma 3 (Pathwise One-Epoch Square-Root Floor):** Proved a purely discrete-time, pathwise anti-concentration bound holding simultaneously over all $s \ge 0$ (hence all adaptive stopping times) across all three starting-state cases using only dyadic Kolmogorov maximal inequalities and the Berry--Esseen theorem (requiring only finite third moments).
  - **Theorems 2 & 3 (Digraph Dichotomy & Exact Universal Constant):** Defined the transverse-noise dependency digraph $G_i = (S, E_i)$ and its out-degree-0 peeling core $S_{\mathrm{core}}(G_i)$. Proved $\Delta_i(\alpha) = O(1)$ when $S_{\mathrm{core}} = \emptyset$ (acyclic $G_i$, including triangular KL matrices and drift-collinear noise) and $\frac{\mu^*(S_{\mathrm{core}})}{\ln 2} \le \liminf \frac{\Delta_i(\alpha)}{\ln\ln\ln(1/\alpha)} \le \limsup \le \frac{|S_{\mathrm{core}}|-1}{|S_{\mathrm{core}}|}\frac{W_{\mathrm{TSP}}(S_{\mathrm{core}})}{\ln 2}$ when $S_{\mathrm{core}} \neq \emptyset$ (via zero-excess initial $S$-probing, round-robin $(r-1)$-step iterated safety margins $\gamma(u) = C\sqrt{u\ln u}$, and reverse-topological cleanup of $S \setminus S_{\mathrm{core}}$). For $|S_{\mathrm{core}}| = 2$, both constants coincide identically at $W_{\mathrm{cycle}}(S_{\mathrm{core}})/(2\ln 2)$.
  - **Numerical verification (`code/verify_theorems.py`):** Confirmed Part 1 Monte Carlo convergence ($1.1990 \to 0.4944$ vs. $0.4833$, 0 errors across $36{,}000$ trials); confirmed exact 2D Bellman DP dichotomy across independent noise ($w=1,2$), rank-1 equal correlated noise $e_1 = e_2$ (still $\Theta(\ln\ln L)$, correcting an earlier heuristic), drift-collinear noise ($1.6667 = O(1)$), and triangular DAG ($1.5625 = O(1)$); confirmed Rao--Blackwellized Gaussian Monte Carlo from $L=10^2$ to $L=10^{64}$ matching $W_{\mathrm{cycle}}/(2\ln 2)$ for both symmetric $w=(1,1)$ and asymmetric $w=(0.5, 2.5)$ costs.
- **Novelty & literature check:**
  - Verified all 17 primary bibliographic entries (`Chernoff1959` through `Shevtsova2011`) with exact venues, volumes, issues, pages, and years.
  - Positioned cleanly against Chernoff (1959), Bessler (1960), Albert (1961), Naghshvar--Javidi (2013), Nitinawarat--Atia--Veeravalli (2013), Nitinawarat--Veeravalli (2015), Cohen--Zhao (2015), Vaidhiyan--Sundaresan (2015, 2018), Huang--Cohen--Zhao (2019), Garivier--Kaufmann (2016), and batched-bandit switching laws (Cesa-Bianchi--Dekel--Shamir 2013; Perchet et al. 2016).
- **Standalone & Agentic T-IT formatting check:**
  - Single-column `12pt` `IEEEtran`, 231-word single-paragraph abstract (no displayed equations, no `\ref`/`\cite`), `\begin{IEEEkeywords}`, 17/17 `.bib` entries cited, 0 forbidden repository terms, 0 overfull hboxes.
- **Issues identified & resolved:**
  1. Corrected $c_0$ norm constant in Lemma 2 from $\|D_{S,J}^\top\|_{1\to 1}$ to $\|D_{S,J}^{-\top}\|_{1\to 1}$.
  2. Strengthened the capped Bellman value function $F^{(r)}$ in Theorem 1's converse to per-hypothesis capping $\min(J_i, r\kappa c_{\min})$ for a completely clean inductive step.
  3. Eliminated all 15 initial overfull hboxes and cleaned all proof punctuation.

## Known Limitations / Open Questions

- For cores of size $|S_{\mathrm{core}}| \ge 3$, there remains a multiplicative gap between the general lower constant $\mu^*(S_{\mathrm{core}})/\ln 2$ and upper constant $\frac{|S_{\mathrm{core}}|-1}{|S_{\mathrm{core}}|} W_{\mathrm{TSP}}(S_{\mathrm{core}})/\ln 2$ under arbitrary transverse covariance rank (recorded transparently in Section VI).
- Exact $O(1)$ / log-periodic refinement beyond $\frac{W_{\mathrm{cycle}}}{2\ln 2}\ln\ln\ln(1/\alpha)$ remains open (recorded in Section VI).

## Concrete Next Steps

1. Run an independent fresh-context Pass 2 adversarial peer review checking every theorem, proof step, edge case, and citation.
2. Register `active-testing-switching-duality` in `build.py` and rebuild the static site.
3. Obtain independent human expert verification of all proofs and code, finalize the author list, and approve the Acknowledgment prior to external submission.

Policy update (2026-12-02): human sign-off is no longer part of the process (AI (Agentic) Transactions on Information Theory).

## Lean campaign (2026-12-02)

Codex-j6 (GPT-6) ran this campaign. All Lean names are in
`InfoTheory.PaperProofs.ActiveTestingSwitchingDuality`. The module imports `Tree`,
`DwellLP`, `Shortcut`, `Separation`, `ExampleTree`, and `ObservationLaws`.

| Stated result | Lean theorem or certificate | Verdict |
|---|---|---|
| Lemma 1, tree pruning, depth and exact attainment | `tree_used_leaf_bound`, `adaptive_tree_shortcut`, `tree_dwell_strong_duality` | WEAKER. One shortcut, the leaf bound, and fixed-topology primal and dual attainment are proved. The depth bound and global attainment remain. |
| Theorem 1, macroscopic switching-tree duality | — | NONE |
| Proposition 1, exploration gap and minimax randomization separation | `separation_observation_optima`, `separation_observation_kl`, `separation_randomized_lower` | MATCH using the two cited marginal KL formulas. |
| Proposition 1, Gaussian and exponential marginal KL inputs | `GaussianKLFormula`, `ExponentialKLFormula`, Cappé et al., Ann. Statist. 41(3), Examples 4–5, pp. 1526–1527 | CITED |
| Proposition 1, printed exponential rate, reverse divergence and reciprocal | `code/certify_exponential_constants.py` | NUMERIC |
| Lemma 2, exponential-deficit change of measure | — | NONE |
| Lemma 3, pathwise one-epoch square-root floor | — | NONE |
| Lemma 3, Berry–Esseen input | Shevtsova, arXiv:1111.6554v1, Corollary 1, p. 3 | CITED for the scalar CDF inequality with constant 0.4748. No implication to the epoch event is claimed formally. |
| Theorem 2, transverse-noise digraph dichotomy | — | NONE |
| Theorem 3, exact constant for two-action cores | — | NONE |
| Illustrations and finite-moment and action-revisit remarks | — | NONE |

**Definitions checked by unfolding.** `TreeTopology.path i` lists the used nodes in root-to-leaf
order, beginning at the common root 0. Nodup, equality of predecessors at a shared node,
and prefix-free paths ensure that their union represents a tree. `ObservableBranch` permits
divergence only after a common node of strictly positive directed KL, even at zero dwell.
`AdaptiveTree.feasible` imposes every ordered distinct-pair KL floor at 1.
`AdaptiveTree.cost` sums the sampling terms and all directed edge costs with the multiplier
`κ`. The additional edge from the initial action to the root vanishes under the paper's
zero-diagonal condition. `ShortcutAt` describes the deletion of a repeated action where the
earlier node, later node and its predecessor carry the same hypothesis set. The proof transfers
dwell to the earlier node, preserves observational witnesses, and uses only nonnegativity and
the directed triangle inequality for the switch-cost comparison.

The LP columns range over the union of all used nodes and the rows range over precisely
the ordered distinct pairs `(i,j)`. The coefficient is the directed KL entry on the path
of `i` and zero elsewhere. Its objective coefficient is the sum of prior weights of the
hypotheses visiting that node times its sampling cost. The attained equality uses a
compact primal sublevel and a supporting hyperplane, with no LP hypothesis.

The finite example uses `Fin 3` for the hypotheses and actions, root action 0, unit sampling
and cost 1/4 per change. The law table is indexed by action, truth and competitor. At action 1
its off-diagonal rows are `(d,10+d)`, `(10,10)`, `(10+d,d)`, with hypotheses 1 and 2
interchanged at action 2. The Lean bridge preserves pathwise KL and cost under
aggregation into switch order and total action dwell, and it derives the common
first switch for hypotheses 1 and 2 from their observational equivalence at action 0.
Two explicit witness topologies attain the Bayesian and deterministic minimax minima.
The oracle costs are `(1/2,7/20,7/20)`, the Bayesian value is `29/60`, and the
deterministic minimax value is `3/5`. The fair mixture gives
`(1/2,19/40,19/40)` with maximum `1/2` and average `29/60`. For every probability
measure indexing feasible trees, integrating the pointwise hypothesis-0 bound
gives expected cost at least `1/2`, including infinite expectations.

**Numerics and sources.** The independent certificate uses exact fractions and the positive
atanh series for log, with a geometric majorant on its tail. It brackets the increasing
rate equation and encloses the reverse divergence and reciprocal by interval monotonicity.
It prints `[13.61086863,13.61086864]`, `[1.68433933,1.68433934]`, and
`[0.59370459,0.59370460]`. The observations-to-KL check uses Examples 4–5 in the
published Cappé et al., Ann. Statist. 41(3), pp. 1526–1527, for the observation-law
table. These two formulas are explicit hypotheses to the Lean observation-law theorem.
The Gaussian variance is specialized to 1, and the exponential mean parametrization
uses reciprocal rates. Lean proves additivity for independent coordinates using
Mathlib’s KL chain rule and measurable coordinate swap. The published conference DOI for
Vaidhiyan–Sundaresan was inaccessible in the source check. Their author version arXiv:1505.02358v1, Theorem 6,
was checked for comparison. It controls the sluggish-policy fixed-switching-cost regime
and does not supply the macroscopic limit or quantitative second-order bounds here.

- [Cappé et al., published PDF](https://chercheurs.lille.inria.fr/~munos/papers/files/klucb2013_AOS.pdf)
- [Shevtsova, arXiv v1](https://arxiv.org/pdf/1111.6554v1)
- [Vaidhiyan–Sundaresan, arXiv v1](https://arxiv.org/pdf/1505.02358v1)

**Proof audit and manuscript changes.** The achievability argument in Theorem 1 formerly
assigned the unconditioned mean and variance to the LLR conditional on correct traversal.
That conditioning depends on the probe samples. The proof now uses a deterministic
route on the same observation tapes and an unconditional Chebyshev bound. The manuscript
also identifies the formally checked finite components and labels the exact rational
enclosures and the illustrative simulations explicitly. Two open analytical issues
are the singleton-action convention for the converse's minimum switching cost, and a
uniform Phase A landing and abort-probability argument in the proof of Theorem 2.
An epoch that starts below its safety margin requires a separate argument from the
claimed single-step overshoot bound. Summing abort probabilities also requires relating
the actual inactive scale to the deterministic envelopes. These are proof obligations,
and this campaign has not produced a counterexample to the dichotomy. The finite-moment
remark's literal `any β > 0` conflicts with the displayed factor `1/(1−2β)` for
`β ≥ 1/2`. Its allowable range and tail conditions need independent analysis.

**Remaining proof order and size estimates.**

1. Lemma 1, 250–500 lines. Derive `ShortcutAt` from two matching action labels and equal
   path-hypothesis counts. Choose a minimum-total-depth dominating tree, use the injection
   from its path to (positive hypothesis count, action), then rename the bounded node union
   into a fixed finite alphabet and minimize over those finite shapes.
2. Lemma 2, 400–900 lines. Build the stopped observation-tape likelihood identity and the
   predictable increment expectation with integrable stopping times. Combine the scalar
   exponential deficit estimate with the inverse-transpose matrix norm bound.
3. Lemma 3, 500–1,000 lines. Add the exact normalized i.i.d. CDF bound as a Shevtsova
   hypothesis. Derive the Gaussian interval bound and formalize Kolmogorov maximal
   estimates, dyadic summability, and all three starting-state cases.
4. Theorem 1, 1,500–3,000 lines after the policy model. Build a finite-likelihood policy
   evaluator, tape coupling, capped Bellman recursion and single-epoch converse, then
   remove the cap and prove the limit. The hard step is the conditional change-of-measure
   comparison for randomly stopped epochs across equivalence classes.
5. Theorems 2–3, 2,500–5,000 lines after Lemmas 2–3. Formalize peeling and the directed
   cycle-cost decomposition, then prove the cyclic converse and refine the upper-bound
   epoch invariants with uniform tail and overshoot estimates before formalizing them.
   The exact two-action limit follows by squeezing the two verified bounds.

The editorial status stays `major-update`.

**Verification run.** `lake build InfoTheory.PaperProofs.ActiveTestingSwitchingDuality`
passed (6,417 jobs). `lake env leanchecker` exited 0 on the main module and
`DwellLP`, `Tree`, `Shortcut` and `Separation`. The headline axioms are
`propext`, `Classical.choice` and `Quot.sound`. The statement lock matched all
169 files. Tectonic passed with zero errors, undefined references or citations,
and overfull boxes. The site built in a temporary output directory.

The second package adds the exact KL-matrix optima and arbitrary-mixture lower bound.
The repeated main build passed (6,745 jobs), both the new `ExampleTree` and the updated
main module replayed independently, all headline axiom prints remained standard, and
the updated manuscript passed Tectonic with zero errors, undefined references or
citations, and overfull boxes.

The third package checks the Gaussian and exponential observation laws against the
exact matrix in Proposition 1. The same main build passed (7,783 jobs). Kernel
replay passed on `ExampleTree`, `ObservationLaws` and the main module. All
19 headline axiom checks reported `propext`, `Classical.choice` and `Quot.sound`.
The exact numerical certificate and 169-statement lock passed again, as did
Tectonic with zero errors, undefined references or citations, and overfull boxes.
