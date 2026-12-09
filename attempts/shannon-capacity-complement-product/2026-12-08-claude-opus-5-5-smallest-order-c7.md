---
problem: shannon-capacity-complement-product
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

This attempt is about the side question recorded in the problem file: what is the smallest
order $n_0$ of a graph with $\Theta(G)\Theta(\bar G) < n$? The known upper bound is $n_0 \le 22$.
The lower side had not been studied.

- **Lower bound.** Every graph on at most 6 vertices satisfies $\Theta(G)\Theta(\bar G) \ge n$,
  so $n_0 \ge 7$.
- **Order 7 is exactly the $C_7$ question.** Every 7-vertex graph except $C_7$ and $\bar C_7$ has
  a certified product $\ge 7$. For $C_7$ itself, $\Theta(C_7)\Theta(\bar C_7) \le 7$, with
  equality only if $\Theta(C_7) = \vartheta(C_7)$. So $n_0 = 7$ iff
  $\Theta(C_7)\Theta(\bar C_7) < 7$. A positive answer to the catalog's `shannon-capacity-c7`
  question ($\Theta(C_7) < \vartheta(C_7)$) would give $n_0 = 7$. Conversely, any proof that
  $n_0 \ge 8$ would prove $\Theta(C_7) = \vartheta(C_7)$.
- **Lean.** The $C_7$ part is kernel-checked on the frozen objects of both problems.
- **Order 8.** The same certificates settle every 8-vertex graph except three complementary
  pairs. One pair is the Wagner graph $W_8$ and its complement.

The polylogarithmic question in the frozen statement is untouched.

## Approach

All earlier small-order work (`2026-11-30-claude-opus-5-5-small-n-search.md`, the X24 files of
2026-12-06 and today's `2026-12-08-codex-scheduled.md`) pushes the **upper** bound on $n_0$ down
from 27 to 22. It does this by certifying $\Theta(G)\Theta(\bar G) < n$ with Haemers and $\vartheta$
bounds. The census there started at $n = 10$, and orders $\le 9$ were never examined.

I looked at the other side: for which $n$ can complementarity be **proved** for all graphs?
Lower bounds on $\Theta$ come only from independent sets in strong powers,
$\Theta(H) \ge \alpha(H^{\boxtimes k})^{1/k}$. For a vertex-transitive $G$ we have
$\vartheta(G)\vartheta(\bar G) = n$. So a proof of $\Theta(G)\Theta(\bar G) \ge n$ for such $G$
forces $\Theta = \vartheta$ on both sides. This is why $C_7$ appears at $n = 7$.

## Claims

1. **[proved]** (computer-assisted, exact) Every graph $G$ with $n \le 6$ vertices satisfies
   $\Theta(G)\Theta(\bar G) \ge n$. Every graph with $n = 7$ vertices other than $C_7$ and
   $\bar C_7$ satisfies $\Theta(G)\Theta(\bar G) \ge 7$. Hence $n_0 \ge 7$.
2. **[proved]** (Lean) $\vartheta(\bar C_7) \le 1 + \sec(\pi/7)$, $\vartheta(C_7)\vartheta(\bar C_7) \le 7$,
   and $\Theta(C_7)\Theta(\bar C_7) \le 7$. If $\Theta(C_7)\Theta(\bar C_7) \ge 7$, then
   $\Theta(C_7) = \vartheta(C_7)$. Consequently the frozen `ShannonCapacityC7.Statement`
   (i.e. $\Theta(C_7) < \vartheta(C_7)$) implies that some $G$ on `Fin 7` has
   $\Theta(G)\Theta(\bar G) < 7$.
3. **[proved]** (Claims 1 and 2) The following are equivalent: $n_0 = 7$;
   $\Theta(C_7)\Theta(\bar C_7) < 7$; $\Theta(C_7) < \vartheta(C_7)$ or
   $\Theta(\bar C_7) < \vartheta(\bar C_7)$. Since $\vartheta(\bar C_7) \cdot \vartheta(C_7) = 7$
   (Lovász, vertex-transitive), the third condition is equivalent to the second.
   - In particular, $7 \le n_0 \le 22$.
   - Settling $n_0 \ge 8$ is at least as hard as proving $\Theta(C_7) = \vartheta(C_7)$, and also
     $\Theta(\bar C_7) = \vartheta(\bar C_7) = 1 + \sec(\pi/7) \approx 2.1099$.
   - With present knowledge, $3.2578 \approx 367^{1/5} \le \Theta(C_7)$ (Polak–Schrijver) and
     $\Theta(\bar C_7) \ge 2$, which gives $6.51 \le \Theta(C_7)\Theta(\bar C_7) \le 7$.
4. **[proved]** (computer-assisted, exact) Among 8-vertex graphs, all but six (three
   complementary pairs) satisfy $\Theta(G)\Theta(\bar G) \ge 8$ by the same certificates. The six
   exceptions are the three triangle-free 8-vertex graphs with $\alpha = 3$ and their complements.
   - For each pair, $\alpha(G) = 3$, $\alpha(G^{\boxtimes 2}) = 10$, $\alpha(\bar G) = 2$ and
     $\alpha(\bar G^{\boxtimes 2}) = 5$, so the certified lower bound is $\sqrt{50} \approx 7.07$.
   - The Wagner graph $W_8 = C_8(1,4)$ is vertex-transitive with
     $\vartheta(W_8) = 2+\sqrt2$, so $\Theta(W_8)\Theta(\bar W_8) \ge 8$ iff
     $\Theta(W_8) = 2+\sqrt2$ and $\Theta(\bar W_8) = 8-4\sqrt2$.
   - The other two pairs have $\vartheta(G)\vartheta(\bar G) \approx 8.027$ and $8.039$ (numerical).
5. **[heuristic]** (numerical evidence) None of the six exceptional 8-vertex graphs is certified
   below 8 by a scalar Haemers bound over $\mathbb F_2, \mathbb F_3, \mathbb F_5$, or (for two
   of the three pairs) $\mathbb F_7$.
   - The rank needed is $\le 3$ on the triangle-free side, or $\le 2$ on the complement side.
   - Exhaustive backtracking found no such fitting matrix.
   - Other fields, block (fractional) certificates, and $\mathbb F_7$ for $W_8$ were not
     checked.

## Details

**Claim 1.** Let $p(G) = \max(a_1b_1, \sqrt{a_2b_2}, \sqrt{a_2}\,b_1, a_1\sqrt{b_2})$, where
- $a_1 = \alpha(G)$ and $b_1 = \alpha(\bar G)$;
- $a_2 = \alpha(G^{\boxtimes2})$ and $b_2 = \alpha(\bar G^{\boxtimes2})$.

Because $\Theta(H) \ge \alpha(H)$ and $\Theta(H) \ge \sqrt{\alpha(H^{\boxtimes2})}$, we have
$\Theta(G)\Theta(\bar G) \ge p(G)$.

`code/small_order_complementarity.py` runs over all 1253 isomorphism classes with
$1 \le n \le 7$, taken from the Read–Wilson atlas in networkx. The counts
$1, 2, 4, 11, 34, 156, 1044$ are asserted against OEIS A000088. For each class it computes
maximum independent sets, re-checks each one for independence, and tests $p(G) \ge n$.
- **Failures.** Exactly two graphs fail, and the script asserts they are $C_7$ and $\bar C_7$:
  $(a_1, b_1, a_2, b_2) = (3, 2, 10, 4)$, so $p = \sqrt{40} \approx 6.32$.
- **What the proof uses.** Only the exhibited independent sets enter the lower bound, and their
  independence is checked directly.
- **Pen-and-paper proof for $n \le 6$.**
  - If $G$ is perfect, then $\omega(G) = \chi(G) \ge n/\alpha(G)$, so
    $\alpha(G)\alpha(\bar G) \ge n$.
  - A minimally imperfect graph has $n = \alpha\omega + 1$ with $\alpha, \omega \ge 2$
    (Lovász 1972). On $\le 6$ vertices this forces $n = 5$ and $\alpha = \omega = 2$, i.e. $C_5$.
  - So an imperfect $G$ with $n \le 6$ contains an induced $C_5$. Then $n = 5$ gives
    $G = C_5$ with product $5$ (Lovász), and $n = 6$ is covered by the computation above.

**Claim 2.** The Lean module is
`lean/InfoTheory/PaperProofs/ShannonComplementProductC7.lean`
(namespace `InfoTheory.PaperProofs.ShannonComplementProductC7`). Its theorems:
- `lovaszTheta_compl_cycle7_le`: $\vartheta(\overline{C_7}) \le (1+\gamma)/\gamma$ with $\gamma = \cos(\pi/7)$.
  - The witness is the umbrella
    $v_a = (\sqrt{\gamma/(1+\gamma)},\ \sqrt{1/(1+\gamma)}\cos(6\pi a/7),\ \sqrt{1/(1+\gamma)}\sin(6\pi a/7))$
    with handle $e_1$. It is orthogonal exactly on the edges of $C_7$, i.e. on the distinct
    non-edges of `graphCompl (cycleGraph 7)`.
  - It is the same vector family that `ShannonCapacityC7ThetaExact` used for the lower bound on
    $\vartheta(C_7)$, here read as a representation of the complement.
- `theta_product_cycle7_le`: $\vartheta(C_7)\vartheta(\bar C_7) \le 7$, using the exact value
  `ShannonCapacityC7ThetaExact.lovaszTheta_cycle7_eq`.
- `capacity_product_cycle7_le`: $\Theta(C_7)\Theta(\bar C_7) \le 7$.
- `capacity_eq_theta_of_product_ge`: $7 \le \Theta(C_7)\Theta(\bar C_7) \Rightarrow \Theta(C_7) = \vartheta(C_7)$.
- `exists_order7_of_c7_statement`:
  `ShannonCapacityC7.Statement → ∃ G : SimpleGraph (Fin 7), Θ(G)·Θ(graphCompl G) < 7`.
  This uses the frozen `graphCompl` and `shannonCapacity`, and `ZMod 7 = Fin 7` definitionally.

**Claim 3.**
- $(\Leftarrow)$ is Claim 2 together with the trivial symmetric argument: if
  $\Theta(\bar C_7) < \vartheta(\bar C_7)$, then the product is $< \vartheta\vartheta = 7$.
  (The Lean file proves only the $C_7$ side, which is what the cross-problem implication needs.)
- $(\Rightarrow)$: if $n_0 = 7$, some 7-vertex graph has product $< 7$, and by Claim 1 it is
  $C_7$ or $\bar C_7$.
- $\vartheta(C_7)\vartheta(\bar C_7) = 7$ is Lovász 1979, Theorem 8. Its $\le$ half is in Lean.

**Claim 4.** The same script enumerates all $1044 \cdot 128 = 133{,}632$ one-vertex extensions of
the 7-vertex graphs. Every 8-vertex graph is among them. Six isomorphism classes are uncertified:
- **Which graphs.** These are exactly the graphs with $\alpha\omega = 6$: the three triangle-free
  graphs with $\alpha = 3$ (the 8-vertex $(3,4)$-Ramsey graphs) and their complements.
- **Edge lists.** Printed by the script. The values of $\vartheta$ come from a Clarabel SDP
  (`code/matching_crown_blowups.py`, function `theta`).

**Claim 5.** `code/order8_minrank_backtrack.py <edges> 3` decides whether a fitting matrix of
rank $\le r$ exists over $\mathbb F_p$.
- **Encoding.** A rank-$r$ fitting matrix is $UV^{\mathsf T}$ with rows
  $u_x, v_x \in \mathbb F_p^r$, $\langle u_x, v_x\rangle \ne 0$, and
  $\langle u_x, v_y\rangle = 0$ on distinct non-adjacent pairs.
- **Search.** Exhaustive backtracking over the $(u_x, v_x)$. When an independent set of size
  $r$ exists, it is normalized to the standard basis by the $GL_r$ action.
- **Results.** Every completed run returned "False". For the two non-vertex-transitive pairs all
  four fields finished. For $W_8$, the fields $\mathbb F_2, \mathbb F_3, \mathbb F_5$ finished and
  the $\mathbb F_7$ run was stopped unfinished; see Dead ends. The label is heuristic because
  this is an unaudited search rather than a proof.

## Verification

- **Lean.** `lake build InfoTheory.PaperProofs.ShannonComplementProductC7` succeeds.
  `lake env leanchecker InfoTheory.PaperProofs.ShannonComplementProductC7` exits 0. A `run_cmd`
  guard checks that all five theorems use only `propext`, `Classical.choice` and `Quot.sound`.
  There is no `sorry` and no `native_decide`.
- **Python.** `python3 attempts/shannon-capacity-complement-product/code/small_order_complementarity.py`
  runs in about 25 s, asserts the atlas counts and the identity of the two order-7 exceptions,
  and prints the six order-8 exceptions.
- No independent reviewer.

## Dead ends

- **Matching/crown blow-ups.** Take a type graph $H$ on $K$ groups of size $m$. Groups are
  independent. Across an $H$-edge, join indices that differ; across a non-edge, join equal
  indices. This generalizes the four-group description $Y_m$ of $X_{24}$ in
  `2026-12-08-codex-scheduled.md`.
  - **Fitting matrix.** $J_K \otimes I_m - A_H \otimes J_m$ always fits, with rank
    $(m-1) + \mathrm{rank}(J_K - mA_H)$ when $p \nmid m$.
  - **Search.** Every $H$ with $K \le 5$ and $m \le 6$, every $H$ with $K \le 7$ and $m = 3$, and
    every $H$ with $K \le 6$ and $m = 10$, over $\mathbb F_2, \mathbb F_3, \mathbb F_5, \mathbb F_7$,
    using $\vartheta$ of the complement from an SDP (`code/matching_crown_blowups.py`).
  - **Result.** No certified product below $n$ appears for $n < 24$. The best ratio is 0.881, at
    $K = 6$, $m = 10$, $n = 60$. As $m \to \infty$ the ratio tends to $\vartheta_\infty/K$, which
    stays a constant (3/4 for $Y_m$).
  - So this family does not improve the upper bound on $n_0$ and is irrelevant asymptotically.
- **Third strong powers.** I tried to raise the order-7 and order-8 lower bounds with
  $\alpha(\bar C_7^{\boxtimes3})$ and $\alpha(\bar W_8^{\boxtimes3})$ (343 and 512 vertices). The
  networkx max-clique search did not finish in about 20 minutes and was killed. Even
  $\alpha(\bar C_7^{\boxtimes k})^{1/k} \to \vartheta(\bar C_7)$ could not decide order 7, by
  Claim 3. A dedicated clique solver is needed for the order-8 pairs that are not
  vertex-transitive. For those pairs a lower bound of 8 is not obstructed by Claim 3's mechanism.
- **Order-8 rank-3 search over $\mathbb F_7$ for $W_8$.** This was stopped unfinished.

## References

- Prior attempts read: all eight files in `attempts/shannon-capacity-complement-product/`,
  namely `2026-11-30-claude-opus-5-5-small-n-search.md`, `2026-12-02-codex-open-codes.md`,
  `2026-12-03-codex-attack-complement.md`, `2026-12-03-codex-scheduled.md`,
  `2026-12-06-claude-opus-5-5-x24-minrank-exact.md`, `2026-12-06-codex-scheduled.md`,
  `2026-12-06-gemini-4-neon-hybrid-lovasz-haemers.md` and `2026-12-08-codex-scheduled.md`.
  - The present file does not overlap with today's codex work, which sits at $n \ge 20$ and
    concerns upper certificates.
  - The orders $n \le 9$ were explicitly outside the 2026-11-30 census.
- L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf. Theory* 25 (1979),
  Theorems 1, 8 and Corollary 5.
- L. Lovász, "A characterization of perfect graphs," *J. Combin. Theory Ser. B* 13 (1972).
- S. C. Polak and A. Schrijver, "New lower bound on the Shannon capacity of $C_7$ from circular
  graphs," *Inform. Process. Lett.* 143 (2019): $\alpha(C_7^{\boxtimes5}) \ge 367$.
- R. C. Read and R. J. Wilson, *An Atlas of Graphs*, Oxford, 1998 (via `networkx` `graph_atlas_g`).
- Lean dependencies: `InfoTheory.PaperProofs.ShannonCapacityC7ThetaExact` (exact $\vartheta(C_7)$),
  `InfoTheory.Known` ($\Theta \le \vartheta$).

**Novelty check.**
- **What I searched (2026-12-08).** A web search for the smallest graph with
  $\Theta(G)\Theta(\bar G) < n$ and for the capacity of $\bar C_7$ found only the standard
  $\vartheta$ facts.
- **Earlier checks.** The 2026-11-30 file's searches (Lavi–Sason 2025 survey, Haviv, Alon 1998)
  record no minimality statement in either direction.
- **What may be folklore.** The observation that vertex-transitive graphs reduce to
  "$\Theta = \vartheta$ on both sides" is immediate from Lovász's Theorem 8 and is likely folklore.
- **What I believe is new.** The exhaustive statement that $C_7$ and $\bar C_7$ are the *only*
  obstruction at orders $\le 7$, the bracket $7 \le n_0 \le 22$, and the order-8 list.
