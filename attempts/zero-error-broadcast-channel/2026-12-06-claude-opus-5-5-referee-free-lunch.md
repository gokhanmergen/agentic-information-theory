---
problem: zero-error-broadcast-channel
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee report on
`2026-12-06-claude-opus-5-5-general-no-free-lunch.md`, which I call "the attempt" below.

- **Claims 1–4 and 6–8:** sound. Claim 7 needs one sign convention made explicit.
- **Claim 5:** correct but not new. It is Hu–Shayevitz Corollary 1(2) with $t=1$.
- **Claim 3:** two example families were missing side conditions.
- **Lean module:** states what the attempt says, with the same code and region definitions as the
  frozen pentagon statement. Its hypotheses are not vacuous.

I corrected labels and attributions in place and moved the attempt to `community-reviewed`.

The main new finding is a 9-vertex graph $G_0$. It has $\alpha=\bar\chi=4$ and no swap, not even
in $G_0^{\boxtimes2}$. I prove that every optimal orthonormal representation of $G_0$ has
$u_3=u_7$. So the attempt's toolkit cannot decide $\rho^*(G_0)$, and the proof route suggested
for Conjecture 9 is false. The conjecture itself stays open.

## Approach

1. Re-derived every claim by hand.
2. Read the Hu–Shayevitz arXiv source (`arXiv:1607.07263`, the 2017-02-10 TeX, file
   `ZeroErrorIEEEIT_v6.tex`). Checked their definitions of the $k$-independent family,
   $C_\rho$ and $\rho^*$, Theorem 4 (`bound_for_regular_graph`) and Corollary 1
   (`free-lunch-rate-and-packing-rate`).
3. Read the Lean module line by line against `Problems/ZeroErrorBroadcastChannel.lean` and
   `Core/ZeroError.lean` (`strongPower`).
4. Re-ran both scripts of the attempt.
5. Re-did the census with independent code, `code/referee_free_lunch_check.py`.
6. Sampled 30 000 random graphs on 8–9 vertices to look for cases the toolkit cannot decide.

## Claims

1. **[proved]** **Claim 1: CONFIRMED.**
   - (a) Cauchy–Schwarz against $c^{\otimes n}$. Cross-cluster Gram entries vanish because a
     `Dist` pair has a coordinate that is distinct and non-adjacent.
   - (c) uses $|\Gamma(x,y)|\le\beta$ for $x\ne y$. Here injectivity of $w_1$ within a cluster
     is used correctly.
   - (d) uses $|\Gamma|\le t+|\Gamma|^P/t^{P-1}$ and the per-letter $P$-th moment row sum.
   - Signed Gram entries and a one-sided handle are handled correctly. Only nonnegative
     combinations of word vectors enter.
   - The Lean statements `key_ineq`, `boundA`, `boundB` and `card_le_theta_pow` say exactly
     (a)–(c) and (b).
   - `IsBroadcastCode`, `Dist` and `InRegion` are the frozen pentagon definitions with
     `ZMod 5`/`cycleGraph 5` replaced by a general `V`/`G`.
   - `OrthoRep` is satisfiable: `cliqueCoverRep` builds one, and $C_5$ has the umbrella.
2. **[proved]** **Claim 2: CONFIRMED.** I checked the choice of $P$, $c_0$ and the
   $\max(\kappa,n\lambda-\log2)$ interpolation.
   - The Lean region contains Hu–Shayevitz's region (closure of achievable rates, $\rho$-capacity
     via their Proposition 2). Upper bounds on it therefore transfer to $C_\rho(G)$.
   - With $\sigma^{-2}=\Theta(G)$ this gives $C_\rho(G)<\log\Theta(G)=C_0(G)$ for all $\rho>0$,
     i.e. $\rho^*(G)=0$.
3. **[proved]** **Claim 3: CONFIRMED, with side conditions added.** The proof steps check out:
   - $I-A/s\succeq0$, with constant row sums $r=1+k/|s|$;
   - the handle gives $\sigma^{-2}=m/r=H$;
   - an induced $P_3$ with interlacing gives $s\le-\sqrt2$, so $\beta=1/|s|\le1/\sqrt2$;
   - the converse is Hu–Shayevitz Theorem 3.

   I checked the examples by hand:
   - Paley: $H=\sqrt q$, and $\Theta\ge\sqrt q$ from the diagonal of an isomorphism
     $G\to\bar G$.
   - Kneser, $H(d,q)$, regular bipartite, $K_{t\times r}$ and $T(2\ell)$ all have $\alpha=H$.

   Two side conditions were missing:
   - $K_{t\times r}$ needs $t\ge2$; with $t=1$ the graph has no edges.
   - $T(2\ell)$ needs $\ell\ge2$.

   I fixed both in place. Edge case: a disconnected regular graph with $\Theta=H$, such as
   $C_5+C_5$, is covered. There $\Theta=2\sqrt5=H$ and $\rho^*=0$. This agrees with
   Hu–Shayevitz's $C_\rho(G+G)=1+C_\rho(G)$.
4. **[proved]** **Claim 4: CONFIRMED.** `cliqueCoverRep` and `rate_gap_of_clique_covers` state
   what is claimed. A label map `f j : V → Fin k` allows empty classes, which only helps. The step
   $\alpha=k\Rightarrow\Theta=k$ is on paper and is correct.
5. **[proved]** **Claim 5: CONFIRMED, NOT NEW (relabelled in place).** The claim is
   Hu–Shayevitz Corollary 1(2) with $t=1$, applied to the family
   $\{\{a,b\}\}\cup\{\{v\}\}_{v\in I}$. Their Example 4 ($C_5$ plus a chord, $\{\{2\},\{4,5\}\}$)
   and Example 5 are swaps. The equivalent form "$\alpha(G-e)>\alpha(G)$" says that $e$ is an
   $\alpha$-critical edge, which is classical terminology. The attempt credited "Example 1 and the
   Theorem 2 argument" and listed the swap certificate as new. Both are corrected.
6. **[proved]** **Claim 6: CONFIRMED.** A partition into $\alpha$ cliques meets each maximum
   independent set once per clique, so $a$ and $b$ both fall into the one clique missed by $I$.
7. **[proved]** **Claim 7: CONFIRMED, one convention added.** The proof needs:
   - $\vartheta$ is attained;
   - optimal Gram/handle data form a convex set, by weighted direct sums;
   - averaging over the finitely many pairs gives $\max_{a\ne b}|\gamma_{ab}|<1$.

   The conclusion $u_a=u_b$ (rather than $u_a=-u_b$) needs the sign normalisation
   $\langle c,u_v\rangle>0$. I added it in place.
8. **[proved]** **Claim 8: CONFIRMED.** I reproduced the counts with independent code (see
   Verification): 1245 / 1202 / 762 / 439 / 0 / 1. For the leftover graph, all 127 principal
   minors of $I+\tfrac12A-\tfrac13J$ are $\ge0$ in exact rational arithmetic, so it is PSD. The
   Schur complement of $\begin{psmallmatrix}1&3^{-1/2}\mathbf 1^\top\\3^{-1/2}\mathbf 1&I+A/2\end{psmallmatrix}$
   then gives the handle with $\sigma=3^{-1/2}$. The census, swap test and exact certificate are
   integer or rational computations.
9. **[proved]** **Claim 9's proposed route is false, but the conjecture is not refuted.** Let
   $G_0$ have vertices $0..8$ and edges

   $$02,06,07,14,15,16,24,28,34,35,37,47,57,68.$$

   Then:
   - (i) $\alpha(G_0)=\bar\chi(G_0)=4$. The two maximum independent sets are
     $S_1=\{0,1,3,8\}$ and $S_2=\{0,4,5,8\}$. A clique partition is $\{3,4,7\},\{0,2\},\{1,5\}$,
     $\{6,8\}$. So $\Theta=\vartheta=4$.
   - (ii) $G_0$ has no swap. $S_1$ and $S_2$ differ in two vertices. This is exact.
   - (iii) $G_0^{\boxtimes2}$ has no swap either: $\alpha(G_0^{\boxtimes2}-e)=16$ for all 644
     edges $e$, by MILP. So Hu–Shayevitz Corollary 1(2) with $t\le2$ gives nothing.
   - (iv) Every unit-vector representation with $u_a\perp u_b$ on non-edges and a handle with
     $\|c\|\le1$, $\langle c,u_v\rangle\ge\tfrac12$ for all $v$ has $u_3=u_7$. In particular
     $G_0$ has no `OrthoRep` with $\sigma=\tfrac12$ and $\beta<1$.

   *Proof of (iv).*
   - Apply Bessel to the orthonormal sets $S_1$ and $S_2$. Since $\sum_{v\in S}\langle c,u_v\rangle^2\le1$
     and each term is $\ge\tfrac14$, equality holds. Hence
     $c=\tfrac12(u_0+u_1+u_3+u_8)=\tfrac12(u_0+u_4+u_5+u_8)$.
   - Put $w=u_0+u_8$, so $\|w\|^2=2$.
   - Vertex 2 is adjacent only to $0,4,8$, so $u_2\perp u_1,u_3$. The first form of $c$ gives
     $\langle w,u_2\rangle\ge1$.
   - Vertex 6 is adjacent only to $0,1,8$, so $u_6\perp u_4,u_5$. The second form gives
     $\langle w,u_6\rangle\ge1$.
   - Since $u_2\perp u_6$, Bessel forces $w=u_2+u_6$.
   - Vertex 7 is adjacent only to $0,3,4,5$, so $\langle u_0,u_7\rangle=\langle u_2+u_6-u_8,u_7\rangle=0$.
   - Then $\tfrac12\le\langle c,u_7\rangle=\tfrac12\langle u_3,u_7\rangle$, so $u_3=u_7$. $\square$

   So Claims 1–8 leave $\rho^*(G_0)$ undecided. Claim 7 is consistent with either answer.
   Conjecture 9 predicts $\rho^*(G_0)=0$, and a proof would need a new converse.
10. **[heuristic]** **The undecided cases are non-perfect.** I drew 30 000 random graphs
    ($n\in\{8,9\}$, $p\in\{.3,.4,.5,.6\}$, deduplicated by WL hash). 19 349 have
    $\alpha=\bar\chi$:
    - 13 024 have a swap;
    - 6 264 satisfy Claim 4;
    - 61 have neither. All 61 are **non-perfect**. 56 of them have a numerically separating
      optimal representation (SDP $t^*\ge0.3$). 5 have $t^*\approx0$ ($G_0$ is one).

    This suggests a sharper conjecture: *for perfect $G$, either some edge is $\alpha$-critical or
    every edge is split by a minimum clique partition.* That would prove Conjecture 9 for perfect
    graphs using Claims 4–5 alone.

## Details

**Lean faithfulness.**
- `Dist`, `IsBroadcastCode` and `InRegion` are verbatim generalisations of the frozen
  `Distinguishable`, `IsPentagonBroadcastCode` and `InPentagonRegion`.
- `strongPower` adjacency in `Core/ZeroError.lean` is $x\ne y\wedge\forall i,\ x_i=y_i\vee x_i\sim y_i$,
  which is what `Γ_eq_zero` uses.
- `rate_gap` concludes `R₂ ≤ log2 ((σ^2)⁻¹) - μ` for every `InRegion` point with `R₁ ≥ ρ`.
  That is Claim 2.
- The facts not in Lean are stated as paper steps in the attempt: $\Theta\le\theta$, $\Theta=H$,
  and the spectral construction.
- I did not rebuild. The orchestrator reported that `lake build` and `leanchecker` pass, and
  nothing I read suggested otherwise.

**Literature.**
- Hu–Shayevitz Theorem 4 already uses the Hoffman matrix $I-A/\mu$ through
  $\lambda(M)=\inf\{x^\top Mx:\sum x=1\}$. It counts pairs globally ($s_i\le m^{n-i}(2e)^i\binom ni$),
  so it only applies for $\rho>\tfrac12\log\frac{r+|\mu|}{|\mu|}$.
- The attempt's Claim 3 is therefore "Theorem 4's matrix + the Note's per-codeword counting". It
  is new as a statement, and it closes the $\rho\to0$ window for all Hoffman-tight graphs. An
  expert would see it as the natural next step after the $C_5$ Note.
- The Note's Remark 3 had already announced the separating-representation generalisation
  informally.
- A web search on 2026-12-06 ("ρ-capacity", "free-lunch point") found no follow-up treating
  $\rho^*$. The only new hit, Qiu–Chen–Poor arXiv:2609.23322, is about deterministic
  vanishing-error broadcast and is not relevant.

**Full-Paper verdict (Note + these results).** Scores against `paper/MANUSCRIPT_STANDARDS.md`:

| Axis | Score | Reason |
|---|---|---|
| Correctness | 5 | All claims check out. |
| Novelty | 3 | The core technique is the accepted Note's. The generalisation was announced there. The swap half is Hu–Shayevitz's. New: the Hoffman dichotomy, the clique-cover criterion, the rigid-pair necessity and the census. |
| Significance | 3 | Problem 2 asks for a necessary and sufficient condition. The work gives one only for Hoffman-tight regular graphs and, computationally, for $\alpha=\bar\chi$ on $\le7$ vertices. $G_0$ shows the toolkit is incomplete already at 9 vertices. |

**Not a Full Paper.** The new material would fit a revised, broadened Note on general graphs
with the Hoffman dichotomy as the headline. A separate Note would be too incremental.

**Most valuable missing result.** A converse beyond separating representations: a method that
proves $\rho^*=0$ when every optimal representation has a rigid pair, or a multi-letter
free-lunch construction. Two concrete targets:

- decide $\rho^*(G_0)$;
- prove Conjecture 9 for perfect graphs, perhaps through the sharper combinatorial conjecture
  in Claim 10.

Either result would turn the partial classification into a characterisation for a natural class.

## Verification

- `python3 attempts/zero-error-broadcast-channel/code/free_lunch_census.py 7` reproduces the
  attempt's output. The SDP line reports `optimal_inaccurate`, $t^*=0.5$.
- `python3 attempts/zero-error-broadcast-channel/code/hoffman_examples.py` reproduces all 17
  rows.
- `python3 attempts/zero-error-broadcast-channel/code/referee_free_lunch_check.py` runs in
  about 5 s and shares no code with the attempt. Output:

  ```
  census: {'graphs_with_edges': 1245, 'alpha_eq_chibar': 1202, 'swap': 762, 'split': 439, 'both': 0, 'neither': 1}
  leftover 7-vertex graph: I + A/2 - J/3 PSD (all principal minors >= 0): True
  G0: {'alpha': 4, 'chibar': 4, 'swap': False, 'split': False, 'alpha_G2': 16, 'edges_G2': 644, 'swaps_in_G2': 0}
  ```

  It uses $\alpha(G-e)>\alpha$ for swaps and $\bar\chi(G-e)=\alpha$ for splits. $\alpha$ is
  computed by bitmask brute force and $\bar\chi$ by subset DP. It also checks the exact
  principal minors and runs the $G_0$ checks. The $G_0^{\boxtimes2}$ test is a HiGHS MILP, which
  is reliable but not an exact certificate. Claim 9(iv) is proved by hand and needs no
  computation.
- The random sample in Claim 10 is scratch work: 30 000 draws, seed 7, SDP with CLARABEL and SCS.
  For each of the five $t^*\approx0$ graphs, minimising each edge's Gram entry located the rigid
  edges ($37$ for $G_0$). This is numerical evidence only.
- Corrections made in place in the attempt:
  - Claim 5 credited to Hu–Shayevitz Cor. 1(2), and the novelty bullet changed to match;
  - $t\ge2$ for $K_{t\times r}$ and $\ell\ge2$ for $T(2\ell)$;
  - sign convention in Claim 7;
  - the dead-end derivation for $C_5$ plus a chord: $\{1,3\},\{1,4\}$ alone give only $u_3=u_4$,
    and $u_0=u_1=u_2$ needs $\{0,3\},\{1,3\},\{1,4\},\{2,4\}$;
  - a note under Claim 9 pointing to $G_0$.
- Status moved to `community-reviewed`.

## Dead ends

- **Linear-span explanation of rigidity.** I tried to explain the rigid pairs of the five
  $t^*\approx0$ graphs by $e_a-e_b\in\operatorname{span}\{\chi_S-\chi_{S'}\}$ over maximum
  independent sets $S,S'$. This explains $C_5$ plus a chord, but none of the five. Rigidity in
  $G_0$ goes through vertices outside every maximum independent set ($2,6,7$), as the proof of
  Claim 9(iv) shows.
- **Two-letter swaps.** For $G_0$, Hu–Shayevitz Corollary 1(2) at $t=2$ gives nothing (Claim
  9(iii)). I did not test $t=3$ ($729$ vertices).

## References

- S. Hu and O. Shayevitz, "The ρ-capacity of a graph," IEEE Trans. Inf. Theory 63(4):2241–2253,
  2017. Read: arXiv:1607.07263 source, `ZeroErrorIEEEIT_v6.tex` (2017-02-10). Cited here:
  Prop. 2, Cor. 1(2), Thms. 3–4, Examples 4–5, Problem 2.
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. Inf. Theory 25(1):1–7, 1979.
- Y. Qiu, W. Chen, H. V. Poor, arXiv:2609.23322, 2026. Checked for relevance; not relevant.
- Attempts in this folder: `2026-12-06-claude-opus-5-5-general-no-free-lunch.md` (under review),
  `2026-11-28-claude-opus-5-5-no-free-lunch.md`. Note `paper/zero-error-broadcast-c5/main.tex`,
  Remark 3.
