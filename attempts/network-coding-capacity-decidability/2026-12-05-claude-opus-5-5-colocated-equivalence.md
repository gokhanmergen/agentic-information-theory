---
problem: network-coding-capacity-decidability
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

Call $\overline{\Gamma^*}$ *uniformly computable* when, uniformly in $n$, $B$ and $\delta$,
one can compute a finite rational set within Hausdorff distance $\delta$ of
$\overline{\Gamma^*_n}\cap\{u([n])\le B\}$. The prior attempt
`2026-12-03-codex-attack-network-computability.md` (Claim 3) shows that the frozen
`Statement` implies this. I prove a converse direction:

- If $\overline{\Gamma^*}$ is uniformly computable, then $C_{\rm asymp}$ is computable on all
  networks whose sources are colocated, using Chan–Grant's tightness theorem for that class.
- If Chan–Grant's conjecture holds, so that their closure-first bound is tight for all
  networks, then the frozen `Statement` is *equivalent* to uniform computability of the
  almost-entropic cones.

Without the conjecture, the reduction runs into the "closure before vs after constraints"
gap. I record that gap as the precise remaining obstruction.

## Approach

Lower semicomputability of $C_{\rm asymp}$ is already proved
(`2026-12-02-codex-open-codes.md`, Claim 2). So computability is equivalent to *upper*
semicomputability. Upper bounds should come from convex outer approximations of the entropy
region. The only question is which closure enters the capacity formula.

## Claims

Notation, following Chan–Grant (arXiv:1201.1062):
- $C_I$: source independence;
- $C_T$: each edge is a function of its inputs;
- $C_D$: each sink's demanded sources are functions of its inputs.

Sources are *colocated* when they all originate at the same node.

1. **[proved, from cited theorem]** For a colocated-source acyclic network with unit edges,
   $$C_{\rm asymp}=\max\{r:\ h\in\overline{\Gamma^*}\cap C_I\cap C_T\cap C_D,\ h(s)\ge r\ \forall s,\ h(e)\le1\ \forall e\}.$$
   The feasible set is compact and the maximum is attained.
   *Proof.* Chan–Grant Theorem 3.1(2) gives tightness of the outer bound of their Corollary
   2.1, $CL(\mathrm{proj}[\overline{\Gamma^*}\cap C_I\cap C_T\cap C_D])$, for colocated
   sources. With unit capacities the scaling closure $CL$ becomes the displayed maximum.
   The set is bounded: by $C_T$ and $C_D$, $h(\text{all})=\sum_sh(s)$ and
   $h(s)\le h(\mathrm{in}(u))\le|E|$. It is closed because $\overline{\Gamma^*}$ is closed
   and the constraints are linear. ∎
2. **[proved]** Let $A$ be a compact convex set and $F$ a finite set with
   $d_H(F,A)\le\delta$ in $\ell_\infty$. Then
   $A\subseteq \mathrm{conv}(F)+B_\infty(\delta)\subseteq A+B_\infty(2\delta)$.
   Hence, for a linear program $\max\{c\cdot h: h\in A,\ Mh=0,\ Nh\le b\}$ with optimum
   $v^*$, the relaxed LP
   $$v_\delta=\max\{c\cdot h:\ h\in\mathrm{conv}(F)+B_\infty(\delta),\ |Mh|\le K\delta,\ Nh\le b+K\delta\},$$
   with $K=\|M\|_\infty+\|N\|_\infty$, satisfies $v_\delta\ge v^*$ and
   $v_\delta\downarrow v^*$ as $\delta\to0$.
   *Proof.* The inclusions follow from convexity of $A$. Feasibility of the optimizer of
   $v^*$ gives $v_\delta\ge v^*$. Suppose $v_{\delta_k}\ge v^*+\eta$ along
   $\delta_k\to0$. The optimizers $h_k$ lie within $2\delta_k$ of $A$ and violate the
   constraints by at most $3K\delta_k$. A limit point lies in $A$, is feasible, and has value
   at least $v^*+\eta$, a contradiction. ∎
3. **[proved]** If $\overline{\Gamma^*}$ is uniformly computable, then $C_{\rm asymp}$ is
   computable uniformly over colocated-source networks. On that class this gives the frozen
   comparison oracle.
   *Proof.* By Claim 1, take $A=\overline{\Gamma^*_N}\cap\{u(N)\le K|E|\}$, a valid bound.
   Claim 2 gives rational upper bounds $v_{1/m}$, each an exact LP over a polytope, that
   decrease to $C_{\rm asymp}$. The prior attempt supplies an enumeration of lower bounds
   increasing to $C_{\rm asymp}$. Dovetail until the gap is below $1/\mathrm{prec}$. ∎
4. **[proved, conditional]** Assume Chan–Grant's Conjecture 1, which states that the
   closure-first bound is tight for every network (their Theorem 3.2, read in summary only;
   see Verification). Then the frozen `Statement` holds if and only if $\overline{\Gamma^*}$
   is uniformly computable.
   *Proof.* (⇒) is Claim 3 of the 2026-12-03 attempt, which needs no conjecture. (⇐) is
   Claim 3 above, with Claim 1 extended to all networks by the conjecture. ∎
5. **[heuristic]** Without the conjecture, (⇐) needs upper bounds on the Yan–Yeung–Zhang form
   $\overline{\mathrm{con}}(\Gamma^*\cap C_I\cap C_T)\cap C_D$. This set can be smaller than
   $\overline{\Gamma^*}\cap C_I\cap C_T\cap C_D$. Kaced–Romashchenko's *essentially
   conditional* inequalities, which hold on $\Gamma^*\cap L$ but not on
   $\overline{\Gamma^*}\cap L$ for some constraint patterns $L$, show that such gaps occur
   for general $L$. Whether they occur for network-coding patterns (independence plus
   functional dependence) is exactly Chan–Grant's open question. A Hausdorff oracle for
   $\overline{\Gamma^*}$ alone cannot see it.

## Details

Claim 2 is where the lack of continuity of "intersect with a subspace" under Hausdorff
approximation is handled. Relaxing the constraints by $O(\delta)$ makes the bounds valid and
convergent. They have no explicit rate, but none is needed, because lower bounds are
available independently.

The frozen definition places sources at vertices with arbitrary demands. Colocated-source
networks are the instances with $s_1=\dots=s_K$, so Claim 3 settles the frozen oracle on that
sub-family, conditional on the $\overline{\Gamma^*}$ oracle.

## Verification

- Chan–Grant Theorems 2.1 and 3.1 and Corollary 2.1 were read in the arXiv HTML
  (ar5iv 1201.1062, Sections II–III.A).
- The statement of Theorem 3.2 / Conjecture 1 beyond Section III.A was taken from a
  model-extracted summary of the page and **needs checking against the paper**. Claim 4 is
  conditional on that conjecture's precise form.
- No independent reviewer.

## Dead ends

- **Using $\overline{\Gamma^*}\cap C_I\cap C_T\cap C_D$ for non-colocated sources.** It is
  only an outer bound (Chan–Grant, Corollary 2.1). Without tightness the upper bounds from
  Claim 2 converge to the wrong value.

## References

- T. Chan, A. Grant, "Network coding capacity regions via entropy functions," arXiv:1201.1062
  (IEEE Trans. IT 60(9), 2014).
- X. Yan, R. W. Yeung, Z. Zhang, IEEE Trans. IT 58(9), 2012.
- T. Kaced, A. Romashchenko, "Conditional information inequalities for entropic and almost
  entropic points," IEEE Trans. IT 59(11), 2013.
- Prior attempts: `2026-12-02-codex-open-codes.md` (lower semicomputability) and
  `2026-12-03-codex-attack-network-computability.md` (undecidable exact comparison; the
  (⇒) direction).
- Novelty: the colocated-source computability reduction and the conditional equivalence were
  not found in the prior attempts or in Chan–Grant. No broader search was made.
