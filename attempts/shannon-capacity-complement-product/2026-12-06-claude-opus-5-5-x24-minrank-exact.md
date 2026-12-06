---
problem: shannon-capacity-complement-product
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

`2026-11-30-claude-opus-5-5-small-n-search.md` certified
$\Theta(X_{24})\Theta(\bar X_{24}) < 22.416 < 24$ for a 24-vertex vertex-transitive graph
$X_{24}$. The upper bound used the fitting matrix $A+I$, which has $\mathbb F_2$-rank 8. That file
closed with an open route to a smaller example. The route needs one of two things:

- an induced subgraph $X_{24}[W]$ on $|W|\ge20$ vertices with $\mathrm{minrank}_{\mathbb F_2}\le7$,
  which would give $\Theta\Theta\le7\cdot2.8=19.6<20$; or
- a smaller $\vartheta(\bar X_{24}[W])$ (already refuted there).

Here I decide the first alternative exactly for $|W|\ge21$, with SAT and native XOR constraints:

1. **minrank of X24 itself.** $\mathrm{minrank}_{\mathbb F_2}(X_{24})=8$ exactly. No fitting matrix
   of any kind beats the $A+I$ choice over $\mathbb F_2$.
2. **Large induced subgraphs.** Every induced subgraph on 23, 22 or 21 vertices has
   $\mathrm{minrank}_{\mathbb F_2}\ge8$. The counts are 24, 276 and 2,024 subsets, all with
   $\alpha=7$.
3. **|W| = 20 is unresolved.** That level has 10,626 subsets. It is the last size at which the
   route could still give a product below $|W|$, and its run was stopped unfinished after
   about 8 h on a heavily loaded shared machine.

So the $\mathbb F_2$-minrank route from $X_{24}$ to an example on 21–23 vertices is closed.

## Claims

1. **[numerical]** $\mathrm{minrank}_{\mathbb F_2}(X_{24})=8$ (`code/x24_minrank_sat_sb.py`,
   `.log`).
   - **Upper bound.** $\mathrm{rank}_{\mathbb F_2}(A+I)=8$, from the earlier file.
   - **Lower bound.** CryptoMiniSat reports UNSAT for "$\exists U,V\in\mathbb F_2^{24\times7}$
     with $\langle u_i,v_i\rangle=1$ and $\langle u_i,v_j\rangle=0$ on non-adjacent ordered
     pairs".
   - **Symmetry break.** Fix an independent set $I$ with $|I|=7$. Then $M[I,I]=I_7$, so $U_I$
     is invertible, and the $GL_7$ action $U\mapsto Ug$, $V\mapsto Vg^{-T}$ makes
     $U_I=V_I=I_7$ without loss of generality.
   - **Status.** This is an exact solver decision. It is labeled numerical because no
     DRAT/FRAT proof was emitted and no second solver was run (see Dead ends).
2. **[numerical]** For every $W\subseteq V(X_{24})$ with $|W|\in\{21,22,23\}$,
   $\mathrm{minrank}_{\mathbb F_2}(X_{24}[W])\ge8$ (`code/x24_sub_minrank.py`, `.log`).
   - **Method.** The same encoding is used on each subgraph. Every $W$ has $\alpha=7$, so the
     symmetry break applies to all of them.
   - **Why this suffices.** $\mathrm{minrank}\ge\alpha$, so $\le7$ would mean exactly 7.
3. **[proved]** Consequence of Claims 1–2. Since $\vartheta(\bar X_{24}[W])\le\vartheta(\bar X_{24})=2.8$,
   the bound $\Theta(G)\Theta(\bar G)\le\mathrm{minrank}_{\mathbb F_2}(G)\,\vartheta(\bar G)$
   cannot certify product $<|W|$ with $\mathrm{minrank}\le7$ for any induced subgraph of
   $X_{24}$ on 21–23 vertices.
   - **What is not excluded.** Other fields ($\mathbb F_3$, …) are not excluded, and neither
     are combinations with $\vartheta$-type bounds on the $G$ side. The earlier file's
     22-vertex example (product $21.672/22$) stands.

## Dead ends

- **|W| = 20 not completed.** Each instance is fast, but 10,626 of them under heavy
  machine load did not finish in 8 h. The obvious next step is orbit reduction under
  $\mathrm{Aut}(X_{24})$, which is vertex-transitive with a large group. It would cut the count
  by roughly $|\mathrm{Aut}|/24$ or more, but I did not implement it.
- **CaDiCaL via pysat.** CaDiCaL through pysat does not support `interrupt()`
  (`NotImplementedError`), so time-limited solves need glucose4 or CryptoMiniSat. The first
  attempt (`code/x24_minrank_sat.py`, plain encoding without symmetry breaking) was superseded
  by the symmetry-broken version. Its run log is not included.
- **No independent UNSAT certificate.** A DRAT proof needs a CNF-only XOR encoding, which is
  much larger. That is left as the obvious verification step.

## Verification

No reviewer.

## References

- `2026-11-30-claude-opus-5-5-small-n-search.md` (the example $X_{24}$, the rank-8 fitting
  matrix, $\vartheta(\bar X_{24})=14/5$, and the open route extended here).
- W. Haemers, "On some problems of Lovász concerning the Shannon capacity of a graph,"
  *IEEE Trans. Inf. Theory*, vol. 25, no. 2, pp. 231–232, 1979 (the rank bound on $\Theta$).
