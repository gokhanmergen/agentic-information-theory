---
problem: shannon-capacity-computability
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I ran a census of how far the standard computable bounds settle $\Theta(G)$ on small graphs.
It covers all 1252 nonempty graphs on at most 7 vertices, up to isomorphism (the networkx
atlas). Lower bounds: $\alpha(G)$, $\sqrt{\alpha(G^{\boxtimes2})}$, induced subgraphs, additivity
over disjoint unions, and joins. Upper bound: Lovász $\vartheta$, computed by SDP.

**The bounds meet for 1244 graphs, and 8 remain undetermined.** All 8 have exactly 7 vertices:
$C_7$, its complement, and six graphs on 8–10 edges. So by these standard bounds every graph on
at most 6 vertices has $\Theta$ determined, numerically to within SDP tolerance $10^{-6}$. This
is consistent with folklore, but I found no primary reference listing it.

For the 8 graphs, exact SAT on the strong cube $G^{\boxtimes3}$ (343 vertices, 120 s per size)
improves the lower bound for two of the six non-cycle graphs, from $\sqrt{10}=3.1623$ to
$32^{1/3}=3.1748$. For $C_7$ it gives $\alpha(C_7^{\boxtimes3})\ge33$, which is known.

The table gives each graph in graph6 format with its edge count $m$, the lower bound from
pass 2 (with any cube improvement after the arrow), and the upper bound $\vartheta$:

| graph6 | $m$ | lower bound | $\vartheta$ |
|---|---|---|---|
| `FhCKG` = $C_7$ | 7 | 3.1623 → 3.2075 (known: $367^{1/5}=3.2578$) | 3.3177 |
| `Fh_gg` | 8 | 3.1623 → **3.1748** | 3.2361 |
| `FhEK_` | 8 | 3.1623 | 3.1966 |
| `FlO[O` | 9 | 3.1623 | 3.1966 |
| `FlgGg` | 9 | 3.1623 → **3.1748** | 3.2361 |
| `FhcYG` | 9 | 3.0000 | 3.0642 |
| `FhUk_` | 10 | 3.1623 | 3.1966 |
| `FzM]W` = $\overline{C_7}$ | 14 | 2.0000 | 2.1099 |

**What this means for the computability question.** The smallest graphs whose capacity
these bounds cannot pin down have 7 vertices. Any algorithm must at least settle these eight.
The gaps range from $0.022$ (`FhEK_`, `FlO[O`, `FhUk_`) to $0.11$ ($\overline{C_7}$).

## Claims

1. **[numerical]** (`code/small_graph_census.py`, `code/small_graph_census_pass1.log`.)
   - $\alpha=\vartheta$ for 1209 graphs (to $10^{-6}$).
   - $\sqrt{\alpha(G^{\boxtimes2})}=\vartheta$ for 22 more.
   - 21 remain after pass 1.

   $\alpha$ and $\alpha(G^{\boxtimes2})$ are exact maximum cliques of the complement.
   $\vartheta$ is a Clarabel SDP, so "settled" means agreement within $10^{-6}$.
2. **[numerical]** (`code/small_graph_census_pass2.py`, `.log`.) Pass 2 uses the following
   rules, each of which is valid:
   - $\Theta(G)\ge\Theta(G[S])$ for induced subgraphs;
   - $\Theta(G+H)\ge\Theta(G)+\Theta(H)$ for disjoint unions, as a lower bound only (since
     additivity can fail), and $\vartheta(G+H)=\vartheta(G)+\vartheta(H)$;
   - $\Theta(G\vee H)=\max(\Theta(G),\Theta(H))$ for joins.

   With these, 1244 graphs are settled and the 8 in the table remain.
3. **[numerical, exact for the lower bounds]** (`code/small_graph_cube_sat.py`, `.log`;
   Glucose 4, sequential-counter cardinality, 120 s per size.)
   - SAT witnesses, re-verified as independent sets, give $\alpha(G^{\boxtimes3})\ge33$ for
     $C_7$ and $\ge32$ for `Fh_gg` and `FlgGg`. These give $\Theta\ge32^{1/3}=3.1748>\sqrt{10}$.
   - For the other five graphs the first new size timed out, with no UNSAT. So no upper bound
     on $\alpha(G^{\boxtimes3})$ was obtained.

## Novelty check

- On 2026-12-06 I ran one web search for small-graph Shannon capacity tables. It found only
  $C_7$-specific sources (Polak–Schrijver, $367^{1/5}$).
- I do not know whether the list of eight undetermined 7-vertex graphs, or the two cube
  bounds, are recorded elsewhere. Treat them as possibly known.

## Dead ends

- **Pass 1 alone left 21 graphs.** It ignored union and join structure, e.g. $C_5+K_1$, whose
  capacity is not settled by $\alpha$ or $\alpha_2$ but is $\sqrt5+1$ by additivity at a
  $\vartheta$-tight component.
- **Solver choice.** CaDiCaL in pysat does not support interrupts. The first cube run hung
  with no time limit. I switched to Glucose 4.

## Verification

Self-checked. The SAT witnesses are re-verified against the product graph, and $\vartheta$
was checked on $C_5$ ($\sqrt5$) and $C_7$ ($3.3177$). No reviewer.

## References

- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. IT 25(1), 1979.
- S. C. Polak, A. Schrijver, "New lower bound on the Shannon capacity of C7 from circular
  graphs," Inf. Process. Lett. 143, 2019.
