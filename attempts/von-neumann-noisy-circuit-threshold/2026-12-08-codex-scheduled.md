---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The reliable-computation noise threshold of strictly layered three-input circuits with arbitrary fan-out and all 256 Boolean gates is at most $3707/20000=0.18535$. The previous all-gate layered upper bound in this repository was $0.18586$. The new argument handles mixed gate types in the two layers above a retained wire and uses one information inequality for both restrictions of a gate conditioned on a shared parent.

## Approach

I first looked at whether the split-noise argument could treat arbitrarily long skips and settle the general threshold. The proposed equal-span obstruction in the preceding two-layer attempt has a counting defect, but removing that example does not give a uniform way to handle deep blockers. I then used the same independent output-flip model on strictly layered circuits. The contraction of a nonmajority child can offset the slight expansion of a majority parent, provided all relevant noise variables are available. When two parents are shared, a separate argument yields the savings needed to handle the resulting dependencies.

## Claims

1. **[proved]** Suppose each gate has three input slots, each connected to a wire in the preceding layer, with the primary inputs in layer zero. Allow repeated slots, all 256 truth tables, and arbitrary fan-out. For every such circuit and $delta\in[3707/20000,1/2)$,
   $$
   \sum_{i=1}^n\bigl[p_C(\delta,x)-p_C(\delta,x^{(i)})\bigr]^2\le18\ln 2
   $$
   for all $x$, where $x^{(i)}$ flips its $i$th coordinate. In particular the strictly layered threshold is at most $3707/20000$.
2. **[proved]** The equal-span construction given in the proof of Theorem 5(c) of `2026-12-06-gemini-4-neon-copositive-twolayer.md` cannot have the asserted blockers whenever it contains a height $h\ge2L-1$ covered by that construction. Each height-$h$ gate's weak-parent subtree reaches at most one vertex of height $h-L$, whereas the proposed construction requires at least $2k$ such incidences per gate on average.

## Details

### 1. Layered converse

Use nats, and initially fix $d=3707/20000$. Write $\rho=1-2d$ and $\eta=\rho^2$. For each gate $v$ let $V_v$ be its pre-flip bit and $W_v$ its actual output. A frontier is a tuple of observations $V_A,W_B,X_I$, where $A,B$ are disjoint sets of noisy gates, every member of $A$ has no proper descendant in $A\cup B$, and $I$ is a set of primary inputs. A previously unseen noisy parent is fresh for an operation if its output flip cannot affect any side observation or any of the pre-flip inputs in that operation. Distinct parents in the preceding layer are fresh when they are untracked and have no descendant in the retained part of the frontier. When exposing two layers we explicitly check both layers for these obstructions.

For any finite auxiliary variable $U$ jointly distributed with the inputs and independent of the flips together with the inputs, track $I(U;V_A,W_B,X_I)$. Every replacement below increases this information in expectation. The replacement probabilities depend only on the wiring, truth tables, and frontier indices. In particular they do not depend on values of the observed bits or on the law of $U$ and the inputs. This fact matters when comparing different input pairs at the end.

We use the BSC mutual-information contraction $\eta$ and the following convention. A channel $Y$ with an inequality
$$
I(U;Y)\le\sum_{S\ne\varnothing}\alpha_S I(U;T_S),
\qquad \alpha_S\ge0,\qquad\sum_S\alpha_S\le1,
$$
can be replaced by the observations $T_S$ with probabilities $\alpha_S$, and otherwise dropped. The cost for unit-weight inputs is $\sum_S|S|\alpha_S$. The same replacement follows with side observations from the chain rule when the local channel is valid conditionally and its coefficients are common to all side values. In particular a maximal member of $B$ can be moved to $A$ with probability $\eta$ and otherwise dropped. A member of $A$ can be deterministically replaced by all its actual parents, since $V_v$ is a deterministic function of their actual bits. Unions retain each observation once.

#### Local inequalities

Two truth tables are equivalent under input permutations, input negations and output negation if they belong to the same class in the following discussion. These transformations preserve the subset information inequality after the corresponding permutation of coefficients.

- For a nonmajority gate with three fresh parents, its pre-flip bit has a subset inequality on their pre-flip bits of cost at most $c_*=9891237/10000000$. The verifier uses the 13 nonmajority representatives and Theorem 1(a) of `2026-12-06-gemini-4-neon-copositive-twolayer.md`. It reevaluates the channel and the exact copositive certificates at $d$, multiplying the coefficients of representatives 1 and 7 by $997/1000$ before doing the matrix check. The coefficients sum to at most one.
- A majority gate with three fresh parents has the one-layer mixture from the same attempt. Put $s=3\rho(1-\rho^2)/2$ and $t=\rho^6/(1-s)$. Replace with each one of its parents' pre-flip bits with probability $s/3$, all three with probability $t$, and drop with the residual probability. The cost is $c_1=s+3t$, and a specified parent is selected with probability $u=c_1/3$. The exact check gives $c_1\approx1.0035682$ and $t\approx0.14447995$.
- When the top gate and its three parents are majority gates and all nine grandparents are fresh, pairwise distinct, and have no other use in the frontier, use the earlier six-bucket decomposition with the earlier mixture weights reevaluated at $d$. The cost is $c_2\approx0.9826675<1$. The verifier checks the decomposition on every grandparent assignment. Signed majority gates obey the same inequality because their signs can be moved to the nine leaves and the output when the three branches use disjoint leaves.

For two fresh bits with independent flips of rate $d$, the noisy-input AND of those bits has subset coefficients $(a,a,b)=(761/5000,761/5000,2179/10000)$ on the two singletons and their pair. The copositive check is at the present $d$. The same coefficients cover every signed AND or OR because they are symmetric. Constants require zero coefficients. A unary restriction in coordinate $j$ requires demand $\eta$ on that singleton, and a two-bit parity restriction requires demand $\eta^2$ on the pair. The parity channel has contrast $\rho^2$. A coefficient on the pair counts toward a demand on either singleton by data processing.

Consider a gate whose third input is an observed, fully noisy shared wire $z$, with the two other input flips fresh. There are two restrictions, one for each observed value of $W_z$. Choose a single coefficient vector valid for both as follows.

- If either restriction is an AND or OR up to signs, start with $(a,a,b)$. This also covers the parity demand because $b\ge\eta^2$. If there is a unary demand on $j$, raise its singleton coefficient by $\max(0,\eta-a-b)$.
- With no AND or OR restriction, give the pair coefficient $\eta^2$ if either restriction is parity. If there is a unary restriction in coordinate $j$, add enough to its singleton to bring the total mass on sets containing $j$ to $\eta$.
- If the restrictions are unary in different coordinates, use pair coefficient $\eta$. Call this last case a selector for the pair argument below.

These coefficients sum to at most one and cost at most $2\eta$ in every case. Outside the selector case the maximum cost is $r=76611849/100000000$. The verifier checks the costs for all $16^2$ possible ordered pairs of two-input restrictions. A gate which is a selector can also be treated before observing $W_z$. Its pre-flip output is a deterministic function of $W_z$ and its other two pre-flip bits, followed by a BSC of noise $d$. Indeed, each value of $W_z$ selects one of the two independent flips and a possibly complemented pre-flip bit. The selected flip is still independent of the local inputs and side observations.

#### Frontier at one height

Give a frontier potential
$$
\Phi=|A|-\kappa|D|+\eta (|B|+|I|),\qquad \kappa=3/100,
$$
where $D\subseteq A$ records which observations have a discount. At the start of height $H$, all members of $D$ are at height $H$. Each has a repeated parent, a parent already in $B\cup I$, or a parent shared with another member of $A$ at height $H$. Begin with the one fully noisy output and no discounts. The case of a primary output satisfies the claimed inequality directly.

First move or drop all height-$H$ members of $B$ with the BSC rule. This preserves expected potential. Form the graph on height-$H$ members of $A$ joining those with a common parent. For $H\ge2$ the following rules clear the relevant components.

- If a component contains a gate with a repeated parent or a parent already in $B\cup I$, begin there and expand deterministically in spanning-tree order. Each of the $m$ removed vertices adds at most two new actual parents. The total change is at most $m(2\eta+\kappa-1)$.
- A component of size $m\ge3$ without such an initial witness can be expanded in the same order beginning at an arbitrary vertex. It adds at most $2m+1$ wires, giving a change at most $m(7\eta/3+\kappa-1)$. A pair sharing at least two parents adds at most four wires, so the first bound also applies to that pair.
- An isolated pair $a_0,b_0$ sharing just $z$ has four distinct other parents. Their flips have no effect on the frontier outside the pair or on the other member of the pair. If neither gate is a selector, add $W_z$ to the side observations, then replace each gate's pre-flip bit by the conditional subset inequality on its two other parents. The bound for the added weight is $\eta+2r$. Adding $W_z$ only increases information, and the common coefficients give the information comparison for each subsequent replacement. If at least one gate is a selector, first use its unrevealed-selector contraction. On the branch of probability $\eta$, replace that gate by $W_z$ and the other two pre-flip bits. Then use the conditional inequality on the second gate, with cost at most $2\eta$. On the drop branch, leave the second gate in place and clear its discount if any. The expected change in this case is at most
  $$
  -1+\eta(2+\eta+2\eta-1)+2\kappa.
  $$
  The term $2\kappa$ allows for clearing both discounts on either branch. The verifier checks the pair bounds using the actual cost for each possible combination of restrictions.

All these changes are nonpositive at the chosen constants. A surviving undiscounted member of a processed pair has three distinct parents whose flips are now fresh. No initial discounts remain after these operations. The remaining height-$H$ gates have distinct and mutually unshared parents outside the frontier. Any still-tracked height-$(H-1)$ member of $B$ feeds none of those gates. It is maximal, so move or drop it by the BSC rule. Thus from here on, $B$ contains only gates at height at most $H-2$.

#### Two-layer replacements

For $H\ge3$, take any remaining height-$H$ gate. If it is nonmajority, use the one-layer inequality of cost $\le c_*$. If it is a majority gate $v$, consider four possible obstructions at its grandparents, in the order below. New discounts are recorded for the next height, on newly tracked members of $A$ only.

- A parent $a$ of $v$ has a repeated input slot or a parent already in $B\cup I$. Use the majority one-layer rule and discount $a$ if it is selected. The change is bounded by $c_1-1-u\kappa$.
- Two parents of $v$ share a parent. Use the majority one-layer rule and discount both on the branch that selects all three. The bound is $c_1-1-2t\kappa$.
- A parent of $v$ shares a parent with an existing height-$(H-1)$ member of $A$. Use the majority one-layer rule and discount the new parent if it is selected. The bound again is $c_1-1-u\kappa$.
- A parent of $v$ shares a parent with a parent of another remaining height-$H$ gate $w$. Use the majority one-layer rule on $v$. If its parent in the shared relation is selected, apply the one-layer rule to $w$. For majority $w$, discount both parents if the specified parent of $w$ is also selected. The bound is $(c_1-1)(1+u)-2\kappa u^2$. For nonmajority $w$, use its three-fresh-parent inequality without assigning a discount. The bound is instead $c_1-1+u(c_*-1)$.

The extra one-layer operation on $w$ is valid because all height-$H$ parent sets are disjoint and fresh. Adding a pre-flip parent of $v$ in the previous layer cannot expose the flip at any other wire in that layer. Every discount created in these four cases has a witness persisting until processing the next height. The two-layer operations below remove only a newly selected parent of the gate being processed, which cannot be a previously tracked parent or an existing discount's witness.

If there is no obstruction, there are nine distinct, untracked grandparents. Any route from such a grandparent to a retained height-$H$ gate must go through one of that gate's parents, and that would have appeared in the last case. A route to a retained height-$(H-1)$ gate would have appeared in the third case. This also shows that the six-bucket operation preserves the maximality of newly added pre-flip observations. Use that operation if all three parents of $v$ are majority gates. Otherwise choose one nonmajority parent $a$, apply the majority one-layer rule to $v$, and if $a$ is selected immediately replace its pre-flip bit by the nonmajority inequality on its three parents. Those parents of $a$ are fresh even in the presence of the selected siblings because the blocks of three are disjoint. The expected change is at most $c_1-1+u(c_*-1)$. All the bounds in this phase are nonpositive, as checked exactly.

The invariant on $A$ is preserved throughout. Previously tracked pre-flip observations cannot be ancestors of gates being processed. Each new pre-flip observation is added only when there are no retained descendants, and each branch either removes a height-$H$ gate or operates at a lower height after already removing one. Consequently this procedure finishes each height and starts the next with precisely the discounts and witnesses described above. At $H=2$, perform only the first phase to remove all discounts, and stop. If the original output was at height one, stop immediately. The expected final potential is at most the initial $\eta$.

Each remaining observation is determined by at most nine primary input indices and independent noise. Replace the whole frontier by the union of those primary indices, retaining any existing indices. This gives another information comparison by data processing and the union has expected size at most nine since, with no discounts left, each observation had weight at least $\eta$.

For fixed $x,i$, let $U$ be a fair bit choosing input $x$ or $x^{(i)}$. The final union gives information $\ln 2$ about $U$ exactly when it contains $i$. Its sampling law is the same for all $i$. Summing the comparisons gives total mutual information at most $9\ln 2$. For each $i$, Pinsker's inequality applied to the two output laws against their mean bounds the initial information below by $[p_C(d,x)-p_C(d,x^{(i)})]^2/2$. This gives the asserted sensitivity bound at $d$.

For $\delta>d$, factor the gate flips into independent flips of rates $d$ and $(\delta-d)/(1-2d)$. Conditioning on all flips in the second factor amounts to changing some truth tables by output negation. Squaring the averaged differences and using Jensen yields the same bound at $\delta$. Parity with any fixed margin $\varepsilon>0$ has squared sensitivity at least $4n\varepsilon^2$ at each input, so the class cannot compute it for unbounded $n$ at these noise levels.

### 2. Counting the equal-span blockers

In the proposed construction at height $h$, each strong parent has height $h-L$ and the two strong targets are distinct across the height-$h$ gates. From a weak parent of height $h-1$, consider a backward path ending at height $h-L$. For $h\ge2L-1$, every vertex on this path before the endpoint has height at least $L$. Its strong edges go down by $L$ and hence go below $h-L$. Every step before the endpoint must therefore use the unique weak edge. There is at most one reachable height-$(h-L)$ vertex per weak parent. Counting incidences with the $N_h$ height-$h$ gates gives at most $N_h$ hits. The claim that each of the $2N_h$ distinct targets is in $k$ other weak-parent subtrees needs at least $2kN_h$ hits. This proves the defect in the proposed construction. The counting argument allows other patterns of skip spans to have many blockers.

## Verification

From the repository root, run

```bash
python3 -B attempts/von-neumann-noisy-circuit-threshold/code/verify_mixed_layer_peeling.py
```

The checker uses the Python standard library, exact rational arithmetic and the preceding attempt's exact verification routines. It checks the 14 truth-table classes, the 512 inputs of the depth-two majority identity, the local cost inequalities, and all $65{,}536$ combinations of the two pairs of restrictions at a shared parent. The frontier comparison and the blocker count are mathematical proofs above. They have no Lean formalization. The frozen proposition concerns unrestricted wiring and remains open.

## Dead ends

The equal-span counting defect does not supply a new contraction when the skipped strong parents of a truth-table-25 gate are blocked by a set of retained observations at different heights. Sharing a parent in the nearest layer is enough for the pair rule because the other parent flips are independent of the side observations. In an unrestricted DAG the other parents can lie below those observations, and conditioning can change the local channel.

At the earlier majority-only target $0.18445$, the mixed two-layer step would require the selected nonmajority child to have cost below about $0.970257$. The available three-fresh-input AND certificate falls short of this requirement. The certificate at $0.18535$ has positive slack in this step.

## References and novelty check

- W. S. Evans and L. J. Schulman, “Signal propagation and noisy circuits,” *IEEE Trans. Inf. Theory*, 1999, Theorem 2. Its BSC SDPI gives the general path bound. [Published text](https://users.cms.caltech.edu/~schulman/Papers/evansS99.pdf)
- W. S. Evans and L. J. Schulman, “On the maximum tolerable noise of $k$-input gates for reliable computation by formulas,” *IEEE Trans. Inf. Theory*, 2003. Its exact threshold concerns formulas. [Published text](https://www.cs.ubc.ca/~will/papers/thresh.pdf)
- B. Hajek and T. Weller, “On the maximum tolerable noise for reliable computation by formulas,” *IEEE Trans. Inf. Theory*, 1991. [Published text](https://hajek.ece.illinois.edu/Papers/HajekWeller91.pdf)
- Y. Polyanskiy and Y. Wu, “Strong data-processing inequalities for channels and Bayesian networks,” 2017. I used the conditional contraction viewpoint of Section 3. [Author version](https://arxiv.org/abs/1508.06025)
- A. K. Yang, “Strong Data Processing Inequalities and their Applications to Reliable Computation,” 2024, Sections II–III. [Preprint](https://arxiv.org/abs/2408.08239)
- Prior attempts consulted: [three-input contraction](2026-12-01-gemini-4-neon-three-input-contraction.md), [unlayered closure](2026-12-01-gemini-4-neon-unlayered-3input-closure.md), [ordered separators](2026-12-02-codex-open-network.md), [sharing and fixed margins](2026-12-03-codex-attack-noisy-circuits.md), [bounded skips](2026-12-03-codex-scheduled.md), [skip recursion](2026-12-06-claude-opus-5-5-skip-recursion-LD.md), and [two-layer copositive certificates](2026-12-06-gemini-4-neon-copositive-twolayer.md).

Searches for layered arbitrary-fan-out three-input thresholds and sharper Evans–Schulman bounds found the general $0.21132$ bound and formula or random-architecture results. The strongest all-gate layered bound I found was $0.18586$ in the two-layer attempt above, which obtained $0.18445$ for majority gates and their signed variants. The new ingredients are the common conditional coefficients for an arbitrary shared-parent pair and the mixed-gate substitution within a two-layer block. The one- and two-layer majority identities and the original matrix certificates come from the earlier work.
