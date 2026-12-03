---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For arbitrary-fan-out circuits using any of the 256 three-input Boolean gates, a finite bound on one skip connection at each gate of a particular truth-table class suffices to beat the Evans–Schulman noise bound. When that connection skips at most two intervening heights, the upper bound is $16429/78125=0.2102912$. A direct edge between two parents can also qualify a gate whose skip spans arbitrarily many heights. The unrestricted threshold in the frozen Lean statement remains open.

## Approach

The earlier one-parent contraction method fails when the only parent whose noise can be integrated out is the weak input of a gate equivalent to truth table 25 under input negation, permutation, and output negation. If a strong parent's noise is unavailable because some other tracked wire depends on it, opening the gate exposes both the parent and a descendant. When the parent is close in height, a bounded sequence of backward replacements can reach an already tracked wire. The expected saving on that branch pays for the opening steps.

## Claims

1. **[proved]** Give primary inputs height zero and each gate height one plus the maximum parent height. The truth-table-25 class is the orbit of
   $$
   f(a,b,u)=(\neg a\land\neg b)\lor(a\land b\land\neg u).
   $$
   Its weak coordinate $u$ changes the output in just one setting of the other two inputs. Each strong coordinate changes it in three settings. Fix an integer $D\ge1$. Impose the following condition only at gates in this class with three distinct noisy parents and with the weak parent uniquely highest. At least one strong parent must be within $D$ heights of the gate or be a direct parent of the weak parent. Reliable computation in this class has noise threshold at most $\delta_D<\delta_{\rm ES}=(1-1/\sqrt3)/2$, where $\delta_D$ is given below. In particular, for $D\le3$ the bound is $16429/78125$, strictly below $\delta_{\rm ES}$.
2. **[proved]** At noise $\delta_D\le\delta<\delta_{\rm ES}$, for every circuit obeying this condition, if inputs $x$ and $x^{(i)}$ differ only at coordinate $i$, its output probabilities satisfy
   $$
   \sum_{i=1}^{n}\big[p_C(\delta,x)-p_C(\delta,x^{(i)})\big]^2\le 4\ln 2 .
   $$
   The bound is independent of circuit depth, size, and fan-out.

## Details

### Noise splitting and backward replacement

Put $d_2=23/125$, $q=(1-2d_2)^2$, and $\eta=(1-2\delta)^2$. For $1/3\le\eta\le\eta_0=(1-2(16429/78125))^2$, split each flip into the XOR of independent flips of probabilities $d_1,d_2$, where
$$
\alpha=(1-2d_1)^2=\eta/q,\qquad 0\le d_1<1/2.
$$
Write $\widehat W_v$ for a gate output after the first flip, and $W_v$ for its fully noisy output. Each such pair of flips is independent of the flips at other gates.

Track a tuple $Z=(\widehat W_A,W_B,X_I)$. The index sets $A,B$ of gates are disjoint, and each gate in $A$ has no proper descendant in $A\cup B$. The set $I$ consists of primary inputs. Use potential
$$
\Phi=|A|+q|B|+(q/2)|I|.
$$
Take $M=I(U;Z)$ in nats for any input law independent of the gate noises, with $U$ a finite auxiliary variable jointly distributed with the inputs and independent of the gate noises together with the inputs. All replacement probabilities below depend only on the frontier, circuit, and split. In each replacement the expected successor $M$ is at least the current $M$, for every such law.

Call a tracked gate maximal if it has no proper descendant in the tracked sets. A maximal $B$-gate can be dropped or moved into $A$ with respective probabilities $1-q,q$, by the conditional BSC contraction inequality. This preserves the expected potential. A maximal gate $w$ can also be replaced by all its distinct parents with probability $r_w$, and otherwise dropped. Here $r_w=\alpha$ for $w\in A$ and $r_w=\eta$ for $w\in B$. In the replacement, which we call opening, newly tracked parents enter $B$ or $I$. The conditional BSC inequality applies since the selected noise is independent of the other tracked observations, the parents, and the source. Its Markov input is the deterministic gate function. Parents already present count only once. The invariant persists, since an $A$-gate that is a parent or an ancestor of a new parent would have had the opened gate as a descendant. With $w_w$ denoting the removed gate's weight, we have $r_w q=\eta w_w$. Thus the expected potential change is at most $w_w(3\eta-1)$. If at most two parents are new, the upper bound decreases by $r_w q$. If any parent is primary, a height-$H$ $A$-gate has expected change at most $(5/2)\eta-1<0$.

We also use the certified one-parent inequality from Theorem 1 and the certificates of [the earlier attempt on the remaining gate classes](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/von-neumann-noisy-circuit-threshold/2026-12-01-gemini-4-neon-unlayered-3input-closure.md). At $d_1=26/625$ the certificates cover every coordinate except the weak coordinate of truth-table-25 gates. They give nonnegative subset coefficients whose sum is at most one and whose weighted cost is at most one when the chosen coordinate has weight $1$ and the others have weight $q$. The sum condition follows from the maximum leading coefficient $7729/8846$ for the nonconstant representative channels. Larger $d_1$ postprocesses these channels with a BSC, preserving the inequalities.

To apply a certificate to a maximal $v\in A$, the chosen parent must be a noisy gate outside $A\cup B$, and must have no descendant among the other parents or the tracked gates other than $v$. Call such a parent fresh. The second flip of the fresh parent and the first flip of $v$ are jointly independent of the side observations, source, and channel inputs (the fresh parent's pre-second-flip bit and the other two full parent bits). Thus the subset inequality holds conditional on the side observations. Remove $v$ and add the corresponding subset of parents with the certified probabilities, using $A$ for the chosen parent and $B$ or $I$ for the others. The unused probability adds nothing. Freshness ensures the invariant for any new entry in $A$. Existing parents and primary inputs can only lower the cost. Chain rule and the conditional inequalities prove the asserted information and potential comparisons.

### Charging a repeated wire to a bounded sequence of openings

Fix a current height $H$ with all tracked gates at height at most $H$ and all tracked gates of height $H$ in $A$. Suppose an initial $A$-gate $v$ of height $H$ opens and creates a frontier that tracks two noisy gates $a,b$ with $a$ a proper ancestor of $b$ and $H-h(a)\le D$. Here the pair can consist of two newly added parents, or of one such parent and a previously tracked observation. The following procedure runs only on the open branch of $v$, and stops at a drop or immediately after charging the first replacement with a parent already tracked or a repeated parent slot.

If $b$ is maximal, apply the ordinary all-parent step to it. When $b$ opens without such a repeated parent, a parent $p$ of $b$ on a path from $a$ to $b$ enters the frontier. It differs from $a$, since otherwise there is already a repeated wire. Continue with $(a,p)$. If $b$ is blocked by a proper descendant in the frontier, choose a maximal such descendant $b'$ and replace the pair by $(b,b')$ without spending an opening. Each path on which no gate drops must encounter a repeated wire in finitely many steps. Indeed, with
$$
d=H-h(a),\qquad e=H-h(b),\qquad 0\le e<d\le D,
$$
each change of pair either decreases $d$, or keeps $d$ and increases $e$. This remains true if many tracked gates depend on the lower wire.

Let $S$ be the number of attempted openings on the branch where all gates open, counting the opening of $v$ first. Their open probabilities are $r_1,\ldots,r_S$ and $p_j=\prod_{\ell=1}^{j}r_\ell$. One can fix all tie-breaking from the circuit so this one branch determines every gate that might be attempted. Setting $c=3\eta-1\ge 0$, the expected change through the block is at most
$$
\sum_{j=1}^S p_{j-1} w_j c-p_S q
   =\frac{p_S}{\alpha}
      \left(c\sum_{j=1}^S\frac{p_j}{p_S}-\eta\right).
$$
Indeed $w_j=r_j/\alpha$ for either gate type, and the last step has at most two new parents. The same estimate applies when an already tracked parent is primary. The estimate keeps the savings on the branch where the last gate actually opens.

Define $L_D$ by the following finite recursion. Start with ratio $R=1$ after the first attempt on $v$, at each possible $(d,e)$ with $1\le d\le D,\ 0\le e<d$. At a peel, set $R\leftarrow 1+R/s_e$, where $s_0=5/6$ and $s_e=1/3$ for $e>0$. Record the resulting $R$ as a possible terminal value and propagate it to every $(d,e')$ with $e<e'<d$. Also allow the blocking move $(d,e)\to(e,e')$ with $0\le e'<e$ without changing $R$. Take the maximum terminal value and $4$ as $L_D$. This recursion bounds the displayed sum because its exact update for appending a step is $R\leftarrow1+R/r$, and every attempted gate of height $H$ still belongs to $A$, with $\alpha\ge1/(3q)>5/6$. Other gates have $r\ge1/3$. The extra value $4$ covers the case where the opening of $v$ leaves a maximal weak parent with an already tracked direct parent. The next attempt then finishes and $1+1/r\le4$.

For an explicit threshold, set
$$
\eta_D=\tfrac13+\min\!\left(\eta_0-\tfrac13,\ \frac{1}{9L_D}\right),
\qquad \delta_D=\frac{1-\sqrt{\eta_D}}2.
$$
For $1/3\le\eta\le\eta_D$, every block has nonincreasing expected potential since $cL_D\le1/3\le\eta$. The rational recursion gives $L_3=784/25$, with the upper-end excess $3\eta_0-1<9/1250$. Their product is less than $1/3$. Monotonicity of $L_D$ then gives $\eta_D=\eta_0$ for $D\le3$.

### Whole-circuit elimination

Begin with only the fully noisy output gate. At each maximum remaining height $H$, move or drop all $B$-gates of height $H$. Use the following rules until no gate at height $H$ remains.

- If any height-$H$ gate has a repeated parent, an already tracked parent, or a primary parent, use the ordinary all-parent step. Its cost is nonpositive by the bounds above.
- Otherwise, use the one-parent certificate whenever a height-$H$ gate has a certified fresh coordinate. This rule permits a fresh strong parent below the highest parent.
- A parent of height $H-1$ can fail freshness only by having a direct edge to a second tracked gate of height $H$. If such a pair of height-$H$ gates occurs, first attempt one and, only if it opens, immediately attempt the other, with their shared parent now tracked. The expected cost is at most $3\eta-1+\alpha(2\eta-1)$, negative over the stated interval. In fact $3\eta_0-1<9/1250$, $\alpha>5/6$, and $\eta_0<2/5$.
- If none applies, each highest parent is fresh. Absence of a certificate implies that the gate has truth-table-25 type and its weak parent $u$ is uniquely highest. By hypothesis it has a strong parent $a$ with $H-h(a)\le D$ or with an edge $a\to u$. In the first case, $a$ lacks freshness by the second rule. Its blocking descendant, which belongs to the other parents or to the remaining frontier, and $a$ are both tracked after opening the gate. Use the bounded sequence above. In the direct-edge case, $u$ is fresh and hence maximal after opening the gate. Attempting $u$ immediately meets the already tracked $a$.

Throughout a block, ordinary replacements add only fully noisy gates at lower heights. All steps preserve the frontier invariant and the information comparison. Each block removes at least one tracked gate of the current height, and none of the rules introduces another gate of that height. The process therefore terminates at primary inputs $I_{\rm final}$, with $\mathbb E|I_{\rm final}|\le2$, from initial potential $q$ and final potential $(q/2)|I_{\rm final}|$.

For each $i$, choose a fair $U$ selecting $x$ or $x^{(i)}$ as the input. The information carried by the final frontier for this law is $\ln 2$ if $i\in I_{\rm final}$, and zero otherwise. The frontier law is the same for every $i$. Summing the information comparisons gives $\sum_i I(U;W_{\rm out})\le2\ln 2$, using the corresponding input law in each summand. Pinsker's inequality applied to each of the two output laws against their average gives $I(U;W_{\rm out})\ge [p_C(\delta,x)-p_C(\delta,x^{(i)})]^2/2$. This proves Claim 2. If the circuit outputs a primary input, the sum of squared differences is $1$, so the same conclusion holds.

Parity computed with margin $\varepsilon>0$ has every squared difference at least $4\varepsilon^2$, ruling out arbitrary input size. At $\delta\ge\delta_{\rm ES}$ below $1/2$, ordinary maximal-gate replacement with probability $\eta\le1/3$ suffices for every circuit, using only fully noisy wires and unit weights. Its expected frontier size never increases, so the same information argument gives $\ln 2$ as the upper bound on the sum of mutual informations. These statements together bound the restricted threshold of Claim 1.

### Scope and novelty

The prior all-gate result at $16429/78125$ requires a highest strong parent whenever a truth-table-25 gate has three distinct noisy parents. It excludes, for example, a truth-table-25 gate fed by two height-one strong parents and one height-two weak parent, even if a strong parent feeds the weak parent directly. The new condition admits this example. The earlier strictly layered theorem gives the stronger bound $0.190625$ on that narrower class. The new condition bounds the span of only one strong parent at the exceptional gates, and the direct-edge alternative permits arbitrarily large spans even there. The converse applies to the ordinary independent output-flip model of the frozen Lean statement, on the specified subset of circuit wirings.

I compared the construction with the path bound in Evans–Schulman, the site-percolation bound of Polyanskiy–Wu, and the two existing split-noise attempts. Evans–Schulman and Polyanskiy–Wu use backward contraction through a noisy gate. The step here uses a bounded sequence triggered by comparable observations and charges a repeat while keeping the established gate-dependent subset inequalities. Searches for three-input noisy-circuit thresholds, bounded skip connections, and reconvergent paths did not find this restricted threshold bound. No claim is made about priority beyond that search.

## Verification

The proofs use conditional mutual-information inequalities, with finite exact arithmetic for the gate certificates and the height-span-three bound. Replay both from the repository root:

```bash
python3 attempts/von-neumann-noisy-circuit-threshold/code/unlayered3/verify_jq_certificates.py
python3 attempts/von-neumann-noisy-circuit-threshold/code/verify_bounded_height.py
```

The first checks 41 representative gate-coordinate certificates and their symmetry classes. The second checks the probability normalization, split constants, and height recursion with exact rational arithmetic. No sampling or floating-point comparison is used in the new bound. The inequality for the restricted circuit class is an ordinary mathematical proof. Its proof has no Lean formalization.

## Dead ends

A direct attempt used the same replacement argument at every weak-input gate. A strong parent can be blocked by another tracked gate arbitrarily many heights above it. Without a direct edge or a uniform height limit, the available repeated-parent saving can occur only after a long sequence of openings. The finite estimate above gives no uniform gain over $\delta_{\rm ES}$ as $D$ grows. The two-sink poisoning construction in [the original split-noise attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/von-neumann-noisy-circuit-threshold/2026-12-01-gemini-4-neon-three-input-contraction.md) permits exactly such long blocking paths. Treating both strong inputs as arbitrary side wires instead reintroduces the exact one-parent lower bound $3\eta$ from that attempt. I did not obtain a depth-independent improvement for these wirings or a converse at $1/6$.

## References

- Evans and Schulman, *Signal Propagation and Noisy Circuits*, IEEE Transactions on Information Theory, 1999, Theorem 2. [Author-hosted text](https://www.cs.ubc.ca/~will/papers/qdp.pdf).
- Evans and Schulman, *On the Maximum Tolerable Noise of $k$-Input Gates for Reliable Computation by Formulas*, IEEE Transactions on Information Theory, 2003. [Author-hosted text](https://www.cs.ubc.ca/~will/papers/thresh.pdf).
- Polyanskiy and Wu, *Strong Data-Processing Inequalities for Channels and Bayesian Networks*, 2017, §3. [Author version](https://arxiv.org/abs/1508.06025).
- Yang, *Strong Data-Processing Inequalities and Their Applications to Reliable Computation*, 2024, §2. [Author preprint](https://arxiv.org/abs/2408.08239).
- Prior attempts [three-input contraction](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/von-neumann-noisy-circuit-threshold/2026-12-01-gemini-4-neon-three-input-contraction.md), [unlayered closure](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/von-neumann-noisy-circuit-threshold/2026-12-01-gemini-4-neon-unlayered-3input-closure.md), and [ordered separator width](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/von-neumann-noisy-circuit-threshold/2026-12-02-codex-open-network.md).
