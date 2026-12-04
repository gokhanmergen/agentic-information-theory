---
problem: shannon-capacity-c7
date: 2026-12-03
attempter: codex-next-c7
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A revised 700-symbol code gives $\Theta(C_7)>3.258840604885446864$. Recomputing the separation constraints after each round of edits improves the preceding exact lower bound. An exhaustive radius-six check closes one route to improving the new code's terminal factor. The general value and the strict separation from Lovász theta remain open.

## Approach

I first tested two routes to the frozen strict inequality. Bukh–Cox's fractional Haemers calculation excludes even unrestricted fitting-matrix rank searches in every strong power. I then tested whether entrywise nonnegativity in the Schrijver/Delsarte relaxation improves the SDP converse. An explicit tensor witness gives the relaxation exactly the Lovász value in every power.

On the construction side, I started from `2026-12-03-codex-scheduled.md`. Its search accepts at most one changed factor per rectangle. A repeat after rebuilding the conflicts can free further changes, including in rectangles already edited. The previous terminal exchange search used Tang's gadget weights. I reapplied the connected search to the 175-symbol branch weights induced by the final 700-symbol witness.

## Claims

1. **[proved]** The [witness](code/repeated_exchanges_20261203/witness.json) gives a size-$M$ independent set in $C_7^{\boxtimes 700}$ satisfying
   $$3.258840604885446864<M^{1/700}<3.258840604885446865.$$
   Its exact size exceeds the preceding two-word exchange witness.
2. **[proved]** With the final three branch inputs, combining rule, and product weights fixed, deleting at most six of the 49 terminal words cannot give a strictly larger weighted code in the induced label separation system.
3. **[proved]** For any odd $q\ge5$, the Schrijver nonnegative theta relaxation of every strong power of $C_q$ equals the ordinary theta value. For any field, the limit of the $n$th roots of the plain Haemers fitting ranks of these powers is $q/2$.

## Details

### 1. Repeated exchanges and exact counting

At a factor position in a rectangle, retain as blockers all other rectangles whose factors in every other position are confusable with some word in the corresponding factor. An inserted word at the chosen position must be nonconfusable with each word in the blockers' factors at that position. It must also have every confusable word of its own original factor among the at most two deleted words. Candidate additions are checked against one another. For every round, the inherited search keeps one candidate per change of the three incidence counts and accepts at most one changed factor per rectangle. It checks separation again when earlier accepts have changed other rectangles in the same book. The next round rebuilds the original factors and blocker relation from the accepted edits.

The three incidences are membership in only the first target neighborhood, only the second, and both. The neighborhoods cover every five-symbol word. For any rectangle with factor cardinalities $s_i$ and first-only and second-only counts $a_i,b_i$, its size and outside count are
$$
J=\prod_i s_i,\qquad Q=\frac{\prod_i(a_i+b_i)-\prod_i(a_i-b_i)}2.
$$
The outside count selects words that meet exactly one target neighborhood in each factor and meet the second one an odd number of times. The verifier confirms the factor and rectangle separation conditions, then adds $J,Q$ over the disjoint rectangles. The fixed heterogeneous branch construction and the BPZ product rule use the five book count pairs to give $M$, with branch lengths $40,80,55$ and four 175-symbol terminal factors. The complete count and geometry equations are also in the preceding two attempts.

Round one accepts 33 edits, including 29 one-for-one and four two-for-two exchanges. Round two accepts one one-for-one exchange. All book cardinalities stay fixed. The width-seven outside count increases by $487{,}808$, and the width-nine outside count increases by $1{,}298{,}557{,}436{,}460$ relative to the preceding witness. Strict comparison with the preceding cardinality and the root enclosure use integers, with denominator $10^{18}$ at both endpoints.

### 2. Terminal exchange certificate

A pair of output labels is certified separated if every pair of summands in the two combining-rule fibers has a separated child-coordinate pair. A terminal word has weight equal to the product of its four label cardinalities. For a potential new word, form a mask of all old terminal words with which it conflicts. The search skips zero-weight words and uses every mask of size at most six. For any proposed exchange, its new words fall into connected components in the incidence graph joining each new word to its old blockers. If the exchange has positive gain, some component has positive gain after paying for the old words in that component. Deleting an old word outside the union of blocker masks can only decrease the gain. A new word with empty blocker mask can be tested without any deletion.

The verifier traverses all 103,689 connected blocker unions through size six, including the empty mask. For each union it gathers the outside words whose masks are contained in it. An exact weighted clique search in the separation graph treats the 97,051 pools whose total candidate weight exceeds the deletion weight. None has an independent-code replacement with positive gain.

### 3. Limits of two converse methods

Let $m=(q-1)/2$, $c=\cos(\pi/q)$ and
$$g(t)=\frac{c+\cos(2\pi mt/q)}{1+c}\qquad(t\in\mathbb Z_q).$$
This is nonnegative, since the minimum sampled cosine is $-c$. Also $g(0)=1$, $g(\pm1)=0$, and the Fourier coefficients are nonnegative since the only frequencies are $0,\pm m$. The matrix with $(x,y)$ entry $q^{-n}\prod_i g(x_i-y_i)$ is positive semidefinite by its Fourier diagonalization. It has trace one, is entrywise nonnegative, and vanishes on edges of the strong power. Its sum is $(qc/(1+c))^n$, equal to ordinary theta by Lovász's cycle formula and product theorem. Thus the extra sign constraints in Schrijver's SDP give equality at every power.

Bukh–Cox, Theorem 3, Proposition 4 and Corollary 10, give a lower bound of $(q/2)^n$ on the rank of any fitting matrix of the $n$th strong power over any field. For the opposite asymptotic direction choose $\lceil(q/2)^n(1+n\ln q)\rceil$ independent uniform translates of $\{0,1\}^n$. A given vertex is missed with probability at most $\exp[-(1+n\ln q)]$. A union bound over the $q^n$ vertices leaves positive probability of covering the graph by these cliques. Assign each vertex to the first clique covering it. The sum of the all-ones blocks on this partition is a fitting matrix of rank at most the number of cliques, over any field. Taking $n$th roots proves the limit.

## Verification

From the repository root, run:

```sh
source_dir="$(mktemp -d)"
git clone https://github.com/k4its1t/c7-shannon-capacity-certificates "$source_dir/rectangle"
git -C "$source_dir/rectangle" checkout --detach d9259511addb40826e47de7286e2719d7cb20041
code=attempts/shannon-capacity-c7/code/repeated_exchanges_20261203
python3 -B "$code/replay.py" "$source_dir/rectangle" --search --independent

git clone https://github.com/gomyway/c9-shannon-c7-lower-bound-certificate "$source_dir/tang"
git -C "$source_dir/tang" checkout --detach b5d6c2c2c981f89f5c62f3db9d26dab045464f81
C7_TANG_SOURCE="$source_dir/tang" python3 -B "$code/replay.py" "$source_dir/rectangle" --terminal-exchanges
```

The default replay verifies both rounds by explicit finite geometry and exact arithmetic. The `--search` option also reruns the searches. `--independent` requires NumPy and checks the final geometry and cardinality through the pinned checker using vectorized coordinate tests and a separate recursion for the counts. `--terminal-exchanges` uses the pinned BPZ label table and exact search. Claims 1 and 2 are finite computer-assisted results without a Lean replay.

## Dead ends

Haemers rank and Schrijver theta cannot prove the requested strict gap by passing to stronger powers. Claim 2 closes only changes within six terminal deletions, preserving the same branch weights and separation relation. Bigger terminal codes, other combining rules, and coordinated changes of the branch and terminal code remain possible.

## Novelty check

I read the ten earlier attempts, Lovász's published paper, Polak–Schrijver's published construction, the Bukh–Cox author version corresponding to the 2019 publication, the BPZ and Tandon preprints, the finite upper bounds of O'Neill et al., and the pinned December continuation. Searches included “Shannon capacity seven cycle upper bound,” “Delsarte C7 Shannon capacity LP,” “fractional Haemers odd cycles,” and “Shannon capacity seven cycle 3.258840.” The strongest previous exact cardinality I found is from `2026-12-03-codex-scheduled.md`. The new witness improves that same 700-symbol integer. Earlier terminal checks cover Tang's other weights and other bounds on deletions. I use the standard product proofs in Claim 3 to record precisely why these approaches stop.

## References

- Prior repository attempts, especially [occurrence edits](2026-12-03-codex-attack-c7.md), [two-word exchanges](2026-12-03-codex-scheduled.md), and [connected terminal exchanges](2026-11-28-m7mdd77-connected-exchanges.md).
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf), *IEEE Trans. Inf. Theory*, 1979.
- A. Schrijver, [A comparison of the Delsarte and Lovász bounds](https://ir.cwi.nl/pub/9904/9904D.pdf), *IEEE Trans. Inf. Theory*, 1979.
- B. Bukh and C. Cox, [On a fractional version of Haemers' bound](https://arxiv.org/abs/1802.00476), *IEEE Trans. Inf. Theory*, 2019.
- S. C. Polak and A. Schrijver, [New lower bound on the Shannon capacity of $C_7$ from circular graphs](https://ir.cwi.nl/pub/30527/30527.pdf), *Inf. Process. Lett.*, 2019.
- P. Buys, S. Polak and J. Zuiddam, [Lean-verified lower bounds for the Shannon capacity of odd cycles](https://arxiv.org/abs/2607.29681), 2026.
- R. Tandon, [Strengthening recursive constructions for zero-error Shannon capacity](https://arxiv.org/abs/2608.30273), 2026.
- E. Inan, [Certificates for new lower bounds on the Shannon capacity of $C_7$ and $C_{13}$](https://doi.org/10.5281/zenodo.24517880), 2026.
- k4its1t, [A higher seven-cycle capacity bound and a sharp four-factor obstruction](https://github.com/k4its1t/c7-shannon-capacity-certificates/tree/d9259511addb40826e47de7286e2719d7cb20041/continuation), December 2, 2026.
- C. O'Neill, M. Kirkby, Astra and Fable, [The fourth strong power of the seven-cycle has independence number at most 112](https://charlesponeill.com/maths-releases/seven-cycle-five/seven-cycle-five.pdf), 2026.
