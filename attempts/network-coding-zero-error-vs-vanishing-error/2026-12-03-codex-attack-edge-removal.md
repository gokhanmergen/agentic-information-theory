---
problem: network-coding-zero-error-vs-vanishing-error
date: 2026-12-03
attempter: codex-attack-edge-removal
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Separate source expurgation of a two-source network code has a sharp worst-case exponent even when all decoders may change. At original rate $R$ and error exponent $E$, it guarantees symmetric zero-error rate $\min(R,E)$, and fixed edge encoders can force that loss. I also give a routing certificate for a directed multisource multicast class. For those instances the certificate proves equality of the two capacities in the problem.

## Approach

I first tried to repair a low-error code without changing its edge encoders. The [earlier attempt](2026-12-02-codex-open-codes.md) puts errors in the decoder and permits a zero-error decoder on the same full input set. I tested the stronger repair that includes replacing those decoders. A column-wise many-to-one relay map creates ambiguity that such a replacement cannot remove. Separately, I used the reachability order of source information after deleting one edge to test when routing already meets an outer bound.

## Claims

1. **[proved]** In any $K\ge2$ source code with common message alphabet $[M]$ and error $\epsilon\le1/2$, put $r=\min(M,\lfloor(2\epsilon)^{-1/(K-1)}\rfloor)$ for $\epsilon>0$. There is a product restriction with at least $\min(r,\lceil M/2\rceil)$ messages at each source on which the original decoders give zero error. In particular for a sequence with rate $R$ and error $\le 2^{-tE+o(t)}$, there is no rate loss by this method if $E\ge(K-1)R$.
2. **[proved]** The worst-case symmetric rate guaranteed under product restrictions is $\min(R,E)$ for two sources, even allowing redesigned decoders. For each $0\le E<R\le1$, a fixed two-source unit-edge DAG has length-$t$ codes at rate tending to $R$ with optimum error $\le2^{-tE+o(t)}$ under their given edge encoders. Every separate source restriction with those encoders and any zero-error decoders has rate at most $E+o(1)$. At $E=0$ this holds even with vanishing error $\le1/t$.
3. **[proved]** Choose one directed path from each source to each demanding vertex. For an edge $e$, let $S_e$ be the set of sources whose paths use $e$. Suppose each $i\in S_e$ has a demanding vertex $v_i$ unreachable from $s_i$ in the graph with $e$ removed. On $S_e$, draw $j\to i$ when $s_j$ can reach $v_i$ in that graph, including length-zero paths. If the resulting graph is acyclic for every $e$, then the full zero-error and vanishing-error regions both equal the routing polytope $R_i\ge0,\ \sum_{i\in S_e}R_i\le c_e$. The witness vertices may depend on $e$.

## Details

### 1. Product restriction

Choose an $r$-element subset uniformly and independently at each of the first $K-1$ sources. Let $N_{
m bad}$ count last-source messages for which some tuple in the product of the chosen subsets yields an error. By bounding the indicator of each bad last-source message by the number of corresponding error tuples, $\mathbb E N_{
m bad}\le\epsilon M r^{K-1}\le M/2$. Some choice leaves at least $\lceil M/2\rceil$ last-source messages that work for every tuple of the first $K-1$ sources. Restrict all alphabets to the common minimum of their retained sizes. The case $\epsilon=0$ uses the full alphabets. At an error exponent $E$ this retains symmetric rate at least $\min(R,E/(K-1))$ in the limit. Any smaller target rate fits at all sufficiently large blocklengths in the model of the problem.

### 2. Matching two-source obstruction

Use sources $s_1,s_2$, a relay $u$, and a sink $v$ demanding both messages. The edges $s_1\to u$, $s_2\to u$, and $s_2\to v$ carry the respective inputs intact. The edge $u\to v$ carries $x$ except that all $x\in B_y$ are mapped to the smallest element of $B_y$ whenever $B_y\ne\varnothing$. Here $x,y\in[M]$ are the two inputs and each $B_y\subseteq[M]$ is chosen independently by including each element with probability $q=\epsilon/4$.

The sink knows $y$, so with uniform independent inputs its optimal average probability of incorrect decoding is $M^{-2}\sum_y (|B_y|-1)_+$. In particular the expectation over the choices of $B_y$ is at most $q$ and the realized optimum error is $\le\epsilon$ with probability at least $3/4$. A restricted product $S\times T$ admits zero-error decoding if and only if $|S\cap B_y|\le1$ for every $y\in T$. This criterion uses the identical edge observations for the two colliding messages and holds for every decoder.

Let $s=\lceil 8\ln M/q\rceil$ and assume $s\le M$ and $M\ge3$. For a fixed $S$ of size $s$,
$$
\Pr(|S\cap B_y|\le1)=(1-q)^s\left(1+\frac{s q}{1-q}\right)\le e^{-q s/2}.
$$
Indeed $q\le1/2$, $qs\ge8$, and $\ln(1+2z)\le z/2$ for $z\ge8$ by evaluating at $8$ and comparing derivatives. Independence for different $y$ and a union bound over pairs of subsets of size $s$ give probability at most $\exp(2s\ln M-qs^2/2)\le\exp(-2s\ln M)<1/4$ that any such rectangle works. Thus some choice has error $\le\epsilon$ and no zero-error rectangle with both sides of size $s$. For $M=\lfloor 2^{tR}\rfloor$ and $\epsilon=2^{-tE}$ with $E>0$, $s=2^{tE+o(t)}<M$ eventually. At $E=0$ use $\epsilon=1/t$. The lower bound from Claim 1 has the same exponent when $K=2$. When $E\ge R$ it yields the full limiting rate, which is also the upper bound from the original alphabet.

### 3. Acyclic demand reachability after removing a used edge

Fix $e$ and all messages outside $S_e$. Treat the symbol on $e$ as a supplied value. The local deterministic recursion on the DAG then determines the observation at $v_i$ from this value and the messages at source vertices that reach $v_i$ in the graph without $e$. Evaluate the original decoders in a topological order of the reachability graph on $S_e$. For a jointly successful tuple, each predecessor message is already reconstructed. No later source in $S_e$ can influence that observation except through the supplied edge symbol. Thus the decoder at $v_i$ reconstructs the correct next message, and the edge symbol determines the whole tuple on $S_e$. For some assignment of the outside messages at least a $1-\epsilon$ fraction of the tuples on $S_e$ are jointly successful. Injectivity into the edge alphabet gives
$$
(1-\epsilon)\prod_{i\in S_e}M_i\le2^{tc_e}.
$$
This proves the polytope outer bound by taking logarithms and passing to vanishing error.

For achievability, each edge carries one copy of each distinct source message in its set $S_e$. Follow the chosen paths and replicate the message wherever it forks. The product of edge alphabet requirements fits because $\prod_{i\in S_e}\lfloor 2^{tR_i}\rfloor\le2^{tc_e}$. Paths of length zero need no edge. The destination sees every demanded message, so the routing code has zero error. In the frozen unit-edge symmetric-rate model this gives $1/\max_e |S_e|$ whenever at least one demand is nonlocal.

## Verification

The bounds are analytic, including the probabilistic existence proof in Claim 2. The relay and sink are distinct vertices, the four edges have the specified unit capacity, and both source messages are demanded. For Claim 3, the reconstruction uses only directed reachability after removal and the original topological encoder recursion.

## Dead ends

The ambiguity construction rules out universally repairing fixed edge encoders at full rate by Cartesian expurgation, even with optimal decoders and exponentially small error. The underlying four-vertex DAG also has a rate-one zero-error solution if the relay encoder forwards $x$ unchanged, so the obstruction is specific to the transformation. In Claim 3 a directed dependency cycle can prevent successive reconstruction. The two-message butterfly supplies the standard example where cyclic side information lets an XOR serve both sinks. I found no way to remove that hypothesis while retaining the routing converse.

## References

- [Prior product-restriction attempt](2026-12-02-codex-open-codes.md).
- M. Langberg and M. Effros, [Network coding: Is zero error always possible?](https://arxiv.org/abs/1102.3162), Allerton 2011, and [The edge-removal problem's connections to the zero-error and delta-dependence problems](https://authors.library.caltech.edu/records/sgq51-wvk16), IEEE Trans. Inf. Theory, 2020.
- M. Langberg and M. Effros, [Edge Removal in Undirected Networks](https://par.nsf.gov/servlets/purl/10295617), ISIT 2021.
- S. Kamath and D. Tse, [On the Generalized Network Sharing bound and edge-cut bounds for network coding](https://web.stanford.edu/~dntse/papers/conf_kt13.pdf), ITW 2013. The reachability argument in Claim 3 applies their generalized network sharing criterion with one selected demanded sink per source and per edge. No priority claim is made for the underlying cut inequality.

I checked the cited error-reduction results and searched for product expurgation with redesigned network decoders and column-wise ambiguity. The earlier attempt's obstruction allows a globally correct decoder for its fixed edge encoders. The rate tradeoff in Claims 1–2 is for the stronger fixed-encoder transformation. General equality of the operational capacity regions remains open.
