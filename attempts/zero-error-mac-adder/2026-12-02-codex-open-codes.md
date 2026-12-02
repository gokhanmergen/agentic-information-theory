---
problem: zero-error-mac-adder
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A code pair cannot beat the classical \(\frac12\log_2 6\) sum rate when one codebook is a direct product of binary affine codes of dimension at most two. The other codebook may be arbitrary and may couple all the blocks. A coset description gives the exact largest partner size for the restricted codebooks.

## Claims

1. **[proved]** For a fixed linear first code \(A\le\mathbb F_2^n\), the graph of collisions between candidate second words decomposes into cosets \(v+A\). In each coset it is the Cayley graph on \(A\) with connection set
\[
 \{d\in A\setminus\{0\}: v|_{\operatorname{supp}d}\in A|_{\operatorname{supp}d}\}.
\]
2. **[proved]** If \(A\) is a coordinatewise direct product of affine codes of dimension at most two, then any uniquely decodable partner \(B\) satisfies \(|A||B|\le 6^{n/2}\). Equality is attained at \(n=2\) by \(A=\{00,11\}\) and \(B=\{00,01,10\}\).

## Details

**Claim 1.** Distinct \(b,b'\) collide if some \(a,a'\in A\) have integer difference \(a'-a=b-b'\). Reducing modulo two gives \(d=b\oplus b'=a\oplus a'\in A\). Conversely on \(\operatorname{supp}d\), the integer difference is matched exactly when \(a=b'\) there, and outside that support both differences vanish. For \(b'\in v+A\) this means \(v|_{\operatorname{supp}d}\) lies in the indicated projection. A largest partner therefore takes an independent set in each coset and sums their sizes.

**Claim 2.** Simultaneous coordinate flips of both users reduce affine first codebooks to linear. Columns zero in a generator matrix can be removed, multiplying the optimal product of sizes by two per removed coordinate, because their output uniquely reveals the corresponding second-user bits. For a dimension-one block of support length \(s\), the coset graph is \(K_2\) when \(v\) is constant on that support, and edgeless otherwise. Its mean independence number over cosets is \(2-2^{1-s}\) and the optimal output count is \(2^s(2-2^{1-s})\). This is at most \(6^{s/2}\). For \(s=1,2,3\) substitute directly, and for \(s\ge4\) use \(2\le(3/2)^{s/2}\).

For a rank-two generator matrix with all three nonzero column types, write their multiplicities as \(a,b,c\ge1\) and total as \(s=a+b+c\). Each of the three nonzero first-code directions has support on a distinct pair of types. Its projection gives every pattern constant within those two types. Thus a direction gives a collision exactly when the second word is constant on each of the two involved types. Under the uniform second word the three constancy events are independent with probabilities \(u=2^{1-a},v=2^{1-b},w=2^{1-c}\); their values depend only on the coset. The coset graph is complete if all three events hold, a matching if exactly two hold, and edgeless otherwise. The mean independence number of these graphs is \(4-2(uv+uw+vw)+3uvw\). The optimal output count is \(2^s\) times this expression. For \(s=3,4,5,6\) substitution over the unordered positive partitions gives respective maxima \(1,3/2,9/4,23/8\), all at most \((3/2)^{s/2}\). For \(s\ge7\) the mean is at most \(4\le(3/2)^{s/2}\). If only two column types occur, their independence over \(\mathbb F_2\) gives a direct product of two dimension-one blocks.

Finally the collision graph of a product of first codes is the strong product of the block collision graphs, because equality of second words in a block imposes no condition on the first word there. Each block graph is a union of cosets of the displayed types. Each coset can be partitioned into exactly as many cliques as its independence number, and so can the whole block graph. Products of the clique partitions give an upper bound equal to the size of the product of individual independent sets. Thus coupling the second words across blocks cannot exceed the product of the block optima.

## Dead ends

In dimension three the coset graphs already permit richer connection sets, so the rank-two clique partitions do not imply the block optimum formula for general linear first codes. Also the \(15\times16\) seed of the earlier exact-gluing attempt cannot arise from this class, since affine codebook sizes are powers of two and the paired output count already exceeds \(6^{6/2}=216\).

## Verification and literature

This is an exact binary-vector argument followed by four small positive-partition cases. Searches for linear constituent codes and binary-adder associated graphs found the earlier graph-based constructions and the finite search of Queseth. The use of a collision graph is standard. The conclusion here concerns arbitrary block length within the specified dimension restriction. No priority claim is made.

- [Graph-Theoretical Construction of Uniquely Decodable Code Pair for the Two-User Binary Adder Channel](https://globals.ieice.org/en_transactions/fundamentals/10.1587/e75-a_4_492/_p), IEICE Transactions E75-A (1992).
- E. Queseth, [Constructions of Codes for the Binary Adder Channel](https://kth.diva-portal.org/smash/record.jsf?pid=diva2%3A1939150), 2024.
- Prior attempts: 2026-11-29-m7mdd77-six-bit-and-weighted-codes.md and 2026-11-30-claude-opus-5-5-collision-exact-gluing.md.
