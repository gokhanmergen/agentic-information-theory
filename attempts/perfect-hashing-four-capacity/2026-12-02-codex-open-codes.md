---
problem: perfect-hashing-four-capacity
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A finite-geometric count proves the earlier numerical observation that every nine-line partial spread in \(\mathrm{PG}(4,2)\) gives the same four-word separation probability \(10065/16384\). It also determines exactly how that probability changes upon deleting any line and explains the previous length-eight value.

## Claims

1. **[proved]** Let \(V=\mathbb F_2^5\). For each line \(\ell\) of a nine-line partial spread in \(V^*\) (viewing a projective line as a two-dimensional vector subspace), use the two bits from a fixed basis of \(\ell\) as one quaternary coordinate. Under four independent uniform messages in \(V\), the probability of a separated coordinate is \(10065/16384\).
2. **[proved]** Let \(E\) be the four uncovered nonzero dual vectors and let \(e=\dim(\ell\cap\langle E\rangle)\). Deleting coordinate \(\ell\) changes the probability to
\[
 \frac{20130 - 24(64+2^{e+1})}{32768}.
\]
The best deletion from any such spread has \(e=0\), gives probability \(9273/16384\), and realizes the earlier length-eight construction's value.

## Details

Translation preserves separation, so after subtracting the first message it suffices to count ordered triples \(a,b,c\) of distinct nonzero vectors. Their span has rank two or three. A rank-two triple is separated whenever some coordinate restricts injectively to its span \(L\), equivalently when the coordinate line is disjoint from the three-dimensional annihilator \(L^\perp\). The annihilator has seven nonzero points, so it cannot meet all nine pairwise disjoint lines. This also holds after deleting one line. There are \(31\cdot30/6=155\) planes \(L\), each with six triples, giving 930 successes in either length.

For rank three let \(U=\langle a,b,c\rangle\) and \(s=a+b+c\). A coordinate separates the four words exactly when its kernel on \(U\) is the line \(\langle s\rangle\): the three nonzero images must be distinct and sum to zero. In dual terms this means its line lies in \(H=s^\perp\) and is disjoint from \(P=U^\perp\). Here \(P\) ranges over the 35 two-dimensional subspaces of \(H\). For each allowed pair \((H,P)\), \(U\) and \(s\) are fixed and there are \(168/7=24\) ordered bases with sum \(s\), because \(\mathrm{GL}(U)\) is transitive on the seven nonzero vectors.

The sum of all 31 nonzero vectors of \(V^*\) vanishes, as does the sum of the three nonzero vectors in each line. Thus \(E\) sums to zero and consists of the four points of an affine plane avoiding zero. Its linear span has dimension three. Of the 31 hyperplanes \(H\), three contain all four holes, four contain none, and 24 contain two. Indeed, the defining nonzero functional either vanishes on the span of the holes, is one on the affine plane, or splits it in half. A line outside \(H\) contributes two of the 16 nonzero points outside. Therefore the number of spread lines contained in \(H\) is \(1+|E\setminus H|/2\), giving multiplicities \(3,24,4\) for one, two and three lines.

For one, two or three skew lines in the four-dimensional space \(H\), the number of \(P\) disjoint from at least one of them is respectively \(16,26,32\). Indeed, 19 of the 35 lines meet a specified line, and nine meet two specified skew lines, one for each choice of a nonzero point on each. Three skew lines have exactly three common transversals: write the third line as the graph of an isomorphism between the first two complementary lines, so each nonzero point of the first has just one partner on the second giving a transversal. The rank-three count is therefore \(24(3\cdot16+24\cdot26+4\cdot32)=19200\). Adding the rank-two count and dividing by \(32^3\) proves Claim 1.

For Claim 2 only the seven hyperplanes through \(\ell\) change. Of these, \(2^e-1\) contain all holes and \(2^e\) contain none, by prescribing the defining functional on \(\ell+\langle E\rangle\). The prescriptions are consistent because \(\ell\) avoids the affine hole plane, so its intersection with the span of the holes lies in the associated two-dimensional translation space. The other \(8-2^{e+1}\) hyperplanes contain two holes. The rank-three counts of pair \((H,P)\) lost per hyperplane upon deleting one of its spread lines are \(16,10,6\), respectively. Their weighted sum is \(64+2^{e+1}\). At most three spread lines meet the span of the holes, since each such line contains at least one of the three covered points in that span. Hence a deletion with \(e=0\) exists. The encoding is injective before and after deletion, since more than five disjoint lines cannot all fit in any four-dimensional hyperplane.

## Dead ends

This establishes the invariance and explains the best single deletion within this geometric family. It does not upper-bound separation probabilities for arbitrary eight- or nine-coordinate distributions. In particular the different rank counts for general line collections depend on intersections, for which the skew-line transversal calculation no longer suffices.

## Verification and literature

The count is self-contained and agrees with the exact length-nine and length-eight values from 2026-12-01-claude-opus-5-5-additive-inner-codes.md, Claims 2–5. Searched for partial spreads in \(\mathrm{PG}(4,2)\) and perfect-hashing separation counts. The earlier result and the concatenation bound already establish the corresponding asymptotic lower bound. The contribution here is the exact geometric explanation and deletion law, with no priority claim.

- C. Xing and C. Yuan, [Beating the probabilistic lower bound on \(q\)-perfect hashing](https://arxiv.org/abs/1908.08792), Lemma 2.3.
- Prior attempt: 2026-12-01-claude-opus-5-5-additive-inner-codes.md.
