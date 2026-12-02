---
problem: normality-binary-linear-codes
date: 2026-12-02
attempter: codex-open-codes
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Every coordinate on a weight-eight codeword of a triply even binary linear code is acceptable. More generally this holds for an even-weight code if its projection on that support is doubly even. Consequently all nonzero triply even binary linear codes of covering radius at most eight are normal.

## Approach

Extend the half-flip argument of the December 1 structural attempt. At a putative norm witness, hold the coordinates outside the eight-point support fixed. The possible inside patterns must cover the eight-cube using radii limited by the norm witness. In the one remaining case, self-orthogonality prevents the required cover.

## Claims

1. **[proved]** Let $C$ be an even binary linear code, and let $Q$ be the support of a weight-eight word of $C$. If $C|_Q$ is doubly even, then every coordinate of $Q$ has norm $2R(C)$.
2. **[proved]** In a triply even code (all codeword weights divisible by eight), every weight-eight support satisfies the hypothesis of Claim 1. Every nonzero such code with covering radius at most eight is normal.

## Details

Fix $i\in Q$ and write $R$ for the covering radius. If $i$ is unacceptable, choose a witness $x$. Translate by a nearest codeword so that $0$ is nearest, then flip bit $i$ if it is one. With that flip the distance to the zero half decreases by one and the distance to the one half increases by one, preserving the sum and keeping zero nearest. Write $u=d(x,C_0^{(i)})=\operatorname{wt}(x)$ and $v=d(x,C_1^{(i)})$. We have $x_i=0$. If $u=R$, flipping bit $i$ would put the zero half at distance $R+1$, forcing the one half within $R$ of the flipped word and giving $v\le R+1$. Thus $u\le R-1$.

Flip any four coordinates of $Q$ that exclude $i$, giving $y$. A codeword within distance $R$ of $y$ in the one half is within $R+4$ of $x$. If it lies in the zero half, add the weight-eight word to get the same bound using the other four coordinates of $Q$. Thus $v\le R+4$. By evenness the two distances have the same parity. Since $u+v\ge2R+2$, writing $u=R+a$, $v=R+b$, the only possibilities are $(a,b)=(-1,3)$ and $(-2,4)$. Using the weight-eight word as a candidate for $v$ gives $v\le u+8-2s$, where $s=\operatorname{wt}(x|_Q)$. Hence $s\le2$ in the first case and $s\le1$ in the second.

Identify inside patterns with subsets of $Q$, and write $X=x|_Q$. For a trace $A\in C|_Q$, let $\ell(A)$ be the minimum distance outside $Q$ from $x$ to codewords with trace $A$. Adding the weight-eight word gives $\ell(A)=\ell(Q\setminus A)$. The existence of a codeword within distance $R$ of every word with outside part fixed forces the balls about the inside traces, with radii $r(A)=R-\ell(A)$, to cover the eight-cube. For $i\notin A$ the witness bounds both radii of the complementary pair by
$$
 r(A)=r(Q\setminus A)\le
 \min\{|X\mathbin\triangle A|-a,\ 8-|X\mathbin\triangle A|-b\}.
 \tag{1}
$$
Each trace has size zero, four or eight.

If $(a,b)=(-1,3)$ and $s=0$, the upper bounds on all radii are one, so no trace can cover a point of weight two. If $(a,b)=(-2,4)$ and $s=0$, the zero and full traces have radii at most two, while four-traces have radius at most zero. A point of weight three is uncovered.

If $X=\{j\}$ and $(a,b)=(-1,3)$, the zero and full traces have radius at most two. A four-trace omitting $i$ has bound two when it contains $j$ and zero otherwise. Its complement has the same bound. The point $\{i,j,h\}$ for any $h\notin\{i,j\}$ is uncovered: radius-two four-traces contain exactly one of $i,j$, so their distance to the point is at least three. If $X=\{j\}$ and $(a,b)=(-2,4)$, the zero and full bounds are three. Positive-radius four-traces have radius at most one and contain exactly one of $i,j$. Therefore a weight-four point containing both is uncovered.

It remains that $(a,b)=(-1,3)$ and $|X|=2$. Put $W=Q\setminus(X\cup\{i\})$, of size five. The zero and full bounds are three. For a four-trace $A$ omitting $i$, (1) gives radius at most $-1,1,3$ according as $|A\cap X|=0,1,2$. A weight-four point $W\setminus\{w\}$ cannot be covered by a radius-one pair: two distinct weight-four points have even distance, and this point itself omits $i$ and both elements of $X$. A radius-three trace omitting $i$ has form $X\cup B$ for a two-set $B\subset W$. It meets the point in at most two coordinates, but its complement covers the point if $w\in B$. To cover every such point, the available pairs $B$ must cover $W$. Distinct $B$ are disjoint, since two traces $X\cup B$ in a doubly even linear code have even intersection, and the contribution from $X$ is already two. Disjoint pairs cannot cover five elements. This final contradiction proves acceptability. Evenness and the general lower bound $N^{(i)}\ge2R$ give norm exactly $2R$.

In a triply even code, the intersection of any codeword with the weight-eight word has size divisible by four, by comparing the weights of the words and their sum. Hence its projection is doubly even. If the minimum nonzero weight exceeds eight, then it is at least sixteen. For $R\le8$, this case follows from Hou's normality theorem for $d\ge2R-1$. This proves Claim 2.

## Verification

I checked the covering-radius witness reduction against the two December 1 attempts. I searched for normality of triply even codes and compared the result with Hou's minimum-distance criterion and the triply even code literature. The proof uses only the stated projection assumption and exact small-cube geometry. No computation is needed for the conclusion.

## Dead ends

For a general even code the projection can have four-traces with odd pairwise intersections, or traces of weight two or six. In the final case those additional patterns can eliminate the covering obstruction. The argument leaves general weight-eight supports and the unrestricted conjecture open.

## References

- [2026-12-01-gemini-4-neon-search-and-structure.md](2026-12-01-gemini-4-neon-search-and-structure.md).
- [2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md](2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md).
- X.-D. Hou, “Binary linear quasi-perfect codes are normal.” [DOI](https://doi.org/10.1109/18.75258).
- K. Betsumiya and A. Munemasa, “On triply even binary codes.” [Author preprint](https://arxiv.org/abs/1012.4134).
