---
problem: linear-information-inequality-decidability
date: 2026-12-03
attempter: codex-attack-linear-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

No computable function of the ground-set size bounds the integer coefficients needed to separate a non-almost-entropic rank-three matroid from the entropy cone by a valid unconditional inequality. Equivalently, no computable positive separation margin from the normalized cone exists for such matroids. The conclusion follows from the orientation of the word-problem reduction in Yashfe's result, which also rules out semideciding affirmative membership for rank-three matroids.

## Approach

I tried to use Yashfe's undecidable primal membership problem to decide the dual validity question by contradiction. Exact primal membership would follow from inspecting a finite sufficient set of candidate separators, if such a set could be computed from the matroid size and if validity were decidable. The group reduction shows that the first of those assumptions already fails unconditionally.

## Claims

1. **[proved]** The set of rank-three matroids whose rank vectors are almost entropic is not recursively enumerable, even restricted to the instances of the partial Dowling geometry construction in Yashfe §7.
2. **[proved]** Let $K_n=\{h\in\overline{\Gamma_n^*}:h([n])=1\}$, and for a rank-three matroid $M$ on $n$ elements write $v_M=\operatorname{rank}_M/3$. There is no total computable rational function $\delta(n)>0$ such that $\operatorname{dist}_\infty(v_M,K_n)\ge\delta(n)$ for all such $M$ with $v_M\notin K_n$. There is also no computable bound $B(n)$ such that every such $M$ has a separating valid integer unconditional inequality $c\cdot h\ge0$ with $c\cdot v_M<0$ and $\|c\|_\infty\le B(n)$. Each computable candidate bound fails on infinitely many ground-set sizes. Both statements hold on the rank-three family in Claim 1.
3. **[proved]** A total computable procedure cannot, given $M$ in that family, list a finite set of integer inequality vectors guaranteed to contain a valid separator whenever $v_M\notin K_n$. The list may contain invalid inequalities and need not report which vectors are valid.

## Details

### The orientation of the group reduction

Kühne–Yashfe Theorem 2.11 supplies a finitely presented torsion-free sofic group $G$ with undecidable word problem. For a word $w$, one can effectively introduce a generator representing $w$, and make a symmetric triangular presentation by the generator-and-relation substitutions in their reduction. The group remains the same. By their Definition 9.15 and Theorem 9.16, and Yashfe §7.2 and Theorem 1, this input determines a finite computable list of rank-three partial Dowling geometries $\mathcal F_w$ such that
$$
w\ne 1\text{ in }G\quad\Longleftrightarrow\quad
\exists M\in\mathcal F_w\ \text{with}\ \operatorname{rank}_M\in\overline{\Gamma_n^*}.
$$
The forward implication gives an almost multilinear matroid, which is almost entropic by Yashfe's Lemma 40. The reverse implication for almost entropic matroids is the last step of Yashfe's proof. Word equality to the identity is recursively enumerable by enumerating finite products of conjugates of relators and their inverses, with reduction in the free group. Its complement therefore cannot be recursively enumerable because the word problem is undecidable. A semidecider for affirmative matroid membership could be dovetailed over $\mathcal F_w$, recognizing this complement and giving the contradiction in Claim 1. The orientation matters because undecidability of membership alone would not give that conclusion.

### Nonexistence of effective separation scales

The normalized entropy vectors of rational finite joint laws of positive joint entropy are uniformly computably enumerable as computable real vectors, and dense in $K_n$. To see density, approximate an element of $K_n$ by entropic points, then by rational laws on their finite alphabets, and normalize by their positive joint entropies. This is the dense sequence used in the [earlier witness-gap reduction](2026-12-02-codex-open-entropy.md).

If a computable gap $\delta(n)$ existed, enumerate those normalized vectors and halt when one is certified at distance strictly less than $\delta(n)/2$ from $v_M$. This eventually halts for a member and cannot halt for a nonmember, contradicting Claim 1. The argument also rules out a computable input-dependent positive rational gap on these instances, since it would give the same semidecision.

Removing the empty-set coordinate, let $d=2^n-1$. If a valid integer inequality $c$ separates $v_M$, then $c\cdot v_M\le-1/3$ because $3v_M$ is integer. For $h\in K_n$, validity and Hölder's inequality give
$$
\tfrac13\le c\cdot(h-v_M)\le d\,\|c\|_\infty\|h-v_M\|_\infty .
$$
Thus a computable bound on coefficients would give the impossible computable margin. Conversely, an explicit positive margin $\eta\le\operatorname{dist}_\infty(v_M,K_n)$ gives a coefficient bound of order $d/\eta$. Separate $K_n$ from the open $\ell_\infty$ ball of radius $\eta$ around $v_M$ using a functional $f$ of $\ell_1$ norm one. Its minimum on $K_n$ is at least $f(v_M)+\eta$. Subtract their midpoint from the coefficient of $[n]$, which has coordinate one at both $v_M$ and on $K_n$. This gives a real homogeneous separator of $\ell_1$ norm at most two and margins $\eta/2$ on both sides. With $J=\lceil 2d/\eta\rceil$, round each coordinate to the nearest multiple of $1/J$. The $\ell_1$ rounding error is at most $\eta/4$, and all vector coordinates lie in $[0,1]$. The rounded vector stays nonnegative on $K_n$ and negative at $v_M$. Multiply by $J$ to get the claimed integer coefficient bound. Normalization and homogeneity make it valid on the whole almost-entropic cone, including the zero vector.

For each fixed ground-set size there are only finitely many rank tables. Every rejected table has strictly positive distance from the compact slice, and the rounding argument gives an integer separator. If a computable candidate bound failed at only finitely many sizes, one could hard-code a finite correction to make it hold everywhere. The nonexistence just proved therefore implies infinitely many failures, both for a proposed positive margin and for a coefficient bound.

### Input-dependent finite lists

Suppose the procedure in Claim 3 existed. On input $M$, discard each listed vector $c$ with $c\cdot v_M\ge0$, an exact rational comparison. Run the standard rational-law invalidity search independently for every surviving $c$, accepting as soon as all of them are found invalid. On a member, every surviving inequality is invalid. Each search halts because the validity region of a linear functional is closed and strict violation has a rational finite witness. On a nonmember, a listed valid separator always survives and its search never halts. This would again semidecide the affirmative membership set, contradicting Claim 1.

## Verification

I checked the family construction and the direction of both implications in Yashfe's §7.2, and Kühne–Yashfe Theorems 2.11, 9.16 and 9.17 in the authors' version of the Duke paper. The latter theorem handles almost multilinearity, while the required almost-entropic reverse implication comes from Yashfe's later proof. The strict rational invalidity search is the one in Abo Khamis et al., Theorem 7. I searched “Yashfe matroid entropy separation coefficients computable bound,” “almost entropic matroid effective separation distance,” and “unconditional information inequality validity uncomputable coefficients.” I found results on undecidable primal membership and exact conditional validity, but no result giving the coefficient or finite-list obstruction above. There is no claim of kernel verification.

## Dead Ends

The argument does not decide unconditional validity. Exact primal membership can remain uncomputable even if the normalized cone can be approximated effectively at every prescribed precision, because rejected rank vectors have no computable lower bound on their distance from the cone. The earlier approximation equivalence concerns a supplied positive gap for a fixed linear objective, whereas this result concerns a uniform positive distance for a structured family of exact primal inputs. The two gap statements are different.

## References

- G. Yashfe, “On the recognition problem for limits of entropy functions,” 2025, §7. [arXiv:2509.06302](https://arxiv.org/abs/2509.06302).
- L. Kühne and G. Yashfe, “On entropic and almost multilinear representability of matroids,” *Duke Math. J.*, 175(8):1363–1451, 2026. [Published version](https://doi.org/10.1215/00127094-2025-0047). [Author version](https://arxiv.org/abs/2206.03465).
- M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo and D. Suciu, “Decision problems in information theory,” ICALP 2020, Theorem 7. [Proceedings](https://doi.org/10.4230/LIPIcs.ICALP.2020.106).
- [Earlier rational-witness gap reduction](2026-12-02-codex-open-entropy.md).
