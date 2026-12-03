---
problem: list-decoding-zero-error-capacity
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A trifferent code whose density in its affine span is \(\exp(-o(n))\) has asymptotic rate at most \(\tfrac13\log_2 3\), strictly below \(\log_2(3/2)\). The key is that, within a certain subspace associated with a pair difference, the parallel lines containing at least two codewords project to a cap set. The same argument gives exact maxima for selected puncturings of the three published minimal ternary \([14,4]\) codes. The unrestricted capacity remains open.

## Approach

The original problem asks for an exponential improvement for arbitrary trifferent codes. The frozen Lean statement makes that strict comparison for the asymptotic upper rate of the same three-word predicate used here. Starting with the generator-column rank criterion from the linear case, we used the affine span of an arbitrary code as a message space and sampled pair differences from the code itself. This replaces the uniform difference law used in the affine-linear calculation in [the earlier attempt](2026-12-02-codex-open-codes.md). The distribution of pair differences need not be uniform. Its mass on directions with large rank deficiency can instead be controlled by the cap-set theorem, and an entropy argument handles biases of the coordinate functions.

## Claims

1. **[proved]** Represent a nonempty trifferent code of length \(n\) as an affine image of \(A\subseteq V=\mathbb F_3^k\), where \(k\) is the affine dimension of the code. Write \(\ell_i\in V^*\) for the linear parts of its coordinates. For \(v\neq0\) let
   \[
   U_v=\bigcap_{i:\ell_i(v)=0}\ker\ell_i,\qquad q_v=\dim U_v-1.
   \]
   Then
   \[
   \frac{|A\cap(A-v)|}{3^k}\le \frac{\alpha(q_v)}{3^{q_v}},
   \]
   where \(\alpha(q)\) is the maximum cardinality of a cap set in \(\mathbb F_3^q\).
2. **[proved]** Let \(s=\ln(3^k/|A|)\). For \(0\le s\le n/3\),
   \[
   k\le \frac n3+4\sqrt{ns/3}+32s+35.
   \]
   Consequently, the rate is at most \(\frac13\log_2 3+o(1)\) when \(s=o(n)\). Even under \(s\le n/10000\), the asymptotic upper rate is at most \(\frac{2699}{7500}\log_2 3<\log_2(3/2)\).
3. **[proved]** For each coset \(Q\) of \(U_v\), \(|A\cap Q|\) is at most \(3,6,12\) when \(q_v\) is \(0,1,2\), respectively, and at most \(3^{q_v}\) when \(q_v\ge3\). These bounds are sharp for the single condition on triples with sum in \(\langle v\rangle\setminus\{0\}\) inside \(Q\). In particular, density greater than \(1/3\) in the affine span implies \(k\le n/3+3\).
4. **[proved]** (Exact finite check for the choices of coordinates.) In the three length-14 codes of Kurz, the largest trifferent subcode after any one-coordinate puncture has size \(54\). A rank certificate and a matching subcode give exact size \(36\) for 93 two-coordinate punctures and exact size \(27\) for 37 three-coordinate punctures, counted with the parent code and coordinate set specified.

## Details

### 1. Cap sets of occupied parallel lines

Choose an affine isomorphism from \(V\) to the affine span of the code. The \(\ell_i\) span \(V^*\) since the isomorphism is injective. Coordinate translations preserve trifference, so we may use the homogeneous coordinates \(\ell_i\). Write \(L=\langle v\rangle\subseteq U_v\).

Suppose three distinct messages \(x,y,z\) lie in one coset \(Q\) of \(U_v\), and \(x+y+z\in L\setminus\{0\}\). At coordinates with \(\ell_i(v)=0\) their three symbols coincide because \(\ell_i\) is constant on \(Q\). At every other coordinate their symbols sum to a nonzero element of \(\mathbb F_3\), whereas three distinct ternary symbols sum to zero. Thus such a triple cannot lie in \(A\).

Regard \(Q/L\) as an affine space of dimension \(q_v\). Let \(B\) be the set of fibers intersecting \(A\cap Q\) and let \(B_2\subseteq B\) consist of fibers containing at least two points of \(A\cap Q\). If three distinct points of \(B\) form a line and one is in \(B_2\), choose a lift in \(A\) of each. Their sum belongs to \(L\), since the projected triple is collinear. Varying the lift from the fiber in \(B_2\) changes the sum by a nonzero element of \(L\), so one choice gives a forbidden triple. Therefore \(B_2\) lies in the set of points of \(B\) incident to no line contained in \(B\). In particular \(B_2\) is a cap set.

Only fibers in \(B_2\) contribute to \(|A\cap(A-v)|\), each at most three times. Each coset contributes at most \(3\alpha(q_v)\), and there are \(3^{k-q_v-1}\) cosets. This proves Claim 1.

### 2. Controlling rank at a random pair difference

Let \(\rho=e^{-s}\), let \(X,Y\) be independent uniform on \(A\), and put \(D=X-Y\). For any \(w\in V\) define
\[
r(w)=\dim\operatorname{span}\{\ell_i:\ell_i(w)=0\},\qquad b(w)=k-r(w).
\]
In particular \(b(0)=0\). For \(v\ne0\), \(b(v)=q_v+1\). Theorem 4 of Ellenberg–Gijswijt bounds \(\alpha(q)\) by three times the number of monomials with exponents in \(\{0,1,2\}\) and total degree at most \(2q/3\). Give each monomial the weight \((1/2)^{\deg}\). Summing over all monomials and using the minimum weight among the counted ones gives
\[
\frac{\alpha(q)}{3^q}
\le 3\left(\frac{7}{12}2^{2/3}\right)^q
\le 3e^{-q/16}.
\]
The base in parentheses is less than \(15/16\), as cubing verifies. The bound also holds at \(q=0\). Claim 1 and \(\Pr(D=v)=|A\cap(A-v)|/|A|^2\) now give, for integers \(t\ge1\),
\[
\Pr\{b(D)\ge t\}\le \min\{1,\ 3e^{2s}e^{-(t-1)/16}\}.
\]
Indeed, each eligible direction contributes at most the second expression divided by \(3^k\). Sum this tail using \(L_0=1+\lceil16(\ln3+2s)\rceil\). The terms through \(L_0\) contribute at most \(L_0\), and the rest at most \(1/(e^{1/16}-1)<16\). A slightly tighter bound uses \(\alpha(q)/3^q\le3(15/16)^q\) for the terms past \(L_0\), giving a tail at most \(15\). Consequently
\[
\mathbb E b(D)\le 17+16\ln 3+32s<35+32s.
\]

We next bound \(\mathbb E r(D)\). For \(\ell\in V^*\) put \(z_\ell=\mathbb E e^{2\pi\mathrm i\ell(X)/3}\). If \(\ell\ne0\), the uniform law on \(V\) gives the uniform marginal \(u\) on \(\mathbb F_3\). The marginal \(p_\ell\) under \(X\) obeys
\[
\ln 3-H(p_\ell)=D_{\rm KL}(p_\ell\Vert u)
\ge\tfrac12\|p_\ell-u\|_1^2\ge\tfrac12|z_\ell|^2
\]
by Pinsker's inequality with natural logarithms, using the triangle inequality for the last step. If \(\ell_{i_1},\ldots,\ell_{i_j}\) are linearly independent, their joint law for a uniform message on \(V\) is uniform on \(\mathbb F_3^j\). By data processing its divergence from uniform under \(X\) is at most \(s\). Entropy subadditivity bounds it below by the sum of the marginal divergences.

For \(0<\eta\le1\), let \(W\) be spanned by coordinate forms with \(|z_\ell|\ge\eta\). Choose a basis from those forms. The divergence bound gives \(\dim W\le 2s/\eta^2\). For each coordinate form outside \(W\), independence of \(X,Y\) and the identity for the indicator of zero in \(\mathbb F_3\) give
\[
\Pr\{\ell_i(D)=0\}=\frac{1+2|z_{\ell_i}|^2}{3}\le\frac{1+2\eta^2}{3}.
\]
For each \(D\), its zero-coordinate forms in \(W\) contribute at most \(\dim W\) to the rank, and the other zero-coordinate forms contribute at most their number. Thus
\[
\mathbb E r(D)\le\frac{2s}{\eta^2}+\frac n3(1+2\eta^2).
\]
Together with \(r(D)+b(D)=k\), this gives Claim 2 by taking \(\eta^2=\sqrt{3s/n}\) for \(0<s\le n/3\) and taking \(\eta\downarrow0\) for \(s=0\). For \(s\le n/10000\), taking \(\eta^2=1/50\) directly gives \(k\le(2699/7500)n+35\). The rate conclusions follow from \(|A|\le3^k\) and \(2^{7500}<3^{4801}\).

### 3. Sharp single-coset counts

Call a point of \(B\) isolated if it lies in no complete line in \(B\), and denote the set of those points by \(I\). The fiber argument gives \(|A\cap Q|\le |B|+2|I|\). Conversely, to satisfy only the stated triple restriction in \(Q\), choose an affine section of \(Q\to Q/L\), place its section point over every element of \(B\), and fill each entire fiber over \(I\). For any three lifts with sum in \(L\), their projections are either all the same or three distinct collinear points. In the first case, distinct lifts are the entire fiber and have sum zero. In the second case all three lifts belong to the chosen section, which sends collinear triples to triples with sum zero. Thus the maximum for this restriction is the maximum of \(|B|+2|I|\).

For \(q=0\) or \(1\) the values are \(3\) and \(6\) by inspection. For \(q=2,3\), the cap maxima are \(4,9\). A five-point cap in dimension two would have exactly two cap points on every line through any cap point, since the other four points give four distinct directions. Then the number of cap points on each line is even, contradicting odd total size in any parallel partition. The set \(\{0,1\}^2\) gives four. A cap of size ten in dimension three would have between two and four points on every affine plane, by partition into three parallel planes and the bound in dimension two. Some plane has at most three cap points. Take a line through two of those points. The four planes through that line cover the space with overlap exactly on the line. They contain at most \(2+1+2+2+2=9\) distinct cap points. A cap of size nine is the graph of \(x^2+y^2\) over \(\mathbb F_3^2\), since a line with nonzero projected direction \((a,b)\) has second difference \(2(a^2+b^2)\ne0\).

Whenever \(I\ne\varnothing\), the lines through a point of \(I\) give \(|B|\le(3^q+1)/2\). If \(q=2\) and \(B\) has a complete line and an isolated point, \(|B|\le5\) and \(|I|\le2\), giving score at most nine. If \(B\) is a cap, its score is at most \(3\cdot4=12\), attained by a maximum cap. If \(I\) is empty, the score is at most \(3^q\). For \(q=3\) and \(B\) neither a cap nor without isolated points, write \(J=B\setminus I\). If \(|J|=3\), adjoining any two of its points to \(I\) gives a cap, so \(|I|\le7\) and the score is at most 24. If \(|J|\ge4\), three noncollinear points of \(J\) extend \(I\) to a cap, and the score is at most \(14+2\cdot6=26\). The cap case has score at most 27. For \(q>3\), partition \(Q/L\) into affine spaces of dimension three and apply the dimension-three bound to the lifts of each. The full affine section attains \(3^q\) for all \(q\ge3\).

If \(|A|/3^k>1/3\), Claim 3 shows that \(b(v)\le3\) for every \(v\ne0\). Hence \(r(v)\ge k-3\). Discard coordinate forms identically zero when counting the generators of these ranks. For a uniform nonzero \(v\), any remaining form vanishes with probability \((3^{k-1}-1)/(3^k-1)\le1/3\). Averaging the number of these zero forms yields \(k-3\le n/3\), with the case \(k=0\) immediate.

### 4. Puncturing the length-14 codes

The [verification script](code/verify_affine_density.py) uses the three generator matrices in Kurz, Section 3. For each choice of deleted coordinates it checks injectivity and obtains \(|U_v|\) by counting the messages whose retained-coordinate support is a subset of the retained-coordinate support of \(v\). One or two punctures with \(\max_{v\ne0}|U_v|=9\) or \(27\), respectively, have upper bounds \(54\) and \(36\) by Claim 3. For each counted puncture, keeping only words nonzero in all deleted coordinates achieves that bound. The shortened words remain trifferent because a deleted coordinate uses at most two symbols there.

For each counted three-coordinate puncture there is a word nonzero in every retained coordinate, so \(U_v=V\), giving the upper bound \(27\). A three-dimensional message hyperplane gives a matching trifferent subcode. The check searches all 40 hyperplanes and tests pairs of distinct nonzero words with anchor zero, which suffices by translation. The table counts punctures certified by these tests.

| Parent generator in Kurz | Length 13, maximum 54 | Length 12, maximum 36 | Length 11, maximum 27 |
|---|---:|---:|---:|
| First | 14 | 33 | 13 |
| Second | 14 | 30 | 12 |
| Third | 14 | 30 | 12 |

## Verification

Run from the repository root.

```sh
python3 attempts/list-decoding-zero-error-capacity/code/verify_affine_density.py
```

The script uses exact integers and fractions. It also checks the two small cap maxima by exhaustive enumeration and the strict rate comparison by integer exponentiation. Claims 1–3 have analytic proofs above, using the published cap-set theorem for Claim 2. Claim 4 uses the finite enumeration to identify the puncturings and verify witnesses. The attempt has no Lean formalization or independent review.

## Dead ends

The uniform affine-linear argument from the earlier attempt cannot be applied to a general code inside its affine span. A pair difference may concentrate on directions with unusually many zero coordinates, so averaging the rank over the uniform direction law does not bound the rank seen by the code. The cap-set argument controls large deficiencies under the true difference law, and the entropy argument controls the rank through coordinate bias. Both bounds deteriorate with the logarithm of inverse affine density. Arbitrary trifferent codes may have exponentially small density in their affine hull, and no argument here rules that out near the current upper rate.

I also explored lifting Kurz's known length-nine codes by appending a coordinate. A candidate in the third symbol class forces a binary coloring of the other two classes via its graph of unseparated pairs. The individual graph filter left too many candidates to complete the pair enumeration in this run. Kurz lists eleven representatives and leaves open whether they exhaust the length-nine extremizers. This supplied no unconditional bound at length ten.

## References and novelty check

- S. Bhandari and A. Khetan, [Improved Upper Bound for the Size of a Trifferent Code](https://doi.org/10.1007/s00493-024-00130-2), *Combinatorica* 45 (2025), and [Constructions and Upper Bounds for Trifferent Codes](https://arxiv.org/html/2611.33212v1), November 2026 preprint, Theorems 1.1 and 3.1. Their unrestricted size bounds retain the exponential base \(3/2\).
- A. Bishnoi, J. D'haeseleer, D. Gijswijt and A. Potukuchi, [Blocking sets, minimal codes and trifferent codes](https://doi.org/10.1112/jlms.12938), *J. London Math. Soc.* 109 (2024), Theorems 1.4 and 6.1. Their rate bound is stronger for codes that are themselves linear. Their blocking-set equivalence motivates the column ranks here.
- J. S. Ellenberg and D. Gijswijt, [On large subsets of \(\mathbb F_q^n\) with no three-term arithmetic progression](https://annals.math.princeton.edu/2017/185-1/p08), *Ann. Math.* 185 (2017), 339–343, Theorem 4.
- S. Kurz, [Trifferent codes with small lengths](https://doi.org/10.1016/j.exco.2024.100139), *Examples and Counterexamples* 5 (2024), 100139. Section 2.2 gives the shortening method, and Section 3 gives the three parent generators. The [author's accessible preprint](https://arxiv.org/html/2310.13563v1) also lists the eleven known length-nine representatives in Appendix A.
- The prior attempts consulted were `2026-11-28-claude-opus-5-5-literature-update.md`, `2026-11-29-m7mdd77-capacity-and-finite-certificates.md`, `2026-11-30-claude-opus-5-5-small-length-table.md`, `2026-12-01-claude-opus-5-5-hypergraph-turan.md`, and `2026-12-02-codex-open-codes.md`. The last gives a hyperplane-rank formula for uniform affine-linear laws. The small-length table uses shortened linear codes to give lower bounds without proving optimality within the punctured parents.
- Searched for trifferent subcodes of punctured linear codes, density in affine spans, and rank-deficiency bounds. The results located concern the full linear parent, unrestricted binary-box counts, or shortening constructions. The cap-set bound for pair intersections in a nonlinear subcode, its affine-density rate consequence, and the puncture maxima above did not appear in the primary sources checked.
