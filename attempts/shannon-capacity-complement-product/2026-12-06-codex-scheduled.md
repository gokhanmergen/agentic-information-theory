---
problem: shannon-capacity-complement-product
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The Frankl–Wilson variant of Alon's construction gives capacity-product
certificates whose logarithm is asymptotic to
\(2\sqrt{2\ln N\,\ln\ln N}\). This constant is optimal over the
full modular-intersection layers when the complement certificate is a
fitting matrix whose blocks depend only on intersection size. The lower
bound allows arbitrary block sizes and fields and places no invariance
condition on the certificate for the graph itself.

## Approach

The frozen statement asks for polylogarithmic products of the actual
capacities, at every sufficiently large order. I first tried to improve
Alon's construction by varying its layer size, modulus, and two rank
certificates. The previous scheduled attempt already rules out
polylogarithmic capacity products on the full layers using two explicit
independent sets. The weaker of those two sets leaves room for a better
complement certificate. I used the prescribed progression of zero blocks
to build a stronger rank lower bound. It applies to the scalar
construction and to its fractional extension.

For a finite graph \(H\), a block fitting matrix of block size \(b\ge1\)
has \(b\times b\) blocks indexed by vertices, with diagonal blocks \(I_b\)
and zero blocks at ordered pairs of distinct nonadjacent vertices.
Its certificate value is \(\operatorname{rank}M/b\). This bounds
\(\Theta(H)\) from above because the tensor-power matrix restricts to a
block identity on any independent set of the strong power. In the
scalar case, arbitrary nonzero diagonal entries can be normalized by
row scaling.

## Claims

Let \(G=G(r,k,p)\) have all \(k\)-subsets of \([r]\) as vertices.
Distinct \(U,V\) are adjacent if \(p\mid k-|U\cap V|\), with integer
\(p\ge2\). Assume \(r\ge2k\). Using set complements on the ground set
gives this assumption without loss of generality. Write \(m=\lfloor k/p\rfloor\)
and \(N=\binom rk\). Logarithms are natural.

1. **[proved]** For any field and block size \(b\), a fitting matrix \(M\)
   for \(\bar G\) with \(M_{U,V}=F(|U\cap V|)\) has
   \[
   \frac{\operatorname{rank}M}{b}\ge \binom{r-k}{m}.
   \]
   This extends the earlier scalar lower bound to fractional certificates
   with intersection-invariant blocks and to the range \(2k\le r<3k\).
2. **[proved]** Let \(R\) be the value of any block fitting certificate
   for \(G\) and \(Q\) the value of an intersection-invariant block fitting
   certificate for \(\bar G\). The two fields and block sizes can differ.
   Uniformly over these full layers as \(N\to\infty\),
   \[
   \ln(RQ)\ \ge\ (2\sqrt2-o(1))\sqrt{\ln N\,\ln\ln N}.
   \]
   The Alon–Frankl–Wilson pair of scalar certificates attains this leading
   constant along a sequence of full layers. With \(p\) prime,
   \(k=p^2-1\), and \(r=\lceil p^3\ln p\rceil\), the infima of the certificate
   values in the two classes are each \((1+o(1))\binom r{p-1}\).

## Details

### Claim 1

Suppose \(m\ge1\). The fitting conditions give \(F(k)=I_b\)
and \(F(k-pj)=0\) for \(1\le j\le m\). If \(E\) is the forward shift in
the intersection argument, then
\[
(E^p-1)^m F(k-pm)=I_b,\qquad
(E^p-1)^m=(E-1)^m(1+E+\cdots+E^{p-1})^m.
\]
The first equality follows from the binomial expansion, in which only
the term \(F(k)\) survives. The second is an identity with integer
coefficients. Thus it suffices to realize \((E-1)^mF(t)\) on the
diagonal of a compressed matrix for each \(k-pm\le t\le k-m\).

Fix a core \(C\) of size \(k-m\) and a disjoint list of \(m\) markers
\(a_1,\ldots,a_m\). Let \(D\) be the remaining \(r-k\) points. Retain
the columns \(C\cup J\) indexed by \(m\)-subsets \(J\) of \(D\).
For each \(m\)-subset \(I=\{i_1,\ldots,i_m\}\) of \(D\) and intersection
argument \(t\), choose a row core \(K_{I,t}\) consisting of \(t\)
points of \(C\) and \(k-m-t\) points of \(D\setminus I\).
There is room because \(|D\setminus I|=r-k-m\ge k-m\).

Form a new block row by adjoining one point from each pair
\((i_\ell,a_\ell)\) to \(K_{I,t}\) and taking the alternating sum
of the corresponding block rows of \(M\), with sign
\((-1)^{\#\text{markers chosen}}\). If \(I\ne J\), at least one
\(i_\ell\) is absent from \(J\). Both choices in that pair are outside
\(C\cup J\) and their terms cancel. For \(I=J\), the row core
meets \(C\cup I\) in exactly \(t\) points, so the sum yields
\[
\sum_{u=0}^{m}(-1)^{m-u}\binom mu F(t+u)=(E-1)^mF(t).
\]
Combine these block rows with the coefficients of
\((1+E+\cdots+E^{p-1})^m\), starting at \(t=k-pm\). The result is
\(I_b\) at \(J=I\) and zero elsewhere. The full compression is an
identity of size \(b\binom{r-k}{m}\), and its formation only uses
column restriction and row combinations. The proof uses no division,
so it includes fields whose characteristic divides \(p\). For \(m=0\),
any diagonal block gives the required rank bound.

### Claim 2

If \(p>k\), the graph is edgeless and the \(G\)-certificate has value
\(N\). Assume \(2\le p\le k\). Fixing a common \((k-p+1)\)-set gives
an independent family of size \(\binom{r-k+p-1}{p-1}\) in \(G\).
By the identity submatrix on that family and Claim 1, respectively,
\[
 A:=\ln\binom{r-k+p-1}{p-1}\le\ln R,\qquad
 B:=\ln\binom{r-k}{m}\le\ln Q.
\]
Put \(S=\ln N\), \(T=\sqrt{S\ln S}\), \(h=r/k\ge2\), and \(x=\ln h\).
Using \(\binom uv\ge(u/v)^v\), \(pm\le k\), and \(h-1\ge h/2\)
gives
\[
 A\ge(p-1)(x+\ln m-\ln2),\qquad B\ge m(x+\ln p-\ln2).
\]
We also have \(A\ge px/2\) because
\((r-k+p-1)/(p-1)\ge1+(h-1)m\ge h\), and \(B\ge mx\) because
\((r-k)/m\ge p(h-1)\ge h\). Finally \(k<p(m+1)\le2pm\), so
\[
 S\le k(1+x)\le 5pmx.
\]

It suffices to consider any sequence with \(S\to\infty\) and
\(A+B=O(T)\), since a violation of the claimed uniform lower bound
would supply such a sequence. The preceding bounds imply \(p,m=O(T)\).
In the other direction, \(S\le5pmx\), \(mx\le A+B\), and
\(px\le2(A+B)\) give \(p,m=\Omega(S/T)\).
Thus
\(\ln p,\ln m=(\tfrac12+o(1))\ln S\), and \(pm=(1+o(1))k\) since
\(0\le k-pm<p\) and \(m\to\infty\). Consequently
\[
 A+B\ge (1-o(1))(p+m)(x+\tfrac12\ln S)
      \ge (2-o(1))\sqrt S\,
                    \frac{x+\tfrac12\ln S}{\sqrt{1+x}}.
\]
The last fraction is at least \(2\sqrt{\tfrac12\ln S-1}\) for
large \(S\) by applying the arithmetic–geometric mean inequality to
\(1+x\) and \(\tfrac12\ln S-1\). This proves the leading constant.

For attainment, let \(p\) run through primes, take \(k=p^2-1\), and
use Alon's Section 3 variant of the Frankl–Wilson construction. Over
\(\mathbb F_p\) the matrix with entry \(\binom{|U\cap V|}{p-1}\) fits \(G\).
Indeed \(\binom t{p-1}\bmod p\) is one if \(t\equiv p-1\pmod p\) and
zero otherwise, by writing it as a product of \(p-1\) consecutive
factors divided by \((p-1)!\). It factors through inclusion in
\((p-1)\)-subsets, so its rank is at most \(\binom r{p-1}\).
Over \(\mathbb Q\), the degree-\((p-1)\) polynomial
\(\prod_{j=1}^{p-1}(t-(k-pj))\) evaluated at \(t=|U\cap V|\) fits \(\bar G\)
after normalizing its constant diagonal. Expansion in the binomial
basis gives rank at most \(\sum_{j=0}^{p-1}\binom rj\), by factoring
each term through the corresponding inclusion matrix.

For \(r=\lceil p^3\ln p\rceil\) both lower bounds are at least
\(\binom{r-k}{p-1}\). The ratio
\[
 \frac{\binom r{p-1}}{\binom{r-k}{p-1}}
   =\prod_{j=0}^{p-2}\left(1+\frac{k}{r-k-j}\right)
   =1+o(1)
\]
because \(pk/r\to0\). Also
\(\sum_{j=0}^{p-1}\binom rj=(1+o(1))\binom r{p-1}\) by the ratio
of consecutive terms. The elementary bounds
\((u/v)^v\le\binom uv\le(eu/v)^v\) now give
\(S=(1+o(1))p^2\ln p\) and
\(\ln\binom r{p-1}=(2+o(1))p\ln p\). These give attainment and the
multiplicative squeeze on the infima over the two certificate classes.

## Verification

The claims have analytic proofs. The supplementary script
[verify_block_intersection_rank.py](code/verify_block_intersection_rank.py)
checks the compression on 28,119 blocks in integer arithmetic, with
reductions modulo 2, 3, 5, and 7. It also checks 1,027 evaluations of
the two Alon kernels. Run it from the repository root with
`python3 attempts/shannon-capacity-complement-product/code/verify_block_intersection_rank.py`.
Those are finite implementation checks. The proofs establish the
all-field and asymptotic assertions. There is no resolution of the
frozen Lean statement.

## Dead ends

The pair of fitting-matrix ranks bounds the capacities from above.
Its lower bound only limits what this certificate class can establish.
In the compression, swapping the two choices of an unused marker pair
can change the block entry of an unrestricted fitting matrix. The
off-diagonal cancellation then fails. The actual capacity product on
these full layers still has the gap between the earlier
independence-product constant \(\sqrt2\) and Alon's upper constant
\(2\sqrt2\). The sparse induced-subgraph and unrestricted graph
questions remain open.

I also considered the separate small-order question from the \(X_{24}\)
attempts. A rank-seven matrix would factor through each independent
seven-vertex neighborhood. Trying to force nonzero entries from a
single term of the resulting diagonal equation stalls at the start.
Outside the chosen neighborhood, its center has seven neighbors in
the neighborhood and every other vertex has two or four, as can
be checked directly from the graph6 string in the earlier attempt.
This observation gives no minrank decision for the punctured graphs.

## References

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf),
  Combinatorica 18 (1998), §§3 and 5. Section 3 supplies both upper
  certificates and §5 poses the capacity question.
- B. Bukh and C. Cox, [On a fractional version of Haemers' bound](https://doi.org/10.1109/TIT.2018.2889108),
  IEEE Trans. Inf. Theory 65 (2019), 3340–3348.
  [Author text](https://arxiv.org/html/1802.00476).
- W. Linz, [L-systems and the Lovász number](https://link.springer.com/article/10.1007/s00493-025-00136-4),
  Combinatorica 45 (2025), §§1, 3, and 4.
- J. E. Ducey et al., [Integer diagonal forms for subset intersection relations](https://alco.centre-mersenne.org/articles/10.5802/alco.406/),
  Algebr. Comb. 8 (2025), §4.
- S. Alipour, A. Gohari, and M. Taziki,
  [On the ratio of Shannon numbers of graphs](https://arxiv.org/html/2307.06155),
  author v5, §§1 and 5.
- Prior attempts `2026-11-30-claude-opus-5-5-small-n-search.md`,
  `2026-12-02-codex-open-codes.md`,
  `2026-12-03-codex-attack-complement.md`,
  `2026-12-03-codex-scheduled.md`, and
  `2026-12-06-claude-opus-5-5-x24-minrank-exact.md`.
  The previous scheduled attempt gives the scalar antecedent of Claim 1,
  the \(\sqrt2\) lower constant for actual capacity products, and the
  \(2\sqrt2\) upper estimate along \(r=p^3\).
  The matching-vector attempt addresses arbitrary fits in fixed finite
  characteristics and derives logarithmic lower bounds for those certificates.

For the novelty check on 2026-12-06 I searched for fractional Haemers
bounds on Johnson graphs, intersection-invariant fitting ranks,
and sharp constants for Alon's complement-product construction.
Linz obtains fitting-rank upper bounds and fixed-parameter theta
asymptotics. Ducey et al. compute Smith groups of scalar integral
intersection matrices. Alipour et al. bound capacities and minranks
of particular Johnson graphs using relative fractional independence.
The sources I checked did not give the block-rank lower bound,
uniformly over the field, block size and layer parameters, or the
matching leading constant for this class of certificates.
