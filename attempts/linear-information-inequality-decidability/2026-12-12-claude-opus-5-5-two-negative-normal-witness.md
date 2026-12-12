---
problem: linear-information-inequality-decidability
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt continues the negative-coefficient count $\nu(c)$ of
`2026-12-08-claude-opus-5-5-negative-term-threshold.md`. That file proved two things:
- $\nu\le1$ forces Shannon-type;
- $\nu=2$ forces Shannon-type when $|T_1\setminus T_2|\le1$.

It conjectured, as its heuristic Claim 5, that every valid inequality with $\nu=2$ is
Shannon-type. Its proof route needs a **normal-witness lemma**: for disjoint $B,C$, every
polymatroid $h$ on $B\sqcup C$ should have a normal polymatroid $g\le h$ with $g(B)=h(B)$ and
$g(C)=h(C)$. Results here:

- The lemma holds for $(|B|,|C|)=(2,2)$ (computer-assisted proof). For $(2,3)$ each of the
  3323 listed facets is certified exactly, but the completeness of the floating-point facet
  enumeration is only cross-checked, not certified.
- Consequence: every valid inequality with $\nu=2$ whose negative sets satisfy
  $|T_1\triangle T_2|\le5$ is Shannon-type, for any $n$. This is proved for $\le4$; the case
  $=5$ carries the caveat above. It is valid iff it holds on the $O(n^2)$
  vectors "one fair bit shared by at most two variables". In particular $k^*(5)\ge3$, under the same caveat.
- The lemma is **false** for $(3,3)$, and so is the route itself. The inequality
  $$h(014)+h(245)+h(123)+h(035)-h(012)-2h(345)\ge0$$
  is nonnegative on every normal polymatroid, but it equals $-1$ on the GF(2) entropy vector of
  $M(K_4)$. This is an exact integer check.

So the 2-negative conjecture, if true, needs non-normal (e.g. linear) witnesses from $n=6$ on.
The main problem stays open.

## Approach

The direct undecidability route is blocked by the polarity obstruction recorded in the 12-06
gemini file and in the 12-08 file (Dead end 1 there): all known reductions land in strict
validity. Following research priority 2, I took the most concrete open thread in the folder,
Claim 5 of the 12-08 file, which would extend the uniform decidable fragment of IIP. Its
evidence came from random extreme rays, and that file's Dead end 3 warns that such rays
under-sample hard cases. I therefore replaced sampling by an exact dual formulation:
- the lemma for $(B,C)$ holds iff every facet of an explicit finitely generated cone is
  Shannon-type;
- that cone can be enumerated for small $|B|+|C|$.

## Claims

Notation: $r_U(S)=\mathbf 1[S\cap U\ne\emptyset]$; normal polymatroids are the cone
$\mathcal N=\operatorname{cone}\{r_U\}$, all of which are almost entropic. $V=B\sqcup C$.

1. **[proved]** (Dual form of the lemma.) For disjoint nonempty $B,C$ the following are
   equivalent:
   - (a) the normal-witness lemma holds on $V$;
   - (b) $\Gamma_V\subseteq K_{B,C}:=\mathcal N+\operatorname{cone}\{e_S:S\notin\{B,C\}\}$;
   - (c) every facet normal of the polyhedral cone $K_{B,C}$ is a Shannon-type inequality;
   - (d) every $c$ with negative support in $\{B,C\}$ that is nonnegative on $\mathcal N$ is
     Shannon-type.

   The set of $h$ satisfying the lemma is a convex cone.
2. **[proved]** (Two-element reduction of normal validity.) Let $c=a-xe_{T_1}-ye_{T_2}$ on $[n]$
   with $a\ge0$ and $x,y>0$. Then $c\ge0$ on $\mathcal N$ iff $c\cdot r_U\ge0$ for every $U$ with
   $|U|\le2$. This is $n+\binom n2$ explicit linear conditions.
3. **[proved, computer-assisted] for $(2,2)$; [sketch] for $(2,3)$.** The normal-witness lemma
   holds for $(|B|,|C|)=(2,2)$ and $(2,3)$.
   - $K_{B,C}$ has 82 facets for $(2,2)$ and 3323 for $(2,3)$.
   - Each listed facet was checked exactly: valid on all generators, tight on a set of rank
     $d-1$, and equal to a nonnegative rational combination of elemental Shannon inequalities.
   - The list comes from cddlib's floating-point double description.
   - For $(2,2)$, completeness is cross-checked by a round trip: re-enumerating the rays of the
     rationalised H-cone returns only generators of $K_{B,C}$ (21/21).
   - For $(2,3)$ the round trip did not finish in about 10 minutes. Completeness is supported
     only by an independent HiGHS check: 2000 random vertices of the H-cone slice all lie in
     $K_{B,C}$. Hence the label [sketch]: every listed facet is certified, but completeness of
     the list is not certified exactly.
4. **[proved] for $|T_1\triangle T_2|\le4$; [sketch] for $|T_1\triangle T_2|=5$, as in Claim 3.** (Uniform decidable fragment.) For every $n$, let $c$ have exactly
   two negative coefficients, on $T_1,T_2$, with $\min(|T_1\setminus T_2|,|T_2\setminus T_1|)\le1$
   or $|T_1\triangle T_2|\le5$. Then $c$ is valid on $\overline{\Gamma^*_n}$ iff it is
   Shannon-type, iff $c\cdot r_U\ge0$ for all $|U|\le2$. Hence:
   - every valid 5-variable inequality with $\nu=2$ is Shannon-type;
   - with the 12-08 file, $3\le k^*(5)\le5$;
   - Claim 3 of the 12-08 file gave $k^*(4)=5$. The present route also gives the $\nu=2$ part
     of the $n=4$ case without Matúš–Studený or the Hammer et al. result.
5. **[proved]** (The normal route fails at $(3,3)$.) Let
   $$c_{K_4}(h)=h(014)+h(245)+h(123)+h(035)-h(012)-2h(345).$$
   - $\min_U c_{K_4}\cdot r_U=0$.
   - At the entropy vector of $X_i=\langle v_i,Z\rangle$, with $Z$ uniform on
     $\mathbb F_2^3$ and $v=(100,010,001,011,110,111)$, the value is $2+2+2+2-3-6=-1$. This is the
     rank function of $M(K_4)$, the complete quadrilateral whose four lines are
     $014,245,123,035$.

   So the lemma fails for $(|B|,|C|)=(3,3)$, and for every larger pair by adding loops. The
   "$|U|\le2$ test" is not a decision procedure for $\nu=2$ in general: here it accepts an invalid
   inequality. The 7-variable version
   $h(014)+h(245)+h(0126)+h(1236)+h(0356)-2h(012)-2h(3456)$, found first by the search, behaves
   the same way (value $-1$ with $X_6$ constant).
6. **[heuristic]** $(2,q)$ case:
   - The normal-witness lemma holds for $(2,4)$: 929 distinct sampled vertices of the dual
     covering polyhedron at $n=6$ were all Shannon.
   - With linear witnesses added (normal plus 3147 random GF(2)$^3$, GF(2)$^4$ and GF(3)$^3$
     rank vectors), 695 sampled dual vertices for $(3,3)$ were all Shannon.

   This is consistent with the 12-08 file's Claim 5, that every valid $\nu=2$ inequality is
   Shannon-type, holding by **linear** rather than normal witnesses.
7. **[conjectural]** The normal-witness lemma holds for all $(2,q)$. Then every $\nu=2$
   inequality with $\min(|T_1\setminus T_2|,|T_2\setminus T_1|)\le2$ would be decided by the
   $|U|\le2$ test.

## Details

### Claim 1
- (a)⇔(b): $h\in K_{B,C}$ iff $h=g+\sum_{S\notin\{B,C\}}t_Se_S$ with $g\in\mathcal N$ and
  $t\ge0$. Equivalently $g\le h$ off $\{B,C\}$ and $g=h$ on $\{B,C\}$, which is the lemma. Sums
  of witnesses are witnesses, which gives convexity.
- (b)⇔(c): this is cone duality, $\Gamma_V\subseteq K\iff K^*\subseteq\Gamma_V^*$. $K^*$ is
  generated by the facet normals of $K$, and $\Gamma_V^*$ is the Shannon cone.
- (c)⇔(d): $K^*$ is exactly the set of $c$ that are nonnegative on $\mathcal N$ with
  $c_S\ge0$ off $\{B,C\}$.

**How the lemma is used** (as in the 12-08 file, Claim 2):
1. Contract $A_0=T_1\cap T_2$ and add the chain-modular part on $A_0$.
2. Restrict to $B\cup C$; elements outside are handled by monotonicity.
3. Then $c\cdot h\ge c\cdot g=\sum_U\lambda_U\,c\cdot r_U\ge0$.

So the lemma for $(|B|,|C|)$ settles every $\nu=2$ pattern with those difference sizes, for
every $n$.

### Claim 2
Write $\alpha_U=\sum_{S\cap U\neq\emptyset}a_S$; it is monotone in $U$. Then
$$c\cdot r_U=\alpha_U-x\,\mathbf 1[U\cap T_1\ne\emptyset]-y\,\mathbf 1[U\cap T_2\ne\emptyset].$$
- If $U$ meets both $T_i$, it contains either an element of $T_1\cap T_2$ or a pair
  $\{b,c\}$ with $b\in T_1\setminus T_2$ and $c\in T_2\setminus T_1$. That subset $U'$ has the
  same negative part and $\alpha_{U'}\le\alpha_U$.
- If $U$ meets one $T_i$, take a singleton in it.
- If $U$ meets neither, $c\cdot r_U\ge0$ trivially.

### Claim 3
Scripts are in `code/two_negative_lemma/` (`run.sh` lists the exact commands).
- `facets.py n p` enumerates the H-representation of $K_{B,C}$ with $B=\{0..p-1\}$ and
  $C=\{p..n-1\}$.
- `checkfacets.py` integerises every facet and checks the following in exact arithmetic
  (`Fraction`, `sympy`):
  - nonnegativity on all $2(2^n-1)-2$ generators;
  - the tight generators have rank $2^n-2$;
  - an LP over the elemental inequalities gives a support, and on it an exact nonnegative
    solution of $c=\sum_e\mu_e s_e$ is found. Either rationalised LP weights verified as an
    exact identity, or a basic solution by Gauss–Jordan elimination.

Results:
- $(2,2)$: 82 facets, 0 bad, 0 non-Shannon.
- $(2,3)$: 3323 facets, 0 bad, 0 non-Shannon (about 30 s).

`roundtrip.py` re-enumerates the extreme rays of the cone cut out by the integerised facets.
- $(2,2)$: 21 rays, all generators of $K_{B,C}$, so the H-cone equals $K_{B,C}$.
- $(2,3)$: see Verification.

Nontrivial $(2,2)$ facets include
$$-2h(b_1b_2)+h(b_1c_1)+h(b_2c_1)+h(b_1c_2)+h(b_2c_2)-h(c_1c_2)\ge0.$$
It is Shannon-type: apply submodularity within the star of each $c_j$, which gives
$h(c_j)+h(Bc_j)$, then use $h(Bc_j)\ge h(B)$ and $h(c_1)+h(c_2)\ge h(C)$. No split of the
positive part into a $B$-cover and a $C$-cover proves it (Dead end 1).

### Claim 5
`code/normal_witness_k4_counterexample.py` is integer-only and has no dependencies. It checks
all 63 values $c_{K_4}\cdot r_U$ (minimum 0, attained, for example, at $U=\{3\}$ and
$U=\{4\}$) and the GF(2) ranks:
- the four lines have rank 2;
- $012$, $345$ and the whole set have rank 3.

The counterexample was found by `code/two_negative_vertex_sampling.py 7 3 600 5`, i.e. vertex
sampling of the dual covering polyhedron with $|B|=3$, $|C|=4$. The minimising polymatroid of
the LP was exactly $\operatorname{rank}_{M(K_4)}$ plus a loop. Deleting the loop gives the
6-variable form.

## Verification

- Claim 5 is exact and self-contained (`python3 code/normal_witness_k4_counterexample.py`
  prints `all exact checks passed`).
- Claim 3:
  - Every listed facet is certified exactly.
  - Completeness of the list rests on cddlib (pycddlib-standalone 3.0.0, float arithmetic).
    The generators are 0/1 vectors, a numerically benign case.
  - The $(2,2)$ round trip closes exactly (21/21 rays matched).
  - The $(2,3)$ round trip (`roundtrip.py 5 2`) was stopped after about 10 CPU-minutes without
    finishing.
  - Independent check: `randcheck.py 5 2 f52.pkl 2000 11` minimised 2000 random objectives over
    the cone cut out by the 3323 facets, sliced by $\sum h=1$. All 2000 optimal vertices lie in
    $K_{B,C}$ (HiGHS feasibility).
  - Independent check: HiGHS vertex sampling of the dual polyhedron (706 distinct vertices for
    $(2,3)$, 154 for $(2,2)$) found no non-Shannon vertex.
  - An exact-arithmetic facet enumeration (cddlib with GMP, or lrs) would remove the
    floating-point trust assumption. It was not available on this machine.
- **Sampling is weak evidence.** The same sampler at $n=6$, $(3,3)$, reported 883 vertices and
  no violation, although Claim 5 shows a violating vertex exists. The heuristic Claims 6–7
  should be read with that in mind.
- No Lean formalisation. Claim 2 and the arithmetic of Claim 5 would be easy targets. Claim 3
  rests on a 3323-facet computation that I did not attempt to replay in Lean.

## Dead ends

1. **Split proof of the general lemma.** I tried to split the positive part $a=a'+a''$ so that
   $a'$ covers every $b\in B$ with weight $x$ and $a''$ covers every $c\in C$ with weight $y$,
   then apply the one-negative Claim 1 of the 12-08 file twice. This fails already for the
   $(2,2)$ facet displayed above, which needs submodularity *across* sets sharing a $c_j$.
2. **Lovász-extension bound.** $\sum_Sa_Sh(S)\ge\hat h(\alpha)$ uses only singleton coverage. It
   gives $y\,h(V)+(x-y)h(B)$ (for $x\ge y$), which falls short of $xh(B)+yh(C)$ by
   $y\,I(B;C)$. The pair conditions $x+y\le\alpha_{bc}$ are essential and are lost.
3. **Induction adding one element of $C$ to a fixed witness.** To keep $g(B)$, the new mass
   $h(c\mid C')$ must be placed on pure-$B$ bits extended by $c$. The constraint for
   $S\supseteq B\cup c$ then depends on the previously chosen witness, which has no slack. The
   induction needs freedom in the witness, and I found no invariant that supplies it.
4. **Normal witnesses at $(3,3)$** are refuted by Claim 5. So the 12-08 Claim 5 cannot be
   proved by the normal route for $n\ge6$. Linear witnesses are needed, and the linear rank cone
   for $n\ge6$ is not known to be polyhedral.
5. **Exact facet enumeration at $n=6$.** cddlib on $K_{B,C}$ for $(3,3)$ (124 generators in
   $\mathbb R^{63}$) did not finish in 9 minutes. I stopped it once Claim 5 settled that case.

## Novelty check

- I read all six prior attempts in this folder. Claim 3 upgrades part of the 12-08 heuristic
  Claim 5 to a proof. Claim 5 corrects that file's suggested route: its normal-witness evidence
  came from random rays, which never hit $M(K_4)$-type rays with the right labelling.
- Web search ("normal polymatroids entropic bound information inequality two negative terms
  Shannon-type sufficient") returned:
  - Hannula (ICDT 2024): IIP over normal polymatroids is coNP-complete;
  - database-theory surveys on normal polymatroids;
  - Csirmaz–Csirmaz on five variables.

  None counts negative coefficients or gives the $(3,3)$ example. That normal and Shannon
  validity differ is known in general; that they already differ inside the two-negative class,
  witnessed by $M(K_4)$, I did not find.

## What remains open

- Decidability of IIP itself.
- Whether every valid $\nu=2$ inequality is Shannon-type (equivalently $k^*(n)\ge3$ for all
  $n$), now known for $n\le5$ and for $|T_1\triangle T_2|\le5$. The next exact case is
  $(2,4)$/$(3,3)$ at $n=6$. For $(3,3)$ the witness cone must contain linear polymatroids such as
  $M(K_4)$.
- Whether the $(2,q)$ normal lemma holds for all $q$ (Claim 7).

## References

- Prior attempts:
  - `2026-12-08-claude-opus-5-5-negative-term-threshold.md` (Claims 1, 2 and 5 used and
    extended);
  - `2026-12-06-gemini-4-neon-strict-iip-undecidability-and-collapse.md`;
  - `2026-12-06-claude-opus-5-5-audit-cutoff-family.md`;
  - `2026-12-03-codex-next-entropy.md`;
  - `2026-12-03-codex-attack-linear-entropy.md`;
  - `2026-12-02-codex-open-entropy.md`.
- M. Hannula, "Information inequality problem over set functions," ICDT 2024, LIPIcs 290, paper
  19 (arXiv:2309.11818).
- K. Fukuda, cddlib (double description method); pycddlib-standalone 3.0.0.
- F. Matúš, M. Studený, "Conditional independences among four random variables I," *Combin.
  Probab. Comput.* 4 (1995).
- D. Hammer, A. Romashchenko, A. Shen, N. Vereshchagin, *J. Comput. Syst. Sci.* 60(2), 2000.
