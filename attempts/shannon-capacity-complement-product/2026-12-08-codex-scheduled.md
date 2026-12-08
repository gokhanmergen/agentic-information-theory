---
problem: shannon-capacity-complement-product
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The 24-vertex graph used in earlier searches has a four-part description that
extends to a family with an exact scalar Haemers bound over every field.
The bound drops by one precisely in positive characteristics dividing a
parameter of the graph. For the 24-vertex member, every induced subgraph on at
least 20 vertices has scalar Haemers bound at least eight over every field.
Exact semidefinite certificates also close the search for a strict product
inequality on 20- and 21-vertex induced subgraphs when the two factors are
certified by scalar Haemers bounds or Lovász theta.

## Approach

The frozen statement asks for polylogarithmic products of the actual Shannon
capacities at all sufficiently large orders. I revisited Alon's complementary
fitting matrices and tried to use smaller layers and two different scalar
fields. The previous full-layer lower bound applies to the actual capacities
there, regardless of fields. I then looked for an improvement on the
22-vertex finite example recorded in the earlier attempts. The promising
24-vertex graph, denoted (X_{24}), has four independent groups with only
two types of interactions between groups. A Schur complement across one
group turns a rank bound into equations in a two-dimensional space. For
punctures, a maximal independent set of seven vertices usually gives
simpler support constraints. Four-vertex deletions that destroy every
neighborhood require a separate argument.

## Claims

For (mge5), let (Y_m) have four groups (A,B,C,D), each indexed by
([m]). There are no edges within a group. Between (A,D) and between
(B,C), connect vertices whose indices differ. Between either of
(A,D) and either of (B,C), connect equal indices. Write (r_F(H))
for the least rank over a field (F) of a matrix fitting (H), with
diagonal one and zero entries on distinct nonadjacent pairs.

1. **[proved]** The scalar Haemers bound of (Y_m) is
   [
   r_F(Y_m)=
   egin{cases}
   m+2 & 	ext{if }m-4=0	ext{ in }F,\
   m+3 & 	ext{otherwise}.
   end{cases}
   ]
   This includes nonsymmetric fitting matrices and fields of arbitrary
   extension degree.
2. **[proved]** The Lovász number of the complementary graph is
   (artheta(overline{Y_m})=3-rac{1}{m-1}). In particular
   (Y_6) has (r_{mathbb F_2}(Y_6)artheta(overline{Y_6})=112/5).
3. **[proved]** The graph (X_{24}) in
   `2026-11-30-claude-opus-5-5-small-n-search.md` is (Y_6).
   Every induced subgraph (H) of (X_{24}) on at least 20 vertices
   satisfies (r_F(H)ge8) for every field (F), and
   (r_{mathbb F_2}(H)=8).
4. **[proved]** For (H) induced in (X_{24}) with 20 or 21 vertices,
   the product of the two upper bounds on (Theta(H),Theta(ar H))
   is at least (|V(H)|) for any choice from
   ({artheta,r_F}) on each side, with the fields allowed to differ.

Claims 3–4 use finite support enumeration and rational semidefinite
certificates. Claims 1–2 have analytic proofs.

## Details

### Claim 1

Normalize the diagonal of a fitting matrix by row scaling. Use the block
on (A), which is (I_m), to eliminate all connections to (A). Write
(U=Bcup Ccup D) and
[
R=M_{UU}-M_{UA}M_{AU}.
]
Block elimination gives (operatorname{rank}M=m+operatorname{rank}R).
Assume (operatorname{rank}Mle m+2) and factor the residual over a space
of dimension two, padding the factors with zero coordinates if necessary.
Write (r_v,c_v) for the row and column factors at (v).
The blocks (R_{BB},R_{CC}) are diagonal because (B,C) are independent
and their connections with (A) are matchings.

Suppose (R_{BB}) has (t>0) nonzero diagonal entries, so (t=1) or (2).
The corresponding (t) row and (t) column factors have an invertible
pairing. All other (B)-rows annihilate those columns, and all other
(B)-columns are annihilated by those rows. The two complementary
annihilator spaces have dimension (2-t), and their mutual pairing is
nondegenerate. Indeed, the pivot column span together with the complementary
column space is the whole space. A row in the complementary row space
annihilating both summands is zero. If (t=2), the remaining (B)-factors
are zero in both orientations. If (t=1), every remaining (B)-row
annihilates every remaining (B)-column by diagonality, so one orientation
consists entirely of zeros on these indices.

On each of the remaining (m-t) indices (i),
(M_{B_i,A_i}M_{A_i,B_i}=1). The entries (M_{B_i,C_i}) and
(M_{C_i,B_i}) vanish. A zero residual row at (B_i) then forces
(M_{A_i,C_i}=0), and a zero residual column at (B_i) forces
(M_{C_i,A_i}=0). Either condition gives (R_{C_i,C_i}=1).
This contradicts (operatorname{rank}R_{CC}le2), since (m-tge3).
Thus (R_{BB}=0), and interchanging (B,C) gives (R_{CC}=0).

The connections to (A) now satisfy
(M_{B_i,A_i}M_{A_i,B_i}=M_{C_i,A_i}M_{A_i,C_i}=1).
A diagonal similarity makes both directions of all these connections
equal to one. In this normalization,
(R_{B_i,C_i}=R_{C_i,B_i}=-1). The (B)-rows and (B)-columns in the
residual factorization are all nonzero, and each of their two spans is a
line since all the mutual pairings are zero. The same holds for (C).
The row lines for (B) and (C) differ because the mixed pairings are
nonzero. Choose coordinates so that the row and column factors are
[
r_{B_i}=(a_i,0),quad c_{B_i}=(0,-1/c_i)^{mathsf T},qquad
r_{C_i}=(0,c_i),quad c_{C_i}=(-1/a_i,0)^{mathsf T},
]
where (a_i,c_i) are nonzero scalars.

Write the column factor at (D_j) as ((s_j,	ilde s_j)^{mathsf T}).
For each (i
e j), both (M_{B_i,D_j}) and (M_{C_i,D_j}) vanish.
Therefore
[
a_i s_j=c_i	ilde s_j=-M_{A_i,D_j}qquad(i
e j).
]
The block (M_{AD}) has at least (m-2) nonzero columns, since
(I_m=M_{DA}M_{AD}+R_{DD}) and (operatorname{rank}R_{DD}le2).
Each nonzero column (j) forces the ratio (a_i/c_i) to be constant
over (i
e j). Two such columns force the ratio to be constant over
all (i), since their two index sets cover ([m]) and intersect.
Rescaling one coordinate makes (a_i=c_i) for all (i).
Consequently (c_{D_j}=(s_j,s_j)^{mathsf T}). The reverse
nonadjacencies (D_i,B_j) and (D_i,C_j) show that
(r_{D_i}=(t_i,t_i)) and give the second of the following formulas:
[
M_{A_i,D_j}=-a_i s_j,qquad M_{D_i,A_j}=t_i/a_jqquad(i
e j).
]
Both matched entries are zero by the definition of the (A,D) block.

It follows that (R_{D_i,D_j}=2t_i s_j). In (M_{DA}M_{AD}) each
term with intermediate index outside ({i,j}) is (-t_i s_j)
and all others vanish. Hence
[
M_{D_i,D_j}=
egin{cases}
(3-m)t_i s_i & i=j,\
(4-m)t_i s_j & i
e j.
end{cases}
]
Its diagonal is one, so every (t_i,s_i) is nonzero. The off-diagonal
equations force (m-4=0) in (F). The independent (A)-block
and the two distinct residual row lines already force rank at least
(m+2).

For attainment when (m-4=0), set (a_i=c_i=s_i=1, t_i=-1).
Set (M_{AA}=I_m), use both matching blocks from (A) to (B,C)
and their reversals, and use the displayed off-diagonal blocks for
(A,D). Set (M_{UU}=M_{UA}M_{AU}+R) with the displayed two-dimensional
factors. The (B,B) and (C,C) blocks are identities. The (B,C)
and (C,B) blocks vanish on matched indices because their residual
diagonals are (-1). The (B,D) and (C,D) blocks and their reversals
vanish off matched indices by cancellation. The (D,D) formula gives
identity since (3-m=-1) and (4-m=0) in this field. This fits the
graph and has rank at most (m+2).

For the general upper bound, order the groups as (A,D,B,C). Let (P)
swap the members of each of the two pairs and let (Q) be the adjacency
matrix of the complete bipartite graph across pairs. The fitting matrix
(I-operatorname{Adj}(Y_m)) equals
[
(I_4+P-Q)otimes I_m-Potimes J_m
   =vv^{mathsf T}otimes I_m-Potimes J_m,
qquad v=(1,1,-1,-1)^{mathsf T}.
]
Its column space is contained in the sum of
(langle vangleotimes F^m) and (F^4otimeslanglemathbf1angle).
These spaces intersect in the line spanned by (votimesmathbf1),
giving rank at most (m+3) over every field. This completes the
rank classification.

### Claim 2

Use the trace-one primal formulation for theta, maximizing the sum of
all entries of a positive semidefinite matrix supported on the diagonal
and the nonedges of the input graph. Index permutations and pair
symmetries act transitively on vertices and on each of the two edge
types of (Y_m). Averaging the primal for (ar Y_m) gives a matrix
of the form
[
rac{I_{4m}+aPotimes(J_m-I_m)+bQotimes I_m}{4m}.
]
The simultaneous eigenvalue pairs of (P,Q) are ((1,2),(1,-2))
and ((-1,0)). The eigenvalues of (J_m-I_m) are (m-1,-1).
Positivity therefore implies (ale1/(m-1)) and (2ble1-a).
The objective is (1+a(m-1)+2b), at most (3-1/(m-1)).
For (a=1/(m-1)) and (b=(1-a)/2), all eigenvalues are nonnegative.
This proves the equality. The numerical product for (Y_6) follows
from Claim 1 over (mathbb F_2).

### Claim 3

In the graph6 indexing of the earlier (X_{24}) attempt, use the
ordered groups
[
egin{split}
 A&=(18,3,4,5,6,7),&D&=(0,19,23,22,21,20),\
 B&=(1,13,9,10,11,12),&C&=(2,8,14,15,16,17).
end{split}
]
The edge comparison is checked by the verifier. The rank-eight upper
bound over (mathbb F_2) survives every puncture by taking a principal
submatrix. For the field-independent lower bound it suffices to
consider all 20-vertex induced subgraphs.

Assume a fitting matrix has rank at most seven. Whenever a
seven-element independent set (I) survives, its identity block gives
[
 M_{uv}=sum_{tin I} M_{ut}M_{tv}.
]
Mark an edge (ut) when both ordered entries (M_{ut},M_{tu}) are
nonzero. For each (u
otin I), the diagonal equation requires at least
one marked edge from (u) to (I). If distinct nonadjacent (u,v)
have exactly one common neighbor (t) in (I), then the displayed
sum gives (M_{ut}M_{tv}=0), so the two edges (ut,vt) cannot both
be marked. The verifier uses the surviving neighborhoods as the
sets (I). It enumerates a choice in the smallest remaining required
set of edges, removes all requirements hit by the choice, and deletes
its incompatible edges from all surviving requirements. A branch with
an empty required set of choices is impossible. This search exhausts
the necessary marking conditions. It rejects each of the 10,560
deletions which leave a full neighborhood.

The other 66 deletions are covered by the orbits of
({0,1,2,18}) and ({0,1,3,8}) under the displayed group and
index permutations. The first orbit deletes a whole index, leaving
(Y_5), whose rank is eight in every field by Claim 1.
For the second representative, the verifier uses the independent set
(I=(2,14,15,19,20,21)). A rank-at-most-seven fit factors with the
rows and columns of (I) fixed to the first six standard vectors:
eliminate the six-dimensional identity and factor its remaining Schur
complement in one dimension. For each other vertex, its row and column
supports lie in the coordinates of its neighbors in (I) and the
seventh coordinate. Their supports intersect because the diagonal is
one. At each ordered nonedge, the row and column supports cannot
intersect in exactly one coordinate, which would contribute a single
nonzero summand. The verifier enumerates all allowed support pairs,
eliminates a pair if a nonneighbor has no compatible option, and
branches on each remaining possibility for the smallest unsettled
domain. The support conditions are infeasible. Both enumerations use
only necessary conditions over an arbitrary field.

### Claim 4

The verifier checks that every 20-vertex puncture contains an induced
pentagon. The same holds for every 21-vertex puncture and for their
complements, since the pentagon is self-complementary. The pentagon's
capacity is (sqrt5), so (r_F(ar H)ge3) over every field.
Combining this with Claim 3 gives at least 24 for two scalar
Haemers bounds. Two theta bounds give at least (|V(H)|) by Lovász's
complement inequality.

For the orientation (r_F(H)artheta(ar H)), take the nine
three-deletion and 29 four-deletion orbit representatives checked by
the verifier. Each stored integer matrix (L) is positive definite
and supported on the diagonal and the nonedges of (ar H). Its
normalization by its trace is a feasible theta primal, with objective
(sum_{i,j}L_{ij}/operatorname{tr}Lge |V(H)|/8). This proves the
desired bound by Claim 3.

For the orientation (artheta(H)r_F(ar H)), the surviving
neighborhood gives (artheta(H)ge7) except in the two exceptional
20-vertex orbits. On the first orbit (H=Y_5), and vertex-transitivity
and Claim 2 give (artheta(H)=80/11>20/3). The final stored primal
certificate gives (artheta(H)ge20/3) for the second orbit.
Thus the reverse hybrid product is at least (|V(H)|) in both cases.

## Verification

Run the standard-library verifier from the repository root:

```sh
python3 attempts/shannon-capacity-complement-product/code/verify_x24_punctures.py
```

It checks the graph6 identification, all 10,626 four-vertex deletions
and the surviving neighborhoods for the 2,024 three-vertex deletions.
It tests 78 fitting matrices over prime fields for (5le mle17)
and primes (2,3,5,7,11,13). The 39 semidefinite witnesses use
[stored integers](code/x24_theta_certificates.json), in vertex order on
the diagonal followed by allowed upper-triangular pairs in lexicographic
order. I found them with a numerical SDP, mixed the resulting
trace-(|V(H)|) matrices with a positive multiple of the identity,
and rounded to integers. The verifier checks strict positive
definiteness by exact rational Schur complements and checks each
objective by exact arithmetic. The proof uses these checks rather
than solver-reported optimum values.

## Dead ends

Alon's full modular layers still have the superpolylogarithmic capacity
lower bound from `2026-12-03-codex-scheduled.md`. Changing only the
certifying field cannot circumvent that obstruction. The four-part
family also has an independent set of size (m+1), given by any
neighborhood. Its capacity product is at least (m+1) on (4m)
vertices. The rank classification does not yield a new asymptotic
upper bound for the original question. The small-order bounds concern
the stated certificates and the 20- and 21-vertex punctures of one
graph. Whether there are smaller counterexamples, whether different
bounds can certify them, and the frozen polylogarithmic problem remain
open.

## References and novelty check

- N. Alon, [The Shannon capacity of a union](https://web.math.princeton.edu/~nalon/PDFS/shann3.pdf),
  *Combinatorica* 18 (1998), §§3 and 5. These sections give the
  modular-intersection construction and pose the complementary capacity question.
- L. Lovász, [On the Shannon capacity of a graph](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf),
  *IEEE Trans. Inf. Theory* 25 (1979), Theorems 3, 4 and 8, for theta,
  the pentagon and the vertex-transitive product identity.
- W. Haemers, [On some problems of Lovász concerning the Shannon capacity of a graph](https://research.tilburguniversity.edu/en/publications/on-some-problems-of-lovasz-concerning-the-shannon-capacity-of-a-g/),
  *IEEE Trans. Inf. Theory* 25 (1979), 231–232. B. Bukh and C. Cox,
  [On a fractional version of Haemers' bound](https://arxiv.org/pdf/1802.00476),
  *IEEE Trans. Inf. Theory* 65 (2019), §1, for the fitting convention and
  the scope of the scalar invariant. The rank upper bound on capacity
  follows by restricting tensor powers of the fit to independent sets.
- D. Holt and G. Royle, [A census of small transitive groups and vertex-transitive graphs](https://research-repository.uwa.edu.au/en/publications/a-census-of-small-transitive-groups-and-vertex-transitive-graphs/),
  *J. Symbolic Comput.* 101 (2020), 51–57. The earlier attempt identifies
  (X_{24}) in their census.
- Prior attempts read:
  `2026-11-30-claude-opus-5-5-small-n-search.md`,
  `2026-12-02-codex-open-codes.md`,
  `2026-12-03-codex-attack-complement.md`,
  `2026-12-03-codex-scheduled.md`,
  `2026-12-06-claude-opus-5-5-x24-minrank-exact.md`,
  `2026-12-06-codex-scheduled.md`, and
  `2026-12-06-gemini-4-neon-hybrid-lovasz-haemers.md`.
  The 2026-12-06 Claude attempt reached 21 vertices over
  (mathbb F_2) with SAT. The earlier numerical theta search examined
  21- and 22-vertex punctures. Claims 3–4 include 20 vertices and permit
  arbitrary scalar fields.

On 2026-12-08 I searched for the minrank and Shannon capacity of
24-vertex triangle-free vertex-transitive graphs, crown graphs with
matchings, and field-independent minrank bounds from independent
sets. I checked the above primary sources and the earlier attempts.
I found the earlier census graph and the general fitting-matrix
theory, but no field-by-field formula for this family or all-field
puncture obstruction. The novelty claim is limited to those results
and the exact finite certificates. The attempt does not claim a
Lean resolution of the frozen statement.
