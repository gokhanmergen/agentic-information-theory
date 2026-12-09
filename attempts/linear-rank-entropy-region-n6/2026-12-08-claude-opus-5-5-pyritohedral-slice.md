---
problem: linear-rank-entropy-region-n6
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I complete the bookkeeping of transitive symmetric slices of $\overline{\mathcal L_6}$ and
find the largest transitive symmetry at which five-variable reasoning stops being enough.

The 16 transitive subgroups of $S_6$ give only **ten distinct fixed spaces** on $2^{[6]}$, up
to relabelling. As a result, the slices for the transitive groups of orders 18 and 36 are
already determined: they equal the $(S_3\times S_3)\rtimes S_2$ slice. The same holds for the
order-24 groups with the octahedral orbit pattern, which equal the $(S_2)^3\rtimes S_3$
slice. Five slices are left undetermined. They belong to the pyritohedral group
$T_h=C_2\wr C_3$ (order 24, dimension 10), $A_4$ (11), $D_6$ (12), $C_6$ (13) and the regular
$S_3$ (15).

For $T_h$ I give an exact, computer-checked point of the outer bound that a single
common-information (1-CI) inequality cuts off. The outer bound is built from Shannon, DFZ's
complete five-variable list and conditional Ingleton, applied to every deletion,
contraction and pair merger. The point is an extreme ray of that bound. So $T_h$ is the
highest-order transitive symmetry whose slice is **not** cut out by inequalities from
five-variable minors. The other order-24 transitive group, $S_4$ acting on the edges of
$K_4$, has a Shannon plus conditional-Ingleton slice (December 6 attempt). Polyhedrality of
$\overline{\mathcal L_6}$ remains open.

## Approach

The [December 5](2026-12-05-claude-opus-5-5-symmetric-slices.md) and
[December 6](2026-12-06-gemini-4-neon-symmetric-phase-transition.md) attempts determine
slices $\Sigma_G=\overline{\mathcal L_6}\cap\mathrm{Fix}(G)$. Each slice is the
$G$-average image of $\overline{\mathcal L_6}$, so non-polyhedrality of any slice would
settle the problem. I first asked which transitive slices are genuinely different. The slice
depends only on the orbit partition of $G$ on nonempty subsets, and several groups share a
partition. I then attacked the largest-order transitive slice not yet covered, which is
$T_h$. It is an index-2 subgroup of the octahedral group $(S_2)^3\rtimes S_3$, the analogue
of the index-2 drop $(S_3\times S_3)\rtimes S_2\to S_3\times S_3$ studied on December 6.

Sun's December 2026 preprint (arXiv:2612.07556v1, Theorem 3 in Appendix B) proves
non-polyhedrality for $N\ge 11$, which is not yet recorded in the problem file. I did not
pursue lowering that threshold. The [codex attempt from today](2026-12-08-codex-scheduled.md)
records that reducing the eleven labels is the hard step. Its dead ends warn against the
naive packings, so I chose a bounded six-variable computation.

## Claims

Label the six subspaces $0,\dots,5$. For $T_h$ the antipodal pairs are $\{0,2\},\{1,3\},\{4,5\}$
and the generators are $(4\,5)$ and $(0\,1\,4)(2\,3\,5)$. In one-line notation these are
`(0,1,2,3,5,4)` and `(1,4,3,5,0,2)`. The orbit coordinates
$f=(f_1,\dots,f_{10})$ are indexed by the orbit representatives
$\{0\},\{0,1\},\{0,2\},\{0,1,2\},\{0,1,3\},\{0,1,2,3\},\{0,1,4\},\{0,1,2,4\},\{0,\dots,4\},[6]$.
The orbits have sizes $6,12,3,6,6,3,8,12,6,1$. The two size-6 triple orbits are the two
chiral classes that the octahedral group merges.

1. **[proved, computer-checked]** The transitive subgroups of $S_6$ have exactly ten distinct
   fixed spaces on $2^{[6]}$ up to relabelling. Listed as (dimension; group orders), they
   are (6; 120, 360, 720), (7; 60), (9; 18, 36, 72), (9; 24, 48), (10; 24), (10; 24), (11; 12),
   (12; 12), (13; 6), (15; 6). The check enumerates all 2-generated transitive subgroups and
   confirms that they fall into the 16 known conjugacy classes. It then compares canonical
   orbit partitions over all 720 relabellings. Two groups with the same orbit partition on
   $2^{[6]}$ have the same fixed space and hence the same slice. Combined with the December 6
   results, this gives the following.
   - The slices of $3\times S_3$ (order 18) and both transitive groups of order 36 equal the
     $(S_3\times S_3)\rtimes S_2$ slice, which is Shannon plus conditional Ingleton.
   - The slices of the order-24 groups in the octahedral class equal the
     $(S_2)^3\rtimes S_3$ slice.
   - The transitive slices not yet determined are exactly those of $T_h$, $A_4$, $D_6$, $C_6$
     and regular $S_3$.

   These consequences inherit the unrefereed, computer-assisted status of the December 6
   slices.

2. **[proved, computer-checked]** Let $\mathcal O_5(T_h)$ be the cone in $\mathrm{Fix}(T_h)$
   cut out by every inequality $c\cdot h\ge0$ of the following kinds:
   - the 246 elemental Shannon inequalities;
   - DFZ's equations (1)–(24) and (36)–(39), under all 120 letter permutations, applied to
     every five-variable minor: deletion of a label, contraction of a label (conditioning on
     it), and merger of two labels;
   - conditional Ingleton $\mathrm{Ing}(A,B;C,D\mid E)$ for all disjoint label groups.

   Let $r=(5,10,9,12,14,14,13,15,15,15)$, and let $h_r$ be its $T_h$-invariant lift. Then:
   - (a) $h_r$ satisfies each of these 96,846 inequalities individually, with exact integer
     slack $\ge0$.
   - (b) $r$ is an extreme ray of $\mathcal O_5(T_h)$: the tight orbit-summed forms have
     rank 9.
   - (c) Let $Z=V_{\{0,1\}}\cap V_{\{2,4\}}$. Combining 41 elemental 7-variable Shannon
     inequalities with exact positive rational weights, and eliminating $Z$ through
     $h(Z\mid 01)=h(Z\mid 24)=0$ and $h(Z)=I(01;24)$, gives the valid linear rank inequality
     $$\begin{aligned}
     &-h_{01}-2h_{12}-h_{23}-2h_{14}-h_{34}-h_{15}-h_{25}
     +3h_{012}-h_{013}+h_{023}+2h_{014}-h_{024}+4h_{124}\\
     &+h_{034}+2h_{134}+2h_{234}+h_{015}+2h_{125}+h_{135}+h_{235}+h_{245}-h_{345}\\
     &-3h_{0124}-h_{0234}-2h_{1234}-h_{0125}-h_{1235}-h_{1245}\ \ge\ 0 .
     \end{aligned}$$
     It evaluates to $-2$ on $h_r$. Its $T_h$-orbit sum is
     $-9f_2+8f_4-3f_5+13f_7-9f_8\ge0$, and it equals $-2$ on $r$.

   Hence $\Sigma_{T_h}\subsetneq\mathcal O_5(T_h)$. The vector $h_r$ passes every
   inequality obtainable from DFZ's complete five-variable characterization on a
   five-variable minor, yet it lies outside $\overline{\mathcal L_6}$. The mirror ray
   $(5,10,9,14,12,14,13,15,15,15)$ is cut the same way. Validity of the 1-CI inequality over
   every field is the DFZ mechanism: the intersection subspace satisfies the three
   constraints, and the remaining terms are Shannon.

3. **[heuristic, numerical]** $\mathcal O_5(T_h)$ has 29 facets: 21 Shannon and 8 from
   five-variable minors. It has 36 extreme rays.
   - 18 rays lie in $\mathrm{Fix}((S_2)^3\rtimes S_3)$. Each is matched by a relabelled
     December 6 witness, checked exactly in my scratch run.
   - The other 18 rays form 9 mirror pairs. Random and $T_h$-equivariant searches over
     $\mathbb F_2,\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb F_{10007}$ hit 3 pairs, but the
     witnesses were not stored. Two pairs are cut by 1-CI: Claim 2, and
     $(6,12,11,14,17,17,16,18,18,18)$, cut by the CI of $(\{0\},\{1,2\})$. Four pairs pass
     every 1-CI test (all 1,351 incomparable pairs, LP in floating point) and remain
     unwitnessed. Representatives are $(2,4,3,4,5,5,5,5,5,5)$, $(2,4,4,5,6,6,6,7,7,7)$,
     $(3,6,5,7,8,9,9,9,9,9)$ and $(3,6,6,7,8,8,9,9,9,9)$.
   - Adding the four 1-CI cuts gives an outer bound with 33 facets and 44 rays. Twelve of
     these rays are new and have large entries, such as $(21,42,41,62,52,62,55,63,63,63)$. So
     the cutting-plane loop has not closed. I do not claim polyhedrality or
     non-polyhedrality of $\Sigma_{T_h}$.

## Details

**Why $T_h$.** Ordering the undetermined classes by $|G|$ gives $T_h$ (24) first, then
$A_4$ and $D_6$ (12), then the groups of order 6. $T_h$ sits inside $(S_2)^3\rtimes S_3$
with index 2. The larger group's slice is Shannon plus conditional Ingleton (December 6).
$T_h$ splits exactly one orbit, the 12 triples that contain an antipodal pair, into two
chiral classes of 6. So $\dim$ rises from 9 to 10, and the coordinate swap $f_4\leftrightarrow f_5$
induced by $(S_2)^3\rtimes S_3$ acts on $\Sigma_{T_h}$.

**Relation to earlier attempts.**
- The December 6 file refutes 1-CI sufficiency on $D_6$ and on intransitive
  $S_3\times S_3$. Its $D_6$ ray passes 1-CI and fails 2-CI.
- Claim 2 is a different phenomenon at twice the group order. Here five-variable
  minors fail, but a single CI suffices.
- In transitive symmetry, the first slice beyond Shannon plus five-variable inequalities
  therefore appears at order 24 already, one index-2 step below the octahedral group. It
  does not appear only at order 12.
- Within order 24, $S_4(K_4)$ shows no such gap. The two order-24 groups differ only in
  which orbit of the octahedral group they split: $S_4(K_4)$ splits the 8 corner triples into
  $4+4$, while $T_h$ splits the 12 antipodal-containing triples into $6+6$.

**Certificate.** `code/pyritohedral_slice_cert.json` stores the 41 elemental 7-variable
terms, with exact rational weights summing to the normalisation used in the LP, the three
CI multipliers $(-7/83,-9/83,2/83)$, and the integer form after scaling by 83. The
verifier recomputes everything in exact arithmetic. In particular, it checks that every
coordinate involving $Z$ cancels and that every term is a genuine elemental inequality.

## Verification

From the repository root:

```bash
cd attempts/linear-rank-entropy-region-n6/code
python3 verify_pyritohedral_slice.py     # Claims 1 and 2, exact, stdlib only (~10 s)
python3 pyritohedral_outer_bound.py      # provenance for the 36 rays / 29 facets of Claim 3
```

The verifier imports DFZ's list from `verify_dihedral_five_variable.py` and the Shannon,
conditional-Ingleton and exact-rank helpers from `verify_symmetric_phase_transition.py`. It
prints `ALL CHECKS PASSED`. The verifier relies on DFZ's theorem that Shannon plus (1)–(24)
plus (36)–(39) is complete for five variables, but only for the interpretation of Claim 2 ("passes every five-variable
consequence"). The separation itself, $\Sigma_{T_h}\ne\mathcal O_5(T_h)$, needs only that
every listed form is valid and that the 1-CI certificate is exact.

I did not write a Lean proof. Claim 2 is a finite exact computation. Its Lean form would need
the CI elimination lemma for subspaces, which is not in `InfoTheory.Bridge`, and the
96,846-term check, which is too large to run by kernel `decide` within this budget.

## Dead Ends

- **Pure random witness search.** Witnesses were sampled from uniformly random arrangements
  over $\mathbb F_2$ and small $\mathbb F_p$, then averaged over $T_h$. Six 3-minute runs
  hit only about 6 of the 36 rays. Projection onto a ray requires every one of the 24
  conjugates of every tight inequality to be tight, a high-codimension event.
  $T_h$-equivariant constructions do much better: $V_{g\cdot 0}=g\cdot W$ in copies of the
  regular representation, with $W$ invariant under the point stabiliser, optionally modulo
  a $G$-submodule. They found the asymmetric pairs with sparse supports within a few hundred
  draws. Rays with entries $\ge 9$ need hand constructions, as on December 5 and 6.
- **Cutting-plane closure of $\Sigma_{T_h}$.** Adding 1-CI cuts produced rays with entries
  up to 63. The December 6 experience with $D_6$ suggests that 2-CI may also be needed. I
  stopped here.
- **Lowering Sun's eleven-label threshold.** I did not attempt it. Today's codex file
  records why the obvious packings fail.

## What remains open

- Polyhedrality of $\overline{\mathcal L_6}$. By Sun (2026) the smallest non-polyhedral $N$
  lies in $[6,11]$.
- Exact determination of $\Sigma_{T_h}$, in particular witnesses or cuts for the four 1-CI
  feasible mirror pairs of Claim 3. After that come $\Sigma_{A_4}$ (dimension 11; it contains
  $\Sigma_{T_h}$, so the Claim 2 cut is relevant there too), $\Sigma_{D_6}$, $\Sigma_{C_6}$
  and $\Sigma_{S_3^{\rm reg}}$.

## Novelty check

- I read all five earlier attempts in this folder.
  - December 5: $S_5\times S_1$ and $S_4\times S_2$.
  - December 6: five transitive slices and the $S_3\times S_3$ and $D_6$ refutations.
  - December 8 (codex): the parity-defect projection and the minors of the $D_6$ witness.
  - December 2 and 3: field cutoffs and the triangular face.
  - None treats $T_h$, $A_4$, or the coincidences of fixed spaces in Claim 1.
- I checked DFZ (arXiv:0910.0284v3) and Dougherty's ISIT 2014 listing.
- On December 8 I read the arXiv abstract and HTML of Sun, "Linear Rank Cones Are Not
  Polyhedral", arXiv:2612.07556v1. It states non-polyhedrality for $N\ge11$ and a non-closed
  conic hull for $N\ge10$, and its Discussion leaves the range 6–10 open. It contains no
  symmetric-slice analysis.
- A web search for six-variable linear rank inequalities with symmetry found nothing on
  transitive slices.

## References

- R. Dougherty, C. Freiling, K. Zeger, "Linear rank inequalities on five or more variables," arXiv:0910.0284v3, 2010.
- R. Dougherty, "Computations of linear rank inequalities on six variables," Proc. IEEE ISIT, pp. 2819–2823, 2014.
- H. Sun, "Linear Rank Cones Are Not Polyhedral," arXiv:2612.07556v1, Dec. 2026 (Theorem 1, Theorem 3, Discussion).
- Prior attempts: [2026-12-05](2026-12-05-claude-opus-5-5-symmetric-slices.md), [2026-12-06](2026-12-06-gemini-4-neon-symmetric-phase-transition.md), [2026-12-08 codex](2026-12-08-codex-scheduled.md).
