---
problem: linear-rank-entropy-region-n6
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

# Ten subspaces suffice for nonsemialgebraicity, and exact faces at six

## Summary

For every nonempty collection of fields, the first nonpolyhedral closed linear rank cone occurs between six and **ten** variables. This lowers the upper endpoint from eleven in Sun's Appendix B. For the six-variable cone over finite fields, I also classify all 36 extreme rays of the December 8 pyritohedral outer bound. In particular all four pairs left without witnesses in that attempt are realizable. The full six-variable question remains open.

## Approach

Write $C_n(\Phi)$ for the closed conic hull of subspace rank vectors over the fields in $\Phi$. The frozen Lean question uses all finite fields. The ten-variable argument also works for $\Phi=\{\mathbb Q\}$. The six-variable inner certificates below use finite fields.

I tried to force the relation $MT=T^2M$ and the seed and parity conditions of [Sun, Sections 5 and 10, Appendix B](https://arxiv.org/html/2612.07556v1) with six labels. The triangular face in the December 3 attempt already has a finite description. I therefore sought an array of invertible maps in which equalities of ratios of entries in two rows encode multiplication. The key is to reserve one pair of rows for $I,T,T^2$ and the complementary pair for $I,M$. Then a single additional subspace can carry both the seed and parity data. The array I found uses four axes and five graph labels, so this approach still costs ten labels.

For six labels I returned to a possible lower-dimensional obstruction, the order-24 symmetry group $T_h$. Here the useful design parameters turned out to be the spans of each antipodal pair and the intersections of consecutive spans.

## Claims

1. **[proved]** For every nonempty $\Phi$ and $n\ge10$, $C_n(\Phi)$ is not semialgebraic and hence not polyhedral.
2. **[proved]** On a face of $C_{10}(\Phi)$, a three-coordinate image $(D,v,S)$ obeys
   $$S\ge0,\quad v\ge0,\quad D\ge 2v,\qquad
   D\ge 2^L S-[2^L(L-2)+2]v\quad(L=0,1,\ldots).$$
   When $\Phi$ contains a characteristic-two field these inequalities are complete for the image. The earlier proof of this sharp curve used eleven labels in `2026-12-08-codex-scheduled.md`.
3. **[proved]** For the all-finite-fields cone, exactly 32 of the 36 extreme rays of the outer bound $\mathcal O_5(T_h)$ of `2026-12-08-claude-opus-5-5-pyritohedral-slice.md` are in the true slice. Of its 8,992 nonempty faces (including the origin and the whole cone), 7,464 are contained in the slice. The inclusion-maximal such faces are twelve facets and seven faces of dimension eight. This part is computer-assisted.

## Details

### 1. Four comparisons on five graphs

Use axes $E_i$ for $0\le i\le3$ in $W^4$, with $\dim W=D$. Each column in the array denotes the graph consisting of the four entries applied to one common input $w\in W$. All five letters $T,U,M,X,Y$ are arbitrary invertible endomorphisms at this stage.

$$
\begin{array}{c|ccccc}
 &G&A&B&C&F\\ \hline
0&I&I&I&I&I\\
1&I&T&U&M&I\\
2&I&X&M&M&X\\
3&I&X&I&X&Y
\end{array}
$$

The tenth label is $Z=\mathcal P\oplus\mathcal P\oplus\mathcal S\oplus\mathcal S$ in row order. Write $P=\dim\mathcal P$ and $S=\dim\mathcal S$. For labels $H,K$ in the array, write $N_{ij}$ for the two other axes together and set
$$
q_{ij}(H,K)=h(H,K,N_{ij})-3D.
$$
Modulo those axes, each graph gives the arrow $H_jH_i^{-1}$ from row $i$ to row $j$. Thus $q$ is the rank distance $\rho(R,R')=\operatorname{rank}(R-R')$ of the two arrows. Use the four measurements
$$
\begin{aligned}
r_1=q_{12}(A,B)&=\rho(XT^{-1},MU^{-1}),\\
r_2=q_{13}(A,F)&=\rho(XT^{-1},Y),\\
r_3=q_{13}(B,C)&=\rho(U^{-1},XM^{-1}),\\
r_4=q_{23}(C,F)&=\rho(XM^{-1},YX^{-1}).
\end{aligned}
$$
Put $g=r_2+r_3+r_4$, $j=g+2r_3$, $k=r_1+r_3+j$. The rank distance is invariant under multiplication on either side by invertible matrices and under inversion. The path
$$XT^{-1},\ Y,\ XM^{-1}X,\ U^{-1}X$$
gives $\rho(XT^{-1},U^{-1}X)\le g$, equivalently $\rho(XT,UX)\le g$ by multiplying on the left by $U$ and on the right by $T$. Replacing $X$ by $U^{-1}M$ at both ends costs at most $2r_3$, so $\rho(MT,UM)\le j$. In particular $\rho(U^{-1}M,MT^{-1})\le j$. Now use
$$MU^{-1},\ XT^{-1},\ U^{-1}MT^{-1},\ MT^{-2}$$
to get $\rho(U,T^2)\le k$. Consequently $\rho(MT,T^2M)\le j+k$. These bounds require no exact relations among the five operators.

Write $p_i=\dim(Z\cap E_i)$, read by the two-space dimension formula. Set
$$
w_{ij}(H)=h(Z)+h(H,N_{ij})-h(Z,H,N_{ij})-\sum_{\ell\ne i,j}p_\ell .
$$
This counts the dimension of the inputs in the $i$th summand of $Z$ mapped into its $j$th summand by the arrow of $H$. Define
$$
a=S-w_{23}(B),\qquad c=S-w_{02}(G),\qquad
v=P-w_{01}(B),\qquad e=w_{01}(A).
$$
Indeed $B$ maps row 2 to row 3 by $M^{-1}$, so $a=\dim(\mathcal S+M\mathcal S)-S$. Also $c=S-\dim(\mathcal S\cap\mathcal P)$, $v=\dim(\mathcal P+U\mathcal P)-P$, and $e=\dim(\mathcal P\cap T\mathcal P)$. Replacing $U$ by $T^2$ increases $v$ by at most $k$, by taking ranks of the maps from $\mathcal P$ modulo $\mathcal P$.

By Claim 1 of [the December 8 parity calculation](2026-12-08-codex-scheduled.md), for every integer $L\ge0$,
$$
S\le 2^{-L}D+L(a+c)+(L-2+2^{1-L})(j+2k+v)+(1-2^{-L})e. \tag{1}
$$
In that calculation the coefficient of the sum of conjugacy and parity errors is nonnegative, including zero at $L=0,1$. We just bounded their sum by $j+2k+v$. The doubling estimate used there follows by splitting the first $2m$ translates of $\mathcal S$ into even and odd translates and charging the rank errors at each doubling. No restriction on the characteristic enters that estimate.

### Why the bound holds in the closure

Here are details ensuring that no realizability assumption on boundary points is necessary. On arbitrary ranks take $D=h(E_0)$, $P=p_0$, $S=p_2$. Write $E$ for all axes, $E_{-i}$ for all but $i$, and $I_h(R;Q)=h(R)+h(Q)-h(R,Q)$. Define a first face by setting the following globally nonnegative quantities to zero.

- $\sum_i h(E_i)-h(E)$, and $h(H\mid E)$ for every nonaxis label $H$.
- For each graph label $H$ and row $i$, both $I_h(H;E_{-i})$ and $h(E_i\mid H,E_{-i})$.

Let their sum be $\delta$. Every arrangement can be made to obey these conditions by changes of total subspace distance $O(\delta)$, uniformly in the field and dimensions. Here distance counts the sum of the two codimensions of an intersection in its factors. To see this, shrink the axes successively to complements of their overlaps with the preceding sum. This preserves their sum, at cost the first slack. Intersect every other label with the sum at cost its containment slack. All rank coordinates change by at most the cost, since adding or deleting one dimension changes each sum rank by at most one. Each graph now projects to each axis with kernel and cokernel dimensions $O(\delta)$ by the two projection tests. In particular the axis dimensions differ by $O(\delta)$. Shrink to the least axis dimension and intersect the other spaces again with the smaller total sum. This costs $O(\delta)$ and preserves the projection estimates. In each graph remove a sum of the four kernels by taking its complement inside the graph. Each projection is now injective, missing $O(\delta)$ dimensions. Extend each of the resulting three isomorphisms from the projected subspace in row 0 to an isomorphism of the full axes, choosing bases of complements. The resulting full graph costs another $O(\delta)$. Use $G$ to identify all the axes.

On this first face impose the following further zero conditions.

- Use $q_{0i}$ to equate entries in each row $i>0$ carrying the same symbol, including $I$. Equate the two $X$ entries of $A$ by $q_{23}(A,G)$ and the two $M$ entries of $C$ by $q_{12}(C,G)$.
- Impose $h(Z)-\sum_i p_i=0$.

These forms are nonnegative after the first repair. For the second repair choose one representative matrix for each symbol, choosing the identity for $I$. The comparisons connect all occurrences of each symbol. The sum of distances to the representatives is bounded by a constant times the sum of the comparisons, by the triangle inequality along the connecting paths. Changing a graph entry by rank $r$ costs at most $2r$ in subspace distance by restricting the input to the kernel of the difference. Shrink $Z$ to the sum of its axis intersections at exactly the displayed slack.

Finally impose $p_i+p_j-2w_{ij}(G)=0$ for $(i,j)=(0,1),(2,3)$. After the preceding repairs each is exactly the subspace distance of the two summands. Replace the second by the first in each pair at this cost. The array and $Z$ now have the required form.

For precision on successive faces, write $\eta,\theta$ for the sums of the second and final sets of tests. After the first repair the new $\eta$ differs from the original by $O(\delta)$, since each test is linear in ranks. We can therefore take the bound $B_2=C_2(\eta+C_1\delta)$ on the total cost through the second repair, with $C_1,C_2$ sufficiently large. Likewise $B_3=C_4(\theta+C_3B_2)$ bounds the total cost. This transfers nonnegativity of each successive test to the preceding face. Any linear form $\ell$ nonnegative on the repaired arrays satisfies $\ell(h)+\|\ell\|_1 B_3(h)\ge0$ on arrangements, hence also on their closed conic hull. On the common zero face the correction vanishes. This proves (1) there, separately for each $L$, as well as nonnegativity of all eight quantities $r_1,\ldots,r_4,a,c,e,v$.

### Boundary of the image and the field dependence of the witnesses

On that format face further set $r_1=\cdots=r_4=a=c=e=0$. This defines a face by nonnegativity. On it (1) gives Claim 2's inequalities, with $D\ge2v$ following from $v\le P$ and $2P\le D+e$. Both of these inequalities pass through the same repair argument.

Whenever $MT=T^2M$, set
$$U=T^2,\qquad X=U^{-1}M,\qquad Y=U^{-1}X.$$
All four comparisons vanish by substitution. For every field, Sun's Lemma 1 gives points $(D,v,S)=(3(2^m-1),1,m)$ for $m\ge1$. Explicitly on basis positions modulo $D$, let $T$ add $(D+1)/2$, let $M$ double, take the interval from $3$ through $3\cdot2^{m-1}$ for $\mathcal P$ and its positions $3\cdot2^i$, $0\le i<m$, for $\mathcal S$. Doubling permutes the latter positions, $T$ shifts the interval off itself, and $T^2$ advances by one. This works also at $m=1$.

If the cone were semialgebraic, so would be the projection of this face intersected with $D=1$, by Tarski–Seidenberg. In coordinates $(v,S)$ that projection contains $(v_m,mv_m)$ for $v_m=1/[3(2^m-1)]$. It excludes $(v_m,2mv_m)$ for all sufficiently large $m$ by (1) with $L=m$, since $2^{-m}/v_m<3$. No finite Boolean combination of polynomial sign conditions can do that. For any nonzero polynomial $p$, write $p(v,zv)=\sum_i v^i p_i(z)$ and take the least $i$ with $p_i\ne0$. At $v_m$ the leading term has the same eventual nonzero sign for $z=m,2m$, and later terms are exponentially smaller up to polynomial factors. The contradiction proves Claim 1 for ten labels. For larger $n$ append zero spaces. Restriction to the first ten sends the closed cone into $C_{10}(\Phi)$ by continuity, and zero extension includes all of it, so its preimage under zero extension is exactly $C_{10}(\Phi)$.

In characteristic two use instead Claim 2 of `2026-12-08-codex-scheduled.md`, which gives $(2^{m+1}-2,1,m)$ by a finite-field Frobenius construction. Taking out the seed at $m=1$ gives $(2,1,0)$, and the identity operators with both spaces zero give $(1,0,0)$. At $v=1$ the candidate lines are $D=2^L(S-L+2)-2$. Successive differences are $2^L(S-L)$, so the maximum together with 2 is constant at 2 up to $S=1$ and then joins successive displayed points linearly. Convex combinations and the direction of increasing $D$ at fixed $S$, namely $(1,0,0)$ therefore fill every allowed point. At $v=0$ the bounds force $S=0$. Scaling completes Claim 2 without assuming the image is closed. Sharpness in odd characteristic is unresolved here.

### 3. Six labels and the pyritohedral group

Use the pair order $(0,2),(1,3),(4,5)$, independently swap each pair, and cyclically permute the pairs. The ten nonempty subset orbits have least bitmasks $1,3,5,7,11,15,19,23,31,63$ with bit zero for label zero. Denote the orbit ranks by $f_1,\dots,f_{10}$. Reversing the cyclic order swaps just $f_4,f_5$. Averaging a rank vector over the group stays in the cone. Let $\mathcal O_5$ use the same tests as the December 8 pyritohedral attempt, namely elemental Shannon, all disjoint conditional Ingletons and DFZ (1)–(24), (36)–(39) on all deletions, contractions and mergers. These are necessary because sums and quotients give arrangements of the reduced variables.

The [exact checker](code/scheduled_pyritohedral.py) enumerates $\mathcal O_5$ by rational double description, starting from Shannon and adding violated tests until all remaining inequalities are nonnegative on all rays. This suffices by linearity. Dual enumeration gives 29 facets. For 18 of the 36 rays, $f_4=f_5$ and reindexing the octahedral witnesses from `2026-12-06-gemini-4-neon-symmetric-phase-transition.md` suffices. The checker recomputes their ranks from the stored matrices.

The following seven rays and their mirrors are also realized. The rows are in checker order. The four previously unresolved representatives are rows 0, 2, 4 and 5.

| Row | Primitive ray in orbit order |
|---|---|
| 0 | $(2,4,3,4,5,5,5,5,5,5)$ |
| 1 | $(2,4,3,4,5,5,6,6,6,6)$ |
| 2 | $(3,6,5,7,8,9,9,9,9,9)$ |
| 3 | $(2,4,4,5,6,6,6,6,6,6)$ |
| 4 | $(2,4,4,5,6,6,6,7,7,7)$ |
| 5 | $(3,6,6,7,8,8,9,9,9,9)$ |
| 6 | $(8,16,16,20,24,24,21,24,24,24)$ |

Here is how to build the incidences. All row numbers below refer to the table. The code specifies the particular vectors by a deterministic generator over $\mathbb F_{10007}$, checks all 63 sums by modular elimination for each arrangement, then averages over the orbits and removes the common scale. The proof uses only the ranks actually checked.

- In rows 0–2 each member of pair $i$ contains line $\ell_i$. Its other vectors lie in the span of $\ell_{i+1}$ and a private block of dimension one, one or three respectively. Thus the span of the pair can also contain the common line of the next pair.
- In row 3 take three planes $A_i$. Each member in pair $i$ takes one vector in $A_{i-1}$ and one in $A_{i-1}+A_i$.
- In rows 4 and 5 take a shared space $L$ of dimension one or three, lines $a_i$ on the edges and private lines $b_i$. In row 4 take one vector in $L+a_{i-1}$ and another in $L+a_{i-1}+a_i+b_i$. Row 5 adds a third vector in $L$. This allows two consecutive pair spans to share a larger subspace while keeping all triples with one label per pair independent.
- For row 6 use three planes $A_i$ with bases indexed by $0,1$. Member $b$ of pair $i$ consists of $(u,-e_b F_bu)$ in $A_{i-1}\oplus A_i$, where $F_b$ is row $b$ of $\left(\begin{smallmatrix}-1&1\\-1&-1\end{smallmatrix}\right)$. In a dependence of a transversal, cancellation propagates a scalar from one chosen basis vector to the next, with multiplier $F_{b_i,b_{i-1}}$. Its product equals one on six of the eight choices, failing just on the two constant choices. This explains the average rank $6-6/8=21/4$. Scaling by four gives the listed seventh coordinate.

The remaining two representatives are $(5,10,9,12,14,14,13,15,15,15)$ and $(6,12,11,14,17,17,16,18,18,18)$. The **same** December 8 inequality
$$-9f_2+8f_4-3f_5+13f_7-9f_8\ge0$$
gives $-2$ and $-1$, respectively. Its mirror handles their reflections. The checker reconstructs this inequality using the intersection of the sums on masks 3 and 20 as common information. It verifies positive Shannon weights and exact elimination of all auxiliary coordinates.

A face of $\mathcal O_5$ lies in the true slice exactly when none of its extreme rays is excluded. Necessity follows from the strict violations, sufficiency from the realizations and convexity. The checker starts with the whole ray set and takes all intersections with facet tight sets, deduplicating as it goes. This lists every nonempty face since a polyhedral face is an intersection of facets, and the empty ray set represents the origin. Filtering and taking inclusion-maximal survivors gives Claim 3. The realized rays span dimension ten, so the twelve surviving facets are also facets of the true slice. The classification does not determine the new rays created when the four excluded ones are cut away.

## Verification

From the repository root with Python 3.10 or later and assertions enabled, run

```bash
python3 -B attempts/linear-rank-entropy-region-n6/code/scheduled_pyritohedral.py
python3 -B attempts/linear-rank-entropy-region-n6/code/scheduled_ten.py
```

The first command is the finite computation in Claim 3. It uses the standard library, the earlier exact enumeration and rank helpers, the stored octahedral witnesses and the existing common-information certificate. Seed 20261212 is reset for each construction. The second command checks the array on Sun's cycles for $1\le m\le7$ and checks the error inequalities on 60 invertible-matrix tuples in each dimension 2 through 10 over $\mathbb F_2$, seed 20261212. These 540 cases are regression checks. Claims 1–2 follow from the arguments above and the cited results. No Lean verification or independent review is claimed.

## Dead ends

Sun's original rows 0 and 2 carry both the translation and its square, but rows 1 and 3 carry the translation instead of the required multiplier. Putting the seed there loses its invariance test. In searching for another array I represented the entries by formal affine maps $x\mapsto2^h x+t$. Equal arrow ratios impose linear equations on the translations once the heights are fixed. Isolated nonzero heights gave spurious solutions in which the multiplier did not participate in any relation. I screened for systems where replacing the scale factors by one also removed a free translation parameter. The search was a way to guess the displayed table. Its correctness is checked directly by the four rank comparisons, with no exhaustiveness claim.

The four-axis scheme alone needs more than six labels once it has an identity graph and two variable graphs. The symmetric calculation also leaves faces with excluded rays unresolved. Neither argument decides the frozen proposition.

## Novelty check and references

On December 12 I checked [Sun, arXiv:2612.07556v1](https://arxiv.org/html/2612.07556v1), particularly Lemmas 1–2 and Appendix B, and [Dougherty, Freiling and Zeger, arXiv:0910.0284](https://arxiv.org/pdf/0910.0284), Sections 4 and 6. I searched for the title and identifier of Sun's paper with “ten”, “nine”, “nonpolyhedral” and “10 subspaces”, and for six-variable symmetric and pyritohedral linear rank inequalities. Sun's Theorem 3 gives nonsemialgebraicity at eleven and nonclosedness of the conic hull at ten. The improvement here concerns the **closed** cone at ten. I found no matching ten-label proof or six-variable face classification in the sources checked. This is a provisional literature comparison.

Earlier files consulted include `2026-12-02-codex-open-entropy.md` (dimension-dependent specialization), `2026-12-03-codex-attack-linear-rank-six.md` (triangular face), `2026-12-05-claude-opus-5-5-symmetric-slices.md` (averaging), `2026-12-06-gemini-4-neon-symmetric-phase-transition.md` (octahedral witnesses), `2026-12-08-claude-opus-5-5-pyritohedral-slice.md` (outer bound and separating certificate), and `2026-12-08-codex-scheduled.md` (sharper doubling bound and characteristic-two examples).
