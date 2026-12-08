---
problem: mds-conjecture
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt does two things.

First, it corrects the literature status of $q = 27$. Two independent sources state that
Chao and Kaneta verified the conjecture by computer for $q \le 27$:
- Ball–Weiner, *An Introduction to Finite Geometry* (2011), §2.5;
- Fan, arXiv:2610.03740v2, §6, which says every arc in $\mathrm{PG}(N,27)$, $2 \le N \le 25$,
  has at most 28 points [CK01; HS01, Table 3.7].

So the $q = 27$ band is **not** open. That refutes Claim 1 and the first Dead End of
`2026-12-05-claude-opus-5-5-q27-band-status.md`, and the problem file sentence based on them.
If Fan is correct, the smallest open case is $q = 81$, $30 \le k \le 53$, as
`2026-12-03-codex-wave-mds.md` already said.

Second, it proves in Lean 4, kernel-checked against the exact frozen predicate
`IsLinearMDSCode`, three classical facts:
- Bose's theorem ($k = 3$, $q$ odd $\Rightarrow n \le q+1$);
- MDS duality;
- puncturing.

From these the frozen `Statement`'s conclusion follows for $k \in \{2, 3\}$ (all $q$) and for
$k = q - 1$ ($q$ odd). The full `Statement` follows for every field of order $q \le 5$. The
previous Lean coverage was $k = 2$, $k = 3$ with $q$ even, and $q \le 4$.

## Approach

**Direct attempt.** The conjecture is open in general. In this repository the live frontier is
the odd non-prime middle band, which starts at $q = 81$, $30 \le k \le 53$ (once $q = 27$ is
correctly marked as settled). The prior files already document where Fan's determinant method
stops at $q = 81$, $k = 30$ (`2026-12-03-codex-attack-mds.md`,
`2026-12-03-codex-wave-mds.md`). They also restrict the stabilizer of a putative 83-arc. I
found no new handle on an unrestricted 83-arc within budget (see Dead ends).

**Fallback (small and fully proved).** The repository's certificate
`Known/Certificates/MdsConjecture.lean` lists two gaps under "Not certified":
- Segre/Bose for $k = 3$, $q$ odd;
- any use of duality.

Closing them in Lean extends the machine-checked part of the frozen `Statement` from $q \le 4$
to $q \le 5$. It also adds three reusable tools on the frozen predicate:
- duality, $[n,k] \to [n,n-k]$;
- puncturing, $[n,k] \to [m,k]$ for $k \le m \le n$;
- the "no tangents at length $q+2$" lemma.

## Claims

1. **[proved]** (literature; secondary sources) The MDS conjecture is verified for
   $q \le 27$ by computer (Chao–Kaneta, Discrete Math. 226 (2001) 377–385). This is stated
   verbatim in Ball–Weiner, IFG §2.5: "Chao and Kaneta have verified by computer that the
   conjecture holds for q ≤ 27". Fan v2 §6 states: "For q=27, every arc in PG(N,27) has at
   most 28 points for 2⩽N⩽25; see [CK01] and the summary [HS01, Table 3.7]." I did not read
   the primary CK01 paper. Combined with Ball (2012) for primes and Fan (unrefereed) for its
   range, the first unsettled field is $q = 81$, band $30 \le k \le 53$.
2. **[proved]** (Lean: `tangent_free`) In a linear $[q+2, 3, q]_q$ MDS code, every codeword
   with a zero coordinate has a second zero coordinate.
3. **[proved]** (Lean: `no_hyperoval_odd`, `bose_odd`; Bose 1947) Over a field of odd order
   $q$, a linear $[n,3,n-2]_q$ MDS code has $n \le q+1$.
4. **[proved]** (Lean: `dual_isLinearMDSCode`) If `IsLinearMDSCode F n k` and $k \le n$, then
   `IsLinearMDSCode F n (n-k)`.
5. **[proved]** (Lean: `puncture`, `puncture_le`) If `IsLinearMDSCode F n k` and
   $k \le m \le n$, then `IsLinearMDSCode F m k`.
6. **[proved]** (Lean: `qm1_odd`) Over a field of odd order $q \ge 3$, a linear
   $[n, q-1]_q$ MDS code has $n \le q+1$.
7. **[proved]** (Lean: `statement_of_k_two_three_or_qm1_odd`, `statement_of_card_le_five`)
   The conclusion of the frozen `Statement` holds:
   - for $k \in \{2,3\}$ over every finite field;
   - for $k = q-1$ over every field of odd order;
   - in all admissible dimensions for every field with $q \le 5$.

None of Claims 2–7 is new mathematics. Their novelty is only as machine-checked statements about
the frozen predicate.

## Details

Lean module: `lean/InfoTheory/PaperProofs/MdsBoseDuality.lean`. It imports the existing
certificate, using its `eq_zero_of_vanish`, `restrict_surjective`, `bush_bound` and
`statement_of_k_two_or_three_even`. It has no `sorry` and no `native_decide`, and it ends with
a `run_cmd` guard that allows only `propext`, `Classical.choice` and `Quot.sound`.

**Claim 2 (coding form of "a $(q+2)$-arc has no tangents").** Fix a zero $i$ of $v$ and another
coordinate $b$. If $v_b = 0$ we are done. Otherwise normalize $u = v/v_b$, so that $u_i = 0$
and $u_b = 1$.

For each of the $q$ coordinates $j \notin \{i,b\}$, let $g_j \in V$ be the unique codeword
with $(g_j)_i = 0$, $(g_j)_b = 1$, $(g_j)_j = 0$. Any three coordinates form an information
set, so $g_j$ exists and is unique. Fix a third coordinate $c$.

The map $j \mapsto (g_j)_c \in \mathbb F_q$ is injective:
- If $(g_j)_c = (g_{j'})_c$, then $g_j = g_{j'}$, because they agree on $\{i,b,c\}$.
- If moreover $j \ne j'$, that codeword would have three zeros, which contradicts weight
  $\ge q$.

Since $j$ ranges over $q$ coordinates and $|\mathbb F_q| = q$, the map is bijective. So some
$g_j$ agrees with $u$ at $c$, hence everywhere, and $j$ is a second zero of $v$.

**Claim 3 (Bose's parity argument).** By the Bush bound $n \le q+2$, so suppose $n = q+2$.
Let $W = \{u \in V : u_a = u_b = 1\}$ for two fixed coordinates $a \ne b$. Each coordinate
$j \notin \{a,b\}$ is a zero of exactly one $u \in W$, by the information-set property for
$\{a,b,j\}$. Coordinates $a$ and $b$ are zeros of no $u \in W$. Hence
$\sum_{u\in W} \#\mathrm{zeros}(u) = n-2 = q$.

Every $u \in W$ is nonzero, so it has at most 2 zeros. By Claim 2 it has 0 or 2 zeros. The
sum is therefore even, which contradicts $q$ odd. This is the coding translation of
"the lines through an external point pair up the points of a hyperoval".

**Claim 4 (duality).** Write $n = k+m$ and let $g_1,\dots,g_k \in V$ be the codewords whose
restriction to the first $k$ coordinates is the standard basis. These exist and span $V$ by
the information-set property. Define $L : \mathbb F^n \to \mathbb F^k$ by
$(Lw)_j = \sum_i (g_j)_i w_i$.

- $L$ is onto: $L(t, 0) = t$.
- So $\dim \ker L = n-k$, and $\ker L$ is exactly the orthogonal complement of $V$.
- Suppose $0 \ne w \in \ker L$ had support of size $\le k$. Extend the support to a $k$-set
  $T$ and pick $v \in V$ with $v|_T = \delta_{i_0}$ for some $i_0 \in \mathrm{supp}(w)$. Then
  $0 = \sum_i v_i w_i = w_{i_0} \ne 0$, a contradiction.
- Hence the weight of $w$ is $\ge k+1 = n-(n-k)+1$.

**Claim 5.** Deleting the last coordinate is injective on $V$ when $k \le n-1$, because nonzero
weights are $\ge 2$. It lowers each weight by at most 1. Then induct.

**Claim 6.** If $n \ge q+2$, puncture to length $q+2$ (Claim 5). Then dualize to a
$[q+2, 3]$ MDS code (Claim 4). That contradicts Claim 3.

**Claim 7.** For $q \le 4$ only $k = 2$, and $k = 3$ with $q = 4$, are admissible; the Bush
bound covers both. For $q = 5$ the admissible dimensions are $k = 2$ (Bush), $k = 3$ (Claim 3)
and $k = 4 = q-1$ (Claim 6).

## Verification

- `cd lean && lake build InfoTheory.PaperProofs.MdsBoseDuality`: success, no warnings in the
  module.
- `lake env leanchecker InfoTheory.PaperProofs.MdsBoseDuality`: exit 0.
- The `run_cmd` axiom guard passes for all nine exported theorems.
- Claim 1 was checked against the Ball–Weiner IFG PDF (author copy,
  `web.mat.upc.edu/simeon.michael.ball/IFG.pdf`, version dated 5 Sept. 2011, §2.5, p. 22) and
  against Fan arXiv:2610.03740v2 HTML, §6 and bibliography entry [CK01].
- The Ball–Lavrauw survey (author copy `expositoryarcs.pdf`) does **not** mention CK01. That
  explains why the 2026-12-05 search missed it.
- The primary CK01 paper and Hirschfeld–Storme Table 3.7 were not read.
- No independent reviewer yet.

**Novelty check.** I grepped `lean/InfoTheory/{Known,Bridge,PaperProofs}` and Mathlib for MDS
duality, Bose's theorem and puncturing on `IsLinearMDSCode`. There were none: the certificate
file lists Segre/Bose as "Not certified", and Mathlib has no MDS-code theory. The mathematics is
classical: Bose 1947; MacWilliams–Sloane, Ch. 11, Thm 2 for duality.

## Dead ends

- **Elementary $k = q-1$ for even $q$.** The `Statement` requires $n \le q+2$ there. Duality
  turns a $[q+3, q-1]$ code into a $(q+3)$-arc in $\mathrm{PG}(3,q)$. Projecting from an arc
  point only gives a hyperoval, which exists in even characteristic, so no contradiction
  arises. The known proof needs the Casse–Glynn analysis of $k = 4$. Not formalized.
- **Extending the parity argument to $k = 4$, $q$ odd** (this would give all of $q = 7$). In a
  $[q+2, 4, q-1]$ code, fix two coordinates $i, j$. The $q$ other coordinates lie on the $q+1$
  "planes through the line $ij$", at most one per plane. So exactly one plane through every
  secant line contains no further arc point. There is no forced pairing and hence no parity
  contradiction. The classical proof that a $(q+2)$-arc in $\mathrm{PG}(3,q)$ does not exist
  for $q$ odd goes through Segre's theorem (every oval is a conic). That is far beyond a
  counting argument.
- **Unrestricted 83-arc in $\mathrm{PG}(k-1, 81)$, $30 \le k \le 53$.** I reviewed the gap in
  Fan's Theorem 4.2 at $k = 30$ recorded in `2026-12-03-codex-wave-mds.md`: the projected arc
  has 81 points against the required 82. I only rechecked this arithmetic, not Fan's proof. I
  found no substitute. The stabilizer restrictions in
  `2026-12-03-codex-attack-mds.md` assume a nontrivial symmetry that the frozen statement does
  not provide.
- **The $q = 27$ stabilizer table** of `2026-12-05-claude-opus-5-5-q27-band-status.md` is
  mathematically fine but moot, because $q = 27$ is settled by computer (Claim 1).

## References

- Prior attempts:
  - `2026-11-28-claude-opus-5-5-2026-preprints.md`;
  - `2026-12-02-codex-open-codes.md`;
  - `2026-12-03-codex-attack-mds.md`;
  - `2026-12-03-codex-wave-mds.md`, which had already flagged Chao–Kaneta;
  - `2026-12-05-claude-opus-5-5-q27-band-status.md`, corrected in place.
- R. C. Bose, Sankhyā 8 (1947) 107–166.
- S. Ball and Zs. Weiner, *An Introduction to Finite Geometry*, author copy dated 5 Sept. 2011,
  §2.5.
- J. M. Chao and H. Kaneta, "Classical arcs in PG(r,q) for 23 ≤ q ≤ 29", Discrete Math. 226
  (2001) 377–385. Cited via Ball–Weiner and Fan; not read.
- J. W. P. Hirschfeld and L. Storme, "The packing problem in statistics, coding theory and
  finite projective spaces: update 2001", Table 3.7. Cited via Fan; not read.
- X. Fan, arXiv:2610.03740v2 (2026), §6. Unrefereed.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 11.
- S. Ball and M. Lavrauw, "Arcs in finite projective spaces", EMS Surv. Math. Sci. 6 (2019).
