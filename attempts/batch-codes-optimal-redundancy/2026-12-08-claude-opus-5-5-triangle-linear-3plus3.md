---
problem: batch-codes-optimal-redundancy
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The prior attempt `2026-12-06-claude-opus-5-5-plane-line-arrays.md` showed that the 3+3 request
(three copies each of two points $P,Q$) is the hard case for planar line arrays.
- With 4 directions it is unservable at $p=11,13$ (SAT, about 40 and 90 minutes).
- With 5 directions one instance at $p=11$ is servable, which took a one-hour SAT run.

Here I give a **structured construction** that reduces the 3+3 request to one **$\mathbb F_2$-linear
system**. The construction has three ingredients:
- a "triangle" recovery (Claim 1);
- a global-parity complement recovery whose correctness is a parity identity (Claim 2);
- an extra line pattern $E$ found by Gaussian elimination.

Exact linear algebra plus an independent check of the explicit recovery sets shows that, in the
5-direction array $\mathcal C(p,5)$, **every** 3+3 request ($P\ne Q$ anywhere) is servable for
every prime $5\le p\le 113$. That is all positions, including $PQ$ along a stored direction, and
each case takes seconds. In the 4-direction array the same scheme works when $PQ$ is a stored
direction and fails for every non-stored $PQ$ direction at every tested prime ($5\le p\le 23$). This
matches the earlier UNSAT results. The $O_k(\sqrt n)$ question for $k\ge6$ remains open.

## Approach

A recovery of $x_T$ in a line array is a set of line parities $A$, an optional global parity $g$,
and the data positions where $\mathrm{cov}_A+g+\delta_T$ is odd. Recoveries are compatible iff
their line sets are disjoint and no point is odd in two of them. With only finitely many lines per
recovery, every crossing of two lines from different recoveries must be at a point where one
recovery has even coverage. A depth-limited SAT search over such "finite" configurations
(`code/finite_config_search.py`, needs `pycryptosat`) found the 3+2 configuration of Claim 1 immediately. It found no
finite 3+3 configuration at depth 2 for $c=5$ (Dead ends).

The key observation is about the sixth recovery. If it uses $g$ together with the complements of
an *even* number of full classes, its data set is co-finite. Its compatibility with the other
three recoveries is then automatic except at $P$ and $Q$ (Claim 2). What remains is a linear
condition on one extra line set $E$.

## Claims

Notation: $\mathcal C(p,c)$ is as in the 2026-12-06 attempt. It has data on $\mathbb F_p^2$, one
parity per line in the first $c$ classes of the list $(0,1),(1,0),(1,1),(1,2),(1,3)$, and a global
parity $g$. $L_k(X)$ is the class-$k$ line through $X$.

1. **[proved] (Triangle lemma: 3+2 without global parity.)** Let $c\ge3$, let $a,b,c$ be distinct
   stored classes, and let $P\ne Q$ with $PQ$ not in class $a$, $b$ or $c$. Put
   - $S_a=L_a(Q)$;
   - $V_b=S_a\cap L_b(P)$ and $V_c=S_a\cap L_c(P)$;
   - $S_c=L_c(V_b)$, $S_b=L_b(V_c)$ and $V_a=S_b\cap S_c$.

   Then the following five recoveries are pairwise disjoint:
   - $\{x_P\}$;
   - $A_1=L_b(P)$, with data $A_1\setminus\{P\}$;
   - $A_2=L_c(P)$, with data $A_2\setminus\{P\}$;
   - $\{x_Q\}$;
   - $B_1=\{S_a,S_b,S_c\}$, with data $(S_a\cup S_b\cup S_c)\setminus\{V_a,V_b,V_c,Q\}$.

   So $3\times P+2\times Q$ is served, and the global parity is not used.
2. **[proved] (Reduction of 3+3 to a linear system.)** Keep the setting of Claim 1 with $c\ge4$,
   and let $D$ be the union of the data sets of $A_1,A_2,B_1$. Suppose there is a set $E$ of
   stored lines, disjoint from the five lines of $A_1,A_2,B_1$, such that $\mathrm{cov}_E$ is
   - odd at $P$ and at $Q$;
   - even at every point of $D$.

   Then $3\times P+3\times Q$ is servable in $\mathcal C(p,c)$. Pick a set $T$ of 4 classes
   containing $a,b,c$. The sixth recovery $B_2$ (for $Q$) consists of:
   - $g$;
   - every class-$T$ line not among the lines of $A_1,A_2,B_1,E$;
   - the lines of $E$ in classes outside $T$;
   - the data positions forced by parity.

   By the Fredholm alternative over $\mathbb F_2$, $E$ exists iff there is no point set
   $Y\subseteq D\cup\{P,Q\}$ that contains exactly one of $P,Q$ and meets every line outside
   $A_1\cup A_2\cup B_1$ in an even number of points.
3. **[proved; finite computation with explicit, independently verified certificates]** In
   $\mathcal C(p,5)$, for every prime $5\le p\le 113$ and **every** pair $P\ne Q$, some choice of
   $(a,b,c)$ makes Claims 1–2 apply with a solvable system. So $3\times P+3\times Q$ is
   servable. Up to translations and dilations, which preserve every class, there are $p+1$ cases,
   one per direction of $PQ$; all $p+1$ were checked for each $p$. For each case the code
   - builds the six coordinate sets explicitly;
   - checks that they are pairwise disjoint;
   - checks that the XOR of each set's generator columns is exactly $e_{\text{target}}$.

   This includes the request $3\times(0,0)+3\times(1,10)$ at $p=11$, which took about 3500 s of
   SAT in the 2026-12-06 attempt.
4. **[numerical]** For $c=4$ (directions $(0,1),(1,0),(1,1),(1,2)$) the Claim-2 system is
   - solvable for some $(a,b,c)$ whenever $PQ$ is a stored direction;
   - unsolvable for every $(a,b,c)$ and every non-stored $PQ$ direction, at all primes
     $5\le p\le 23$.

   This does not prove that $\mathcal C(p,4)$ fails. At $p=5,7$ other recoveries serve these
   requests (2026-12-06 attempt, Claim 2). It is consistent with the UNSAT results at
   $p=11,13$ and locates the difference between 4 and 5 directions: with 4 classes, the
   parity-correcting pattern $E$ must live in the same 4 classes as the base configuration.
5. **[conjectural]** For every prime $p\ge5$ and every $P\ne Q$, the Claim-2 system for
   $\mathcal C(p,5)$ is solvable for some $(a,b,c)$. Equivalently, no odd witness $Y$ of the kind
   in Claim 2 exists. This would settle the 3+3 class of the conjecture
   "$\mathcal C(p,5)$ is a 6-batch code" (2026-12-06 attempt, Claim 6) for all $p$.

## Details

**1.**
- *The triangle is well defined.* $V_b\ne V_c$, because $L_b(P)\cap L_c(P)=\{P\}$ and
  $P\notin S_a$.
- *The triangle is non-degenerate.* Its three sides are in distinct classes. If $V_a=V_b$, then
  $S_b$ would meet $S_a$ in both $V_b$ and $V_c$.
- *Coverage of $B_1$ at $Q$ is 1.* $Q\in S_a$, and $Q\ne V_b,V_c$ because $PQ\notin\{b,c\}$.
- *$P$ is not on $B_1$.* $P\notin S_a$. $S_b\parallel A_1$ and $S_b\ne A_1$, since
  $V_c\in A_2\setminus\{P\}$ is not on $A_1$. Symmetrically $S_c\ne A_2$.
- *Crossings are harmless.* $A_1$ meets $S_a$ and $S_c$ only at $V_b$, where $B_1$ has coverage
  2. $A_1\parallel S_b$. Symmetrically, $A_2$ meets $B_1$ only at $V_c$, and $A_2\parallel S_c$.
  $A_1\cap A_2=\{P\}$, the common target, which is in neither data set.
- *$Q$ is in no $A_i$*, because $PQ$ is not in class $b$ or $c$.

So the data sets listed are pairwise disjoint and avoid $P$ and $Q$. The line sets are distinct,
since $A_1\ne S_b$ and $A_2\ne S_c$. ∎

**2.** Let $\mathrm{Virt}$ be the lines of $A_1,A_2,B_1$ together with the class-$T$ lines of
$E$, and let $v(X)$ be the number of lines of $\mathrm{Virt}\cup E$ through $X$. Since $|T|=4$, the
coverage of $B_2$ at $X$ is
$$1+\sum_{k\in T}\bigl(1-[L_k(X)\in\mathrm{Virt}]\bigr)+\sum_{k\notin T}[L_k(X)\in E]\equiv 1+v(X),$$
so $h_{B_2}(X)=1+v(X)+\delta_Q(X)$. Also
$v=\mathrm{cov}_{A_1}+\mathrm{cov}_{A_2}+\mathrm{cov}_{B_1}+\mathrm{cov}_E$.

- *At $X\notin\{P,Q\}$ where one of $A_1,A_2,B_1$ is odd.* By Claim 1 the other two are even
  there. The hypothesis gives $\mathrm{cov}_E(X)$ even, so $v(X)$ is odd and $h_{B_2}(X)=0$.
- *At $X\notin\{P,Q\}$ where all three are even.* Only $B_2$ can be odd there, which is harmless.
- *At $P$.* $v(P)=1+1+0+\mathrm{cov}_E(P)\equiv1$, so $h_{B_2}(P)=0$.
- *At $Q$.* $v(Q)=0+0+1+\mathrm{cov}_E(Q)\equiv0$, so $h_{B_2}(Q)=0$.

$B_2$ uses $g$, class-$T$ lines outside $\mathrm{Virt}$, and non-$T$ lines of $E$. None of these is
used by $A_1,A_2,B_1$, whose lines all lie in $\mathrm{Virt}$ and in classes $a,b,c\in T$. Hence
the six recoveries $\{x_P\},A_1,A_2,\{x_Q\},B_1,B_2$ are disjoint.

The witness statement is the standard solvability criterion for $Mx=b$ over $\mathbb F_2$. Here
- rows are the points of $D\cup\{P,Q\}$;
- columns are the allowed lines;
- $b$ is the indicator of $\{P,Q\}$. ∎

**3–4.** Code is in `code/`, run with Python 3 and no third-party packages.
- `three_three_linear.py` builds the configuration and solves the system by bitset Gaussian
  elimination.
- `three_three_verify.py` rebuilds the six recoveries as coordinate sets of $\mathcal C(p,5)$ and
  asserts disjointness and the exact column-XOR identity.
- `three_three_sweep.py N` runs all primes $5\le p\le N$, all $p+1$ directions of $PQ$, with
  $P=(0,0)$ and $Q=(1,s)$ or $(0,1)$. The log is `three_three_sweep_113.log`; every line reports
  no unserved direction. The full run takes a few minutes.
- `c4_scheme.log` holds the $c=4$ feasibility table.

Why the case list is complete: the maps $X\mapsto\lambda X+t$ preserve every parallel class. So
any pair $(P,Q)$ maps to $P=(0,0)$ with $Q=(1,s)$ or $Q=(0,1)$.

## Verification

The SAT solver was not used in Claim 3. Every certificate is an explicit list of coordinates,
checked by direct column XOR in `three_three_verify.py`, which does not reuse the derivation. The
sweep covers all $p+1$ direction classes for each prime up to 113. As a cross-check, the
$c=4$ scheme is infeasible exactly on the requests that 2026-12-06 Claim 4 found UNSAT. No
independent human review. Nothing here is formalized in Lean. The Lean `Statement` is unaffected:
this is a single request class for one code family.

## Dead ends

- **Finite configurations for 3+3 without a co-finite recovery.** I searched with SAT
  (CryptoMiniSat with XOR clauses) over all lines through $P$, $Q$ and their pairwise
  intersections (depth-2 pool: 70 lines, 1140 multipoints, $p=1009$, $s=7$). There is no 3+3
  solution, with or without $g$ used as a complement of one or more classes. A dimension count
  explains this, at the level of a heuristic. Each concurrency costs one parameter and resolves at
  most $8/3$ crossing pairs per parameter. Cross-recovery crossing pairs grow quadratically in
  the number of lines. The co-finite $g$-recovery of Claim 2 sidesteps the count.
- **A $g$-recovery complementing an odd number of classes** has a finite data set. One checks
  that it cannot share any line with another recovery, so it is no stronger than a $g$-free
  recovery.
- **A general proof of Claim 5.** I could not show that no odd witness $Y$ exists for every $p$.
  The obstruction mixes $\mathbb F_2$-valued functions with $\mathbb F_p$-geometry. The five
  data lines form a rigid configuration: two parallel pairs, the triple point $V_b$ (and $V_c$),
  and $V_a$. The class $d,e$ projections of $Y$ vanish identically, and the class $a,b,c$
  projections vanish off the used lines. That is a discrete-tomography "switching component"
  question I did not resolve.

## References

- Prior attempts:
  - `2026-12-06-claude-opus-5-5-plane-line-arrays.md`: the code family; Claims 4–6 give the
    3+3 obstruction at $c=4$ and the $c=5$ conjecture.
  - `2026-12-03-codex-attack-batch.md` and `2026-12-03-codex-wave-batch.md`: 3+3 obstructions
    in ternary arrays. Copies of lines help there, which the $g$-complement trick here mimics:
    the sum of a class equals $g$.
  - `2026-12-02-codex-open-codes.md`.
- H. Asi and E. Yaakobi, "Nearly optimal constructions of PIR and batch codes," IEEE Trans. Inf.
  Theory 65(2), 2019 (arXiv:1701.07206). Only as summarized in the prior attempts; not re-read.
- **Novelty check.** I made no new literature search; I relied on the references and searches
  recorded in the problem file and prior attempts. Those report no treatment of the planar
  fixed-direction binary family at these parameters. The triangle recovery and the even-class
  complement are elementary, and may well appear implicitly in array-code constructions. I claim
  novelty only for their use to reduce the planar 3+3 request to a linear system, and for the
  resulting verification.
