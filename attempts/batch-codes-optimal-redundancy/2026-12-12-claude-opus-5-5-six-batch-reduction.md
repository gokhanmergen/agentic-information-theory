---
problem: batch-codes-optimal-redundancy
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The earlier attempt `2026-12-06-claude-opus-5-5-plane-line-arrays.md` (Claim 6) conjectured
that the 5-direction planar array $\mathcal C(p,5)$ is a 6-batch code. This array has data on
$\mathbb F_p^2$, one XOR parity per line in 5 parallel classes, and a global parity, so its
redundancy is $5p+1$.

**Main result.** For every prime $p\ge5$, I prove that $\mathcal C(p,5)$ serves every
6-request of every multiplicity type except $3+3$ (three copies each of two points). So:

> $\mathcal C(p,5)$ is a 6-batch code $\iff$ every $3+3$ request is servable.

The proofs use four ingredients:
- explicit line recoveries;
- the triangle lemma of `2026-12-08-claude-opus-5-5-triangle-linear-3plus3.md`;
- a new **reading identity** for recoveries that use the global parity as the complement of
  an even number of classes (Claim 1);
- an exact rational computation for one collinear sub-case.

The $3+3$ class was certified for $5\le p\le113$ by the 2026-12-08 attempt. I extended that
sweep to $p\le199$. This gives a corollary: $\mathcal C(p,5)$ is a binary linear 6-batch code
for every prime $5\le p\le199$, so $r_B(n,6)\le5p+1$ whenever $n\le p^2$ for such $p$.

The asymptotic question stays open. The conjecture "$r_B(n,6)=O(\sqrt n)$ via
$\mathcal C(p,5)$" now rests **only** on the $3+3$ linear system (2026-12-08, Claim 5).

## Approach

For $k=6$ there are 11 multiplicity types:
$6,\ 5{+}1,\ 4{+}2,\ 4{+}1{+}1,\ 3{+}3,\ 3{+}2{+}1,\ 3{+}1{+}1{+}1,\ 2{+}2{+}2,\ 2{+}2{+}1{+}1,\ 2{+}1^4,\ 1^6$.

Most types are served by singletons and lines through the requested points. There are only
5 classes, so I check that a free class always remains. Three types need more:
- **2+2+1+1 when all five directions are blocked.** Handled by reading one requested point
  through the line joining it to the other.
- **4+2 when the direction $PQ$ is not stored.** This is where the global parity enters. The
  reading identity (Claim 1) shows that the same complement trick that needs a non-trivial
  correction set $E$ for $3+3$ works with $E=\varnothing$ for $4+2$: both multiplicities are
  even.
- **3+2+1.** The triangle lemma applies, and a counting argument chooses the triangle so that
  it avoids the single point. One collinear sub-case needs an exact computation over
  $\mathbb Q$.

## Claims

Notation follows the 2026-12-06 and 2026-12-08 attempts.
- $\mathcal C(p,5)$ uses the classes $W=\{(0,1),(1,0),(1,1),(1,2),(1,3)\}$ (slopes
  $\infty,0,1,2,3$) and the global parity $g$.
- $L_k(X)$ is the class-$k$ line through $X$.
- $\mathrm{dir}(X,Y)\in\{0,\dots,4\}\cup\{\text{unstored}\}$ is the class of the line $XY$.
- A *line recovery* $L_k(X)$ for $X$ reads the parity of $L_k(X)$ and the data $L_k(X)\setminus\{X\}$.
- $\{x_X\}$ is the *singleton* recovery.

Throughout, $p\ge5$ is prime, so the five slopes are distinct.

1. **[proved] (Reading identity.)** Consider a $k$-request with multiplicity function
   $m:\mathbb F_p^2\to\mathbb N$, and let $T$ be a set of classes with $|T|$ even. Suppose
   - $k-1$ pairwise compatible recoveries $F_1,\dots,F_{k-1}$ use only lines in classes of $T$
     (each $F_i$ is a set of lines plus the data positions forced by parity);
   - the last recovery $G$ consists of $g$, all class-$T$ lines outside
     $\mathrm{Virt}=\bigcup_iF_i\cup(E\cap T)$, the lines of $E$ outside $T$, and its forced
     data. Here $E$ is any set of lines disjoint from $\bigcup_i F_i$.

   Let $e(X)$ be the number of lines of $E$ through $X$, mod 2. If the $k$ data sets are
   pairwise disjoint, then every point $X$ is read as data by exactly one recovery when
   $e(X)\equiv m(X)\pmod 2$, and by none otherwise. Moreover, **given compatible
   $F_1,\dots,F_{k-1}$, the recovery $G$ is compatible with all of them iff, at every point
   $X$ read by some $F_i$, $e(X)=0$ if $X$ is unrequested and $e(X)\equiv m(X)$ if $X$ is
   requested.** In particular:
   - with $E=\varnothing$, every unrequested point is read exactly once;
   - with $E=\varnothing$, a requested point is read iff its multiplicity is even.
2. **[proved] (4+2.)** $4\times P+2\times Q$ is servable in $\mathcal C(p,5)$ for all $P\ne Q$.
3. **[proved] (Easy types.)** Every request of type $1^6$, $2{+}1^4$, $3{+}1^3$, $4{+}1{+}1$,
   $5{+}1$, $6$, $2{+}2{+}2$ or $2{+}2{+}1{+}1$ is servable in $\mathcal C(p,5)$. For
   $2{+}2{+}1{+}1$ this includes the fully blocked placements, where
   $\{\mathrm{dir}(PQ),\mathrm{dir}(PR),\mathrm{dir}(PS),\mathrm{dir}(QR),\mathrm{dir}(QS)\}$ is
   the set of all five classes. None of these types uses $g$.
4. **[proved] (3+2+1.)** Every request $3\times P+2\times Q+1\times R$ is servable in
   $\mathcal C(p,5)$ without $g$.
5. **[proved] (Reduction.)** For every prime $p\ge5$, $\mathcal C(p,5)$ is a binary linear
   6-batch code of dimension $p^2$ and redundancy $5p+1$ iff every request
   $3\times P+3\times Q$ ($P\ne Q$) is servable.
6. **[proved; finite computation with explicit, independently verified certificates]** For
   every prime $5\le p\le199$, $\mathcal C(p,5)$ is a 6-batch code. Hence, by shortening,
   $r_B(n,6)\le5p+1$ for every $n\le p^2$ with $p$ such a prime. For example,
   $r_B(n,6)\le 5\lceil\sqrt n\,\rceil_{\rm prime}+1$ for all $n\le 199^2=39601$, where
   $\lceil\cdot\rceil_{\rm prime}$ is the least prime $\ge\max(5,\cdot)$.
7. **[proved] (Why $3+3$ is the hard class.)** In the shape of Claim 1, a $3+3$ solution
   reads $x_P$ (respectively $x_Q$) iff $e(P)$ (respectively $e(Q)$) is odd. So there are two
   options:
   - use singletons, which forces a correction set $E$ that is odd at both $P$ and $Q$ and
     even on all finite data. This is the 2026-12-08 $E$-system.
   - take $E=\varnothing$, in which case no recovery at all may read $x_P$ or $x_Q$.

   By contrast, $4+2$ admits $E=\varnothing$ *with* singletons, because both multiplicities
   are even. This parity mismatch is the precise reason the $g$-complement trick is free for
   $4+2$ and costly for $3+3$.
8. **[conjectural]** Unchanged from 2026-12-08 Claim 5: for every prime $p\ge5$ and $P\ne Q$,
   the $3+3$ linear system is solvable for some triangle $(a,b,c)$. By Claim 5 this would give
   $r_B(n,6)\le(5+o(1))\sqrt n$ for all $n$ (via prime gaps and shortening), hence
   $r_B(n,6)=\Theta(\sqrt n)$, the $k=6$ case of the open question.

## Details

**1. Reading identity.** Write $f_i(X)$ for the parity of the number of $F_i$-lines through
$X$, and $t_i$ for the target of $F_i$. The forced data are $d_i=f_i+\delta_{t_i}$.

Since $|T|$ is even, the line coverage of $G$ at $X$ is
$$1+\sum_{k\in T}\bigl(1-[L_k(X)\in\mathrm{Virt}]\bigr)+\#\{\ell\in E\setminus T:X\in\ell\}\equiv 1+\sum_if_i(X)+e(X).$$
The finite recoveries use distinct lines, all in $T$, so the parity of the number of their
lines through $X$ is $\sum_if_i(X)$. Hence $d_G=1+\sum_if_i+e+\delta_{t_G}$, and summing,
$$\sum_i d_i+d_G\equiv 1+e+\textstyle\sum_{\text{all }k\text{ targets}}\delta_t=1+e+m \pmod 2.$$
If the data sets are pairwise disjoint, the left side counts (mod 2, and exactly, since the
count is 0 or 1) the recoveries reading $X$. So $X$ is read iff $e(X)\equiv m(X)$.

For the compatibility criterion, take $X$ read by some $F_i$. Then $\sum_id_i(X)=1$, and
$d_G(X)=0$ iff $1+e(X)+m(X)\equiv1$. At an unrequested $X$ this means $e(X)=0$; at a requested
$X$ it means $e(X)\equiv m(X)$. At any $X$ read by no $F_i$, reading by $G$ is harmless. ∎

**2. 4+2.** There are two cases.
- *$\mathrm{dir}(PQ)=j_0$ is stored.* Let $\ell=L_{j_0}(P)=L_{j_0}(Q)$. Use the four line
  recoveries $L_k(P)$, $k\ne j_0$, together with $\{x_Q\}$ and the line recovery $\ell$ for
  $Q$, which reads $x_P$. The lines through $P$ meet each other and $\ell$ only at $P$. $P$ is
  their common target and is read only by $\ell$. They avoid $Q$, since $k\ne j_0$.
- *$\mathrm{dir}(PQ)$ is unstored.* Take any three classes $a,b,c$. The triangle lemma
  (2026-12-08, Claim 1) gives compatible recoveries $\{x_P\}$, $A_1=L_b(P)$, $A_2=L_c(P)$,
  $\{x_Q\}$ and the triangle $B_1$ for $Q$, all in classes $a,b,c$. Let
  $T=\{a,b,c,d\}$ and $E=\varnothing$, and let $G$ (target $P$) be $g$ plus all class-$T$
  lines except the five used ones. Apply Claim 1 with $m(P)=4$ and $m(Q)=2$:
  - $e=0$ vanishes on all finite data;
  - at the requested points read by finite recoveries ($P$ by $\{x_P\}$, $Q$ by $\{x_Q\}$),
    $e=0\equiv m$.

  So $G$ is compatible, and the six recoveries serve $4P+2Q$. ∎

**3. Easy types.** Let $X\ne Y$ be requested points. The line $L_k(X)$ contains $Y$ iff
$k=\mathrm{dir}(X,Y)$, so each other requested point *blocks* at most one class at $X$. Two
line recoveries through the same target meet only at the target. Two distinct parallel lines
are disjoint.
- $1^6$: singletons.
- $m{+}1^{6-m}$ with $m\ge2$: use $\{x_P\}$ and $m-1$ line recoveries through $P$ in
  unblocked classes, plus the singletons. At most $6-m$ classes are blocked, and
  $5-(6-m)\ge m-1$.
- $6$: $\{x_P\}$ and all 5 lines through $P$.
- $2{+}2{+}2$ ($P,Q,R$): at most 3 classes are blocked by the three pairwise directions. Pick a
  free class $k$ and use $L_k(P),L_k(Q),L_k(R)$, which are distinct and parallel, plus the
  three singletons.
- $2{+}2{+}1{+}1$ ($P,Q$ doubled; $R,S$ single), with
  $B=\{\mathrm{dir}(PQ),\mathrm{dir}(PR),\mathrm{dir}(PS),\mathrm{dir}(QR),\mathrm{dir}(QS)\}$.
  - If some class $k\notin B$, use $L_k(P)$ and $L_k(Q)$ (parallel and distinct) and the four
    singletons.
  - Otherwise the five directions are distinct and equal all five classes. In particular
    $j_0=\mathrm{dir}(PQ)$ is stored. Use $\{x_P\},\{x_R\},\{x_S\}$, the line recovery
    $\ell=L_{j_0}(P)$ for $P$ (it reads $x_Q$, and avoids $R,S$), and the two line
    recoveries $L_{\mathrm{dir}(PR)}(Q)$ and $L_{\mathrm{dir}(PS)}(Q)$ for $Q$. These two
    classes differ from $j_0$, $\mathrm{dir}(QR)$ and $\mathrm{dir}(QS)$, so the lines avoid
    $P,R,S$. They meet $\ell$ and each other only at $Q$, their target, and $Q$ is read only
    by $\ell$. ∎

**4. 3+2+1.** There are three cases. Write $x=\mathrm{dir}(PR)$ and $y=\mathrm{dir}(QR)$.

- **Case A: $j_0=\mathrm{dir}(PQ)$ stored, $R\notin\ell=L_{j_0}(P)$.** Use three line
  recoveries $L_k(P)$ with $k\notin\{j_0,x\}$ (at least 3 such classes), $\{x_Q\}$, the line
  recovery $\ell$ for $Q$ (it reads $x_P$; $R\notin\ell$), and $\{x_R\}$. Compatibility is as
  in Claim 2.
- **Case B: $\mathrm{dir}(PQ)$ unstored.** Use the triangle lemma with $\{x_R\}$ added.

  *What has to be avoided.* The data of the five recoveries lie on
  $A_1=L_b(P)$, $A_2=L_c(P)$, $S_a=L_a(Q)$, $S_c=L_c(V_b)$ and $S_b=L_b(V_c)$, where
  $V_b=S_a\cap A_1$ and $V_c=S_a\cap A_2$; the only point of these lines that is not read is
  $V_a=S_b\cap S_c$. So we need:
  - $x\notin\{b,c\}$;
  - $a\ne y$;
  - $R\notin(S_b\cup S_c)\setminus\{V_a\}$.

  Note $x\ne y$ when both are stored, since otherwise $P,Q,R$ would be collinear in a stored
  direction, contradicting that $\mathrm{dir}(PQ)$ is unstored.

  *Choosing $a$.* Take $a=x$ if $x$ is stored, and otherwise any $a\ne y$. Then $a\ne y$, and
  $b,c$ range over the 4 classes $\ne a$, none equal to $x$.

  *Counting killed pairs.* Of the 6 pairs $\{b,c\}$, the pair is killed iff
  $C(a,b,c)$ or $C(a,c,b)$ holds, where $C(a,u,w)$ means
  $R\in L_w(L_a(Q)\cap L_u(P))$. Since $R\notin L_u(P)$, we have
  $R\ne V:=L_a(Q)\cap L_u(P)$, so for each $u$ at most one $w$ satisfies $C(a,u,w)$, namely
  $w=\mathrm{dir}(V,R)$. Each killed pair uses its own orientation $(u,w)$, so at most
  4 pairs are killed (one per $u$) and at least 2 survive.
- **Case C: $P,Q,R$ collinear on a stored line $\ell$ of class $j_0$.** Use the triangle with
  $a,b,c\ne j_0$. Then $R\notin A_1,A_2,S_a$ automatically.

  *Setting up the computation.* Put $P=0$, $Q=v$ (the direction vector of $j_0$) and $R=rv$
  with $r\ne0,1$. For the ordered triple $(a,u,w)$ we have $R\in L_w(L_a(Q)\cap L_u(P))$ iff
  $$r=r(a,u,w)=\frac{\det(v,w_a)\det(w_u,w_w)}{\det(w_u,w_a)\det(v,w_w)}.$$
  All determinants are in $\{\pm1,\pm2,\pm3\}$, hence invertible mod $p\ge5$. So the triangle
  $(a,\{b,c\})$ kills at most $\{r(a,b,c),r(a,c,b)\}$.

  *Exact check.* For each $j_0$, `code/collinear_321.py` finds two choices whose killed sets
  are $\{2\}$ and $\{3/2,3\}$ as rationals. Their differences $1/2$ and $-1$ are units mod
  every $p\ge5$, so at least one of the two choices survives every $r$, for every $p\ge5$. ∎

**5. Reduction.** Claims 2–4 cover the 10 types other than $3+3$, for every prime $p\ge5$
and every placement. The converse direction is trivial. ∎

**6. Finite certification of 3+3.** This uses `code/three_three_sweep.py` (2026-12-08,
$p\le113$) and the new `code/three_three_sweep_range.py 114 200` (log
`code/three_three_sweep_127_199.log`).
- For every prime $p$ and every direction of $PQ$ (with $P=0$ and $Q=(0,1)$ or $(1,s)$, which
  covers all pairs up to class-preserving translations and dilations), the sweep solves the
  $E$-system.
- It then rebuilds the six recoveries as coordinate sets of $\mathcal C(p,5)$, including $g$,
  and checks disjointness and the exact column XOR (`three_three_verify.py`).

All primes $127\le p\le199$ report no unserved direction. Combined with Claim 5 this proves
Claim 6. Shortening (zero the unused data, delete those systematic coordinates) preserves the
batch property and the $5p+1$ parities.

## Verification

- **Independent check of the case analysis.** `code/six_batch_schemes.py` implements exactly
  the recoveries of Claims 2–4 (no search, except trying the triangle choices in Case B and C
  in a fixed order). `verify()` rebuilds every recovery from its lines, $g$ and data, and
  checks pairwise coordinate-disjointness, the exact column XOR $=e_{\rm target}$, and that
  the targets equal the request multiset. A deliberately crossing pair of line recoveries is
  rejected.
- **Exhaustive runs** (`code/six_batch_exhaustive.log`, 77 lines, all with 0 failures):
  - $p=5$: all requests of all types except $3+3$ and $1^6$;
  - $p=7$: all requests of types $6,5{+}1,4{+}2,4{+}1{+}1,3{+}2{+}1,3{+}1^3,2{+}2{+}2,2{+}2{+}1{+}1$;
  - $p\in\{11,\dots,43\}$: all requests of types $6,5{+}1,4{+}2,4{+}1{+}1,3{+}2{+}1,2{+}2{+}2$.

  "All requests" is up to translation and dilation, with the highest-multiplicity point at the
  origin.
- **Sampled runs** (`code/six_batch_sampled.log`): 3000 random placements each of
  $2{+}2{+}1{+}1$, $3{+}1^3$, $2{+}1^4$ and $1^6$ at $p=11,13,31,101$, plus all 120 fully
  blocked $2{+}2{+}1{+}1$ placements per $p$. There were 0 failures.
- **Collinear sub-case.** `code/collinear_321.py 31` also checks it directly for all primes
  $5\le p\le31$.
- **SAT cross-check.** CryptoMiniSat (`code/sat_request.py`, `code/blocked_sweep.py`) serves
  the blocked $2{+}2{+}1{+}1$ instances instantly at $p=7,11$, consistent with Claim 3.
- **Not done.** No human review. Nothing is formalized in Lean. The statements are about an
  explicit family for all $p$, and a Lean proof would need the affine-plane incidence
  machinery, which is not in `InfoTheory.Known`. The finite part ($p\le199$) is far too large
  for `decide`. The frozen `Statement` (asymptotic, all $k\ge3$) is unaffected.

Commands (Python 3; only `sat_request.py` and `blocked_sweep.py` need `pycryptosat`):

```
python six_batch_schemes.py 7                      # exhaustive, all non-3+3 types with <=4 points
python six_batch_schemes.py 31 4+2 3+2+1 2+2+2 4+1+1
python six_batch_schemes.py sample 101 3000 2+2+1+1 3+1+1+1 2+1+1+1+1 1+1+1+1+1+1
python collinear_321.py 31
python three_three_sweep_range.py 114 200          # ~25 min on a laptop
python blocked_sweep.py 11 60                      # SAT cross-check
```

## Dead ends

- **$E=\varnothing$ for $3+3$ with singletons.** This is impossible by Claim 1: $P$ and $Q$
  have odd multiplicity, so they would never be read, yet the singletons read them.
- **$E=\varnothing$ for $3+3$ without singletons.** This needs 5 finite recoveries in 4
  classes, none reading $x_P$ or $x_Q$. Then every crossing of a $Q$-recovery line with one of
  the (at least 2) $P$-lines must be a vertex of the $Q$-recovery. The 2026-12-08 depth-2 SAT
  search found no such configuration. I did not extend that search.
- **A uniform-in-$p$ correction set $E$ for $3+3$.** I looked at which triangle choices
  $(a,b,c)$ make the system solvable at $p=11$ and $p=31$ for $s=4,7,9$
  (`three_three_linear.py p s`). The solvable set changes irregularly with $(p,s)$. At $p=31$,
  roughly a third of the 30 choices fail for each $s$. The solutions found have
  $|E|\approx2.3p$ lines.

  Normalising the triangle to the unit square $\{x=0,y=0,x=1,y=1,x+y=1\}$ turns the dual
  witness $Y$ into three $\mathbb F_2$-valued functions on $\mathbb F_p$. They are tied by one
  shift relation (from the three triangle classes) and by two relations in the remaining
  classes $d,e$, which compose affine maps of $\mathbb F_p$. Witnesses then correspond to
  closed orbits of these affine maps, which explains the arithmetic dependence on $p$.
  Proving that some choice always has no witness looks like a multiplicative-order question
  in $\mathbb F_p^*$. I did not resolve it.

## References

- Prior attempts:
  - `2026-12-06-claude-opus-5-5-plane-line-arrays.md`: the family $\mathcal C(p,c)$; Claim 6
    is the conjecture reduced here.
  - `2026-12-08-claude-opus-5-5-triangle-linear-3plus3.md`: the triangle lemma, the
    $E$-system, and the $3+3$ certificates for $p\le113$, reused and extended here.
  - `2026-12-03-codex-wave-batch.md`, `2026-12-03-codex-attack-batch.md` and
    `2026-12-02-codex-open-codes.md`: other array families and lower bounds; not affected.
- H. Asi and E. Yaakobi, "Nearly optimal constructions of PIR and batch codes," *IEEE Trans.
  Inf. Theory* 65(2):947–964, 2019 (arXiv:1701.07206, read via ar5iv). Their Theorem 27 is
  the $k=5$ analogue: 5 slopes $\{0,\dots,4\}$ plus a global parity, redundancy $5p+1$, proof
  omitted. They give nothing for $k=6$ beyond $O(\sqrt n\log n)$ from Vardy–Yaakobi. Their
  slope set differs from ours ($\{\infty,0,1,2,3\}$). Claims 1–3 and Cases A–B of Claim 4 hold
  for any 5 distinct directions. Case C and the $3+3$ certificates were computed only for our
  set.
- **Novelty check.**
  - I searched the web for "primitive batch codes redundancy O(sqrt n) constant k=6
    construction 2025". It returned only Li–Wootters (2021), the lifted Reed–Solomon line of
    work, and Asi–Yaakobi, none with a $k=6$ $O(\sqrt n)$ construction.
  - The Asi–Yaakobi paper does not discuss 6-batch codes, triangle recoveries, or $g$ as a
    complement of classes.
  - The problem file's literature notes (checked 2026-11-27) report no closure for constant
    $k\ge6$.

  I therefore believe three things here are new:
  - the reading identity;
  - the reduction of the 6-batch property of the 5-direction array to the single $3+3$ class;
  - the resulting finite certificates for $p\le199$.

  The individual recoveries are elementary and may appear implicitly in array-code proofs.
