---
problem: sperner-capacity-directed-graphs
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: dead-end
status: unverified
---

## Summary

Kiviluoto–Östergård–Vaskelainen (KÖV 2009) left 8 of the 9,846 digraphs on at most 5 vertices
unsettled. We could not get their full text, so we rebuilt the list by computer.

- Standard bounds plus exhaustive GF(2) minrank settle every class except exactly 8. All 8
  satisfy $\sqrt5 \le C \le 5/2$, where $C = 2^{\Sigma}$. This matches the count and the bracket
  that the zbMATH/MaRDI review attributes to KÖV.
- The 8 have a simple shape. Each consists of a cyclic triangle plus one fixed square of arcs,
  with any subset of 3 extra reverse arcs added. So they form a Boolean interval
  $[D_{\min}, D_{\max}]$ under arc inclusion.

We tried to move either bound: exact transitive and blob constructions in $D^2$ and $D^3$,
minrank of $D^2$ over GF(2), GF(3) and GF(5), and the fractional local bound on $D^2$. **None of
the 8 is settled.** The obstructions are recorded below.

## Approach

Conventions are the catalog's.
- An arc $(u,v)\in E$ means "$u$ is distinguishable from $v$ in direction $u\to v$".
- $S\subseteq V^k$ is a Sperner code if every ordered pair $x\ne y$ in $S$ has a coordinate
  with $(x_i,y_i)\in E$.
- $C(D)=2^{\Sigma(D)}=\sup_k \omega_k^{1/k}$.
- $D^k$ is the digraph on $V^k$ with $x\to y$ iff $(x_i,y_i)\in E$ for some $i$. So
  $C(D^k)=C(D)^k$.
- $C$ is monotone under adding arcs and under taking induced subdigraphs.

Checks on known cases, all from the computed table: $C(\vec C_3)=2$, $C(T_3)=3$,
$C(\text{symmetric } C_5)=\sqrt5$, $C(\vec C_5)=2$, $C(K_2^{\leftrightarrow})=2$.

Lower bounds used:
- $t(D)$, the largest vertex set with a linear order in which every earlier→later pair is an arc.
  It contains a transitive tournament $T_t$, and $C(T_t)=t$.
- The Shannon capacity of the symmetric part (pairs with both arcs).
- $\sqrt{t(D^2)}$.

Upper bounds used:
- The Shannon capacity of the underlying graph. For at most 5 vertices this is $\omega$, or
  $\sqrt5$ for $C_5$ (Lovász).
- Alon's $\min(\Delta^+,\Delta^-)+1$.
- Haemers-type minrank, with the convention of `code/small_tournaments.py`: $M_{vv}\ne0$, and
  $M_{uv}=0$ whenever $(u,v)$ **is** an arc; non-arcs are free. A Sperner code then indexes a
  diagonal, nonsingular submatrix of $M^{\otimes k}$.
- The fractional directed local chromatic number $\psi^*_d$ of Körner–Pilotto–Simonyi (KPS),
  minimised over $D$ and its reverse.

## Claims

1. **[proved]** (computer, exact) There are $1+3+16+218+9608=9846$ digraph classes on at most
   5 vertices. For all but 8 of them, lower and upper bounds meet, using only the bounds listed
   in Approach other than $\psi^*_d$. The breakdown:
   - 9,684 classes are closed by $t$, symmetric-part capacity, underlying capacity, Alon and
     $\psi^*_d$.
   - The remaining classes with an integer lower bound $L$ number 135. Each has a GF(2) matrix
     of rank $L$.
   - 19 classes have an underlying $C_5$ and $t=2$. Each has $t(D^2)=5$, so $C=\sqrt5$.
   - The 527 classes for which $\psi^*_d$ was the only cheap upper bound that met are also
     closed by GF(2) minrank. So claim 1 does not depend on the KPS theorem.
2. **[proved]** (computer) The 8 leftover classes are as follows. Write the vertices as
   $p,q,r,s,t$. Let $D_{\min}$ have the arcs $p\to q\to r\to p$, $r\to s$, $t\to s$, $t\to q$.
   The 8 classes are exactly $D_{\min}\cup X$ for $X\subseteq\{s\to r,\ s\to t,\ q\to t\}$.
   - $D_{\max}$ (all three added) has the one-way cyclic triangle $pqr$ and the bidirected path
     $r$–$s$–$t$–$q$.
   - The underlying graph is the "house" ($C_5$ plus a chord).
   - Masks in `kov_enumerate.py` order: 5322 ($D_{\min}$), 6595, 70858, 74924, 75203, 76857,
     80070, 80486 ($D_{\max}$).
   - By monotonicity, $C(D_{\min})\le C(D)\le C(D_{\max})$ for each of the 8.
   - So $C(D_{\max})=\sqrt5$ would settle all 8 at $\sqrt5$.
3. **[proved]** (cited plus computer) For each of the 8, $\sqrt5\le C(D)\le 5/2$.
   - Lower bound: $t(D^2)=5$, with an explicit chain. Also, $D$ minus the chord arc $q\to r$ is
     an orientation of $C_5$ among the 19 classes of claim 1.
   - Upper bound: $\psi^*_d(D)=\psi^*_d(D^{\rm rev})=5/2$ by LP, and $C\le\psi^*_d$ (KPS 2005,
     cited; the convention is checked on $T_m$, $\vec C_3$ and $C_5$).
   - Without the KPS theorem, the best upper bound we certify ourselves is 3 (Alon, or the
     underlying $\omega$).
4. **[proved]** (computer, exact) For all 8: $t(D^2)=5$ (exact memoised search, confirmed by
   CP-SAT) and $t(D^3)=11$ (CP-SAT status OPTIMAL). Since $11<5^{3/2}\approx11.18$, transitive
   subtournaments of the first three powers cannot beat $\sqrt5$.
5. **[proved]** (Lemma, transitive sum) Suppose $G$ has disjoint vertex sets $B_1,\dots,B_m$
   such that $b\to b'$ is an arc for all $b\in B_i$, $b'\in B_j$, $i<j$. Then
   $C(G)\ge\sum_i C(G[B_i])$.
6. **[proved]** (computer, exact) In $D^2$, the best transitive sum of blobs has weight exactly
   5, for $D_{\min}$ and for the class 6595. The blobs allowed are singletons and every induced
   subdigraph on at most 5 vertices whose class has a known lower bound above its $t$; each
   copy of $D$ itself gets weight $c$, iterated to a fixed point from $c=\sqrt5$. So this
   construction gives no improvement at $k=2$.
7. **[proved]** (computer; SAT UNSAT plus exact SAT certificates)
   - $\mathrm{minrank}_{\mathrm{GF}(2)}(D_{\min}^2)=8$. Rank 8 is found and verified; rank 7 is
     UNSAT.
   - $\mathrm{minrank}_{\mathrm{GF}(3)}(D_{\min}^2)>6$ (rank 6 is UNSAT; rank 8 is found).
   - $\mathrm{minrank}_{\mathrm{GF}(5)}(D_{\min}^2)>6$ (rank 6 is UNSAT, in 60 s).
   - Minrank can only grow when arcs are added, so the same lower bounds hold for all 8.
   - Hence the Haemers bound on the square gives at best $\sqrt8>5/2$ over GF(2), and nothing
     below $5/2$ over GF(3) or GF(5). Field characteristic 0, GF(4) and $p\ge7$ were not
     settled.
8. **[proved]** (computer, LP) For all 8, $\psi^*_d(D^2)=\psi^*_d((D^2)^{\rm rev})=15/2$. So the
   KPS bound applied to $D^2$ gives $C\le\sqrt{7.5}\approx2.739$, worse than applying it to $D$.
9. **[heuristic]** $C(D_{\max})$, and hence all 8, may well equal $\sqrt5$.
   - Even $D_{\max}$, the largest member, has $t(D^3)=11<5^{3/2}$.
   - Structured blob sums in $D_{\max}^3$ reach exactly $5\sqrt5$ and no more within a
     240-second CP-SAT run. That run did not prove optimality.
   - Nothing here is evidence strong enough to call this conjectural.

## Details

**Claim 1.**
- `code/kov_enumerate.py` canonicalises all $2^{n(n-1)}$ labelled digraphs under $S_n$
  (vectorised minimum over relabellings). The class counts match OEIS A000273 and KÖV's 9,846.
- `code/kov_bounds.py` computes $t$ (DP over subsets), the clique numbers of the symmetric and
  underlying graphs, $C_5$ detection, Alon's bound and the $\psi^*_d$ LP. It leaves 162
  classes:
  - 72 with $(L,U)=(3,4)$;
  - 52 with $(4,5)$;
  - 10 with $(3,3.5)$;
  - 1 with $(3,4)$ on 4 vertices;
  - 19 with $(2,\sqrt5)$;
  - 8 with $(2,2.5)$.
- `code/kov_minrank.py` searches every GF(2) matrix with unit diagonal and zeros on arcs,
  using batched Gaussian elimination mod $p$. Before use it was tested against a scalar
  elimination on 12,000 random matrices over GF(2), GF(3), GF(5) and GF(7). It closes all 135
  classes with an integer $L\ge3$ at rank $L$.
- `code/kov_power_lower.py` gives $t(D^2)=5$ for all 27 classes with $L=2$. For the 19 with
  underlying $C_5$ this meets $\Theta(C_5)=\sqrt5$, since a Sperner code is a clique in the
  co-normal power of the underlying graph.

**Claim 2.** We normalised each leftover class: find the unique triangle (it is a cyclic
triangle $p\to q\to r\to p$), then the square $q,r,s,t$. All 8 contain $r\to s$, $t\to s$ and
$t\to q$, and they realise the 8 subsets of $\{s\to r, s\to t, q\to t\}$, each exactly once.

**Claim 5 (proof).**
1. Let $B_1, B_2$ be as in the lemma and fix $\varepsilon>0$. For lengths $a,b$ that are
   multiples of suitable block lengths, take Sperner codes $S_1$ of $G[B_1]^a$ and $S_2$ of
   $G[B_2]^b$ with $|S_i|\ge(c_i-\varepsilon)^{(\cdot)}$. This uses supermultiplicativity:
   products of Sperner codes are Sperner codes.
2. Let $n=a+b$. For every $w\in\{0,1\}^n$ of weight $a$, form the words that carry an
   $S_1$-word on the support of $w$ and an $S_2$-word off it.
3. Two words with different patterns $w\ne w'$ of equal weight have a coordinate with $w_i=1$,
   $w'_i=0$, which gives an arc $x_i\to y_i$ from $B_1$ to $B_2$. They also have a coordinate
   with $w_j=0$, $w'_j=1$, which gives $y_j\to x_j$.
4. Two distinct words with the same pattern differ inside the $S_1$-part or the $S_2$-part,
   and that code supplies both directions.
5. So we get a Sperner code of size $\binom{n}{a}|S_1||S_2|$. Optimising $a/n$ gives
   $\max_p\,[h(p)+p\log c_1+(1-p)\log c_2]=\log(c_1+c_2)$. Induction on $m$ completes the
   proof.

**Claim 6.** `code/kov_blob_lower.py`:
- It looks at all 3-, 4- and 5-subsets of $V^2$, canonicalises the induced digraph, and keeps
  those whose class lower bound exceeds its $t$. In practice only copies of the 8 open classes
  survive, about 359 per $D$.
- It then maximises the transitive blob sum by memoised recursion on 25-bit masks. The optimum
  is 5, attained either by a 5-chain or by one $D$-copy alone.

**Claim 7.** `code/kov_minrank_power_sat.py` (GF(2)) and `code/kov_minrank_power_sat_p.py`
(odd $p$, one-hot encoding) factor $M=AB^\top$ with $A,B\in \mathbb F^{25\times R}$. They
impose $\langle A_x,B_x\rangle=1$ and $\langle A_x,B_y\rangle=0$ on the 264 arcs of $D_{\min}^2$.
- Symmetry breaking: on a 5-chain $x^1\to\dots\to x^5$ of $D^2$, $M$ is triangular with unit
  diagonal, so the rows $A_{x^a}$ are independent. Replacing $(A,B)$ by $(AG,BG^{-\top})$
  lets us take $A_{x^a}=e_a$.
- Run times: GF(2) $R=7$ UNSAT in 9 s; GF(3) $R=6$ UNSAT in 2 s; GF(5) $R=6$ UNSAT in
  60 s. Every SAT answer is
  re-multiplied and checked exactly.
- Sanity checks: for $D_{\min}$ itself the encodings give rank 3 SAT and rank 2 UNSAT, as they
  must, since $C\ge\sqrt5>2$.

**Claim 8.** `code/kov_psi_power.py 2 <masks>` solves the LP over all 177 independent sets of
the underlying graph of $D^2$.

## Verification

- Class counts are checked against OEIS A000273.
- Known capacities are reproduced (see Approach).
- The batched GF($p$) rank was tested against scalar elimination.
- Every SAT/CP-SAT witness (chains, matrices) is re-checked by exact arithmetic inside the
  scripts.
- $t(D_{\min}^2)=5$ was obtained by two independent methods (memoised recursion and CP-SAT).
- Not independently checked:
  - the UNSAT results, which rest on the encoding's correctness. They were re-run with a
    second solver, Glucose 4: GF(2) $R=7$ and GF(3) $R=6$ are UNSAT again;
  - the CP-SAT optimality proofs for $t(D^3)=11$;
  - that our 8 classes are literally KÖV's 8. We infer this from the matching count (8) and the
    matching bracket $[\sqrt5,5/2]$ in the zbMATH review. We did not see their paper.
- Reproduce, with `$C=attempts/sperner-capacity-directed-graphs/code` and Python with
  numpy/scipy/python-sat/ortools:
  - `python3 $C/kov_enumerate.py classes.txt` (6 s)
  - `python3 $C/kov_bounds.py classes.txt bounds.json` (2–3 min)
  - `python3 $C/kov_minrank.py bounds.json mr.json 2 3` (7 min)
  - `python3 $C/kov_power_lower.py bounds.json`
  - `python3 $C/kov_cpsat_power.py 5322 3 300` (and the other 7 masks)
  - `python3 $C/kov_blob_lower.py classes.txt bounds.json 5322 6595`
  - `python3 $C/kov_minrank_power_sat.py 5322 2 7`
  - `python3 $C/kov_minrank_power_sat_p.py 5322 2 6 3` (and `... 5322 2 6 5` for GF(5))
  - `python3 $C/kov_psi_power.py 2 5322 80486`
  - `python3 $C/kov_blob_cpsat3.py 80486 240`

## Dead ends

- **Transitive subtournaments of $D^k$, $k\le3$.** $t(D^2)=5=\sqrt5^2$ and $t(D^3)=11<\sqrt5^3$,
  both exact. Beating $\sqrt5$ with $k=4$ needs $t(D^4)\ge26$, against $t(D^2)^2=25$. This was
  not attempted: 625 vertices was beyond the time budget.
- **Transitive sums of blobs.**
  - In $D^2$, the exact optimum is 5 (claim 6).
  - In $D^3$, with structured copies of $D$ and $D^2$, CP-SAT found $5\sqrt5$ (five transitive
    copies of $D$, which is just $C^2\ge5$ again). Its proven bound was 16.2, so this is
    inconclusive, not a proof of optimality.
- **Haemers/minrank on $D$.** Useless here: it is an integer at least $t=2$, and must be at
  least $\lceil\sqrt5\rceil=3$.
- **Haemers on $D^2$.** To beat $5/2$ needs rank $\le 6$. This is impossible over GF(2) and
  GF(3) or GF(5) even for $D_{\min}$ (claim 7). The obstruction is that minrank over these fields is at
  least 7, while $t(D^2)$ only forces it to be at least 5.
- **Real minrank by alternating least squares** (scratch only, not in the repo). Residuals near
  0 already appear for rank 2 on $D$ itself, which is impossible since $C>2$. These are
  border-rank artefacts with exploding entries. Numerical near-solutions of this kind are not
  evidence, so the approach was abandoned.
- **Fractional local chromatic number of powers.** $\psi^*_d(D^2)=7.5>6.25$. The bound is not
  submultiplicative here, so powers make it worse (claim 8).
- **Homomorphism bounds.** An arc-preserving injective-on-arcs map $D\to H$ gives
  $C(D)\le C(H)$. But the house contains a triangle, so $H$ would need a triangle and capacity
  $\sqrt5$, and we know no such small $H$.
- **What would settle the 8.** Either an upper-bound technique that is multiplicative and
  sensitive to orientation, giving $\sqrt5$ for $D_{\max}$ (a Lovász-θ analogue for one-way
  arcs; we know of none), or a lower-bound construction beyond $k=3$.

## References

- Prior attempts:
  - `2026-11-28-claude-opus-5-5-survey-small-tournaments.md`: Haemers convention, the $\le6$
    tournament check and the 7-vertex Körner–Simonyi counterexample. Not redone here.
  - `2026-11-29-m7mdd77-alon-degree-bound.md`.
- L. Kiviluoto, P. R. J. Östergård, V. P. Vaskelainen, "Sperner capacity of small digraphs,"
  Adv. Math. Commun. 3 (2009) 125–133, doi:10.3934/amc.2009.3.125.
  - Read: the AIMS abstract ("determined for all but 8 of the 9846 isomorphism classes") and
    the zbMATH 1197.94166 review via MaRDI (the 8 lie between $\sqrt5$ and $5/2$; the methods
    are local chromatic numbers, fractional local chromatic numbers, local fractional covers
    and a rank bound).
  - The full text was not accessible to us.
- J. Körner, C. Pilotto, G. Simonyi, "Local chromatic number and Sperner capacity," JCTB 95
  (2005) 101–117. Cited for $C\le\psi^*_d$. We used the LP form in G. Simonyi, G. Tardos,
  A. Zsbán, arXiv:1305.7473, §3.1, which also restates the Sperner-capacity bound.
- N. Alon, "On the capacity of digraphs," Eur. J. Combin. 19 (1998) 1–5 (Theorem 1.2).
- L. Lovász, "On the Shannon capacity of a graph," IEEE Trans. IT 25 (1979) ($\Theta(C_5)=\sqrt5$).
- Novelty check, 2026-11-30:
  - We ran web searches for later work on KÖV's open cases and on Sperner capacity of
    five-vertex digraphs, and found none.
  - Vaskelainen's dissertation (Aalto) includes the paper, but its record was not accessible.
  - The Boolean-interval description of the 8 (claim 2) is not in the abstract or the review.
    KÖV may well draw the same 8 digraphs in a figure. We claim only to have reconstructed it
    independently, not that it is new.
