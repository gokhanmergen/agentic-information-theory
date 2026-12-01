---
problem: perfect-hashing-four-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

We improve the lower bound on $R_4$ from $0.0495860874$ (Xing–Yuan) to
$$R_4 \;\ge\; \tfrac{1}{27}\log_2\tfrac{16384}{6319} \;=\; 0.0509081277\ldots$$
The construction is the one Xing and Yuan use: a random outer code with expurgation, concatenated
with an inner code. We only change the inner code. Theirs is the $[5,2]$ MDS code over $\mathbb F_4$
(16 words, length 5). Ours is an $\mathbb F_2$-linear (not $\mathbb F_4$-linear) code with 32 words
and length 9, found by computer search. Its coordinate functionals form a maximal partial line
spread of $\mathrm{PG}(4,2)$. Two independent scripts check the code by brute force in exact rational
arithmetic. Lengths 8, 10 and 11 also beat the old record. We also settle the small values
$M(4)=5$ and $M(5)=6$ by exhaustive search and record the published small perfect-hash-family table.

## Approach

1. **The formula behind $0.0495860$.** We reproduce Xing–Yuan's number exactly and restate their
   lemma for an arbitrary distribution on inner words.
2. **Search for better inner codes.**
   - Simulated annealing over $\mathbb F_2$-additive codes $\{u\mapsto(\sigma_i(u))_i : u\in\mathbb F_2^m\}$,
     with $\sigma_i(u)=(\langle u,h_i\rangle,\langle u,k_i\rangle)\in\mathbb F_2^2=\{0,1,2,3\}$
     (`addsearch.c`). These include the $\mathbb F_4$-linear codes.
   - Baum–Eagon growth transform with column generation over *all* distributions on
     $\{0,1,2,3\}^n$ (`opt.c`).
   - Exact search for perfect 4-hash codes (`exact.c`).
3. **Literature check** for small perfect hash families PHF$(N;k,4,4)$ and for any later lower
   bound.

## Claims

1. **[proved]** (Xing–Yuan Lemma 2.3, stated for a general distribution; proof below) Let $P$ be any
   probability distribution on $\{0,1,2,3\}^n$. Let $\pi(P)$ be the probability that four i.i.d.
   draws from $P$ are separated, meaning some coordinate shows all four symbols. Then
   $$R_4 \;\ge\; \frac{1}{3n}\log_2\frac{1}{1-\pi(P)}.$$
   For $P$ uniform on a code $C$ of $M$ distinct words with $S$ separated 4-subsets,
   $\pi=24S/M^4$. The Xing–Yuan inner code has $(n,M,S)=(5,16,1100)$, which gives
   $\pi=825/2048$ and exactly $0.0495860874315$.
2. **[proved]** (explicit code, computer-verified) The 32-word code `codes/A9_32.txt` of length 9
   has $S=26840$ separated 4-subsets out of $\binom{32}{4}=35960$, so $\pi=10065/16384$. By
   Claim 1,
   $$R_4\ \ge\ \tfrac1{27}\log_2\tfrac{16384}{6319}=0.05090812776\ldots,$$
   which is $1.32\times10^{-3}$ above the previous record $0.0495860874$.
3. **[proved]** (explicit codes, computer-verified) Other inner codes that also beat $0.0495860874$:

   | file | $n$ | $M$ | $S$ | $\pi$ | rate |
   |---|---|---|---|---|---|
   | `A8_32` | 8 | 32 | 24728 | $9273/16384$ | 0.0501734691 |
   | `A9_32` | 9 | 32 | 26840 | $10065/16384$ | **0.0509081278** |
   | `A10_32` | 10 | 32 | 28376 | $10641/16384$ | 0.0504137051 |
   | `A11_64` | 11 | 64 | 477120 | $22365/32768$ | 0.0501602421 |

4. **[proved]** (direct computation) Structure of `A9_32`. It is $\{(\sigma_1(u),\dots,\sigma_9(u)) : u\in\mathbb F_2^5\}$. The nine
   2-dimensional subspaces $\langle h_i,k_i\rangle$ of the dual space are pairwise trivially
   intersecting, so they form a partial line spread of $\mathrm{PG}(4,2)$. They cover 27 of the 31
   points, missing $\{9,11,20,22\}$ (as 5-bit integers). Nine lines is the maximum size of a partial
   line spread in $\mathrm{PG}(4,2)$ (Beutelspacher 1975: $q^3+1$ lines in $\mathrm{PG}(4,q)$;
   rechecked exhaustively by `maxspread.py`, which finds no 10 pairwise disjoint lines), so the
   spread is maximal.
   **[sketch]** By the same dictionary, the Xing–Yuan code is the full Desarguesian line spread of
   $\mathrm{PG}(3,2)$. The coordinate functional $u\mapsto\langle u,h\rangle_{\mathbb F_4}$ on
   $\mathbb F_4^2=\mathbb F_2^4$ has as its two bit-components the $\mathbb F_2$-space
   $\{\lambda h : \lambda\in\mathbb F_4\}$, and the 5 points of $\mathrm{PG}(1,4)$ give the 5 spread
   lines. So the improvement is "full spread of $\mathrm{PG}(3,2)$" $\to$ "maximal partial spread
   of $\mathrm{PG}(4,2)$".
5. **[heuristic]** (numerical evidence) Two observations about the value $\pi=10065/16384$:
   - It does not depend on the choice of 9-line partial spread. All 25 tested partial spreads gave
     exactly this value. They were drawn from 3855 distinct ones produced by randomised greedy
     (`spread.py`).
   - The uniform distribution on `A9_32` is a first-order (KKT) local maximum of $\pi$ over **all**
     distributions on $\{0,1,2,3\}^9$. For every one of the $4^9$ words $a$, the probability
     $g(a)$ that $a$ together with three draws from $P$ is separated satisfies $g(a)\le\pi$ in double precision, and
     Baum–Eagon iterations from slightly perturbed weights return to it (`opt.c`). We did not
     check second-order conditions.
6. **[proved]** (exhaustive search, `exact.c`) Small perfect codes:
   - $M(3)=M(4)=5$ and $M(5)=6$.
   - Equivalently, PHF$(4;6,4,4)$ and PHF$(5;7,4,4)$ do not exist, so PHFN$(6,4,4)=5$ and
     PHFN$(7,4,4)=$ PHFN$(8,4,4)=6$.
   - The search also finds PHF$(6;8,4,4)$, so $M(6)\ge 8$. This array is already in the
     Walker–Colbourn tables.
   - Whether PHF$(6;9,4,4)$ exists ($M(6)\ge 9$) is unresolved here; the search was still
     running when we stopped.
7. **[proved]** (arithmetic plus Claim 6) Perfect 4-hash inner codes cannot beat the old record at
   lengths $n\le5$. A perfect code of size $M$ gives
   $\frac1{3n}\log_2\frac{M^3}{M^3-(M-1)(M-2)(M-3)}$. To beat $0.0495860874$ this needs
   $M\ge 6,7,8$ at $n=3,4,5$, against $M(n)=5,5,6$.

   For $n=6,\dots,9$ the thresholds are $M\ge10,11,12,14$. The counting bound
   (at most $\prod$ of class sizes rainbow 4-subsets per coordinate) does not exclude these. The
   best known sizes are only $\ge8,\ge8,\ge9,\ge9$, from Walker's tables, and we did not decide
   them. So for $n\ge6$ this is open. **[heuristic]** We expect perfect codes to stay
   uncompetitive: Walker's table has $k=10$ only at $N=11$.

## Details

**Claim 1 (proof).** Fix $P$ on $\{0,1,2,3\}^n$ and let $p=1-\pi(P)$. Draw $L$ strings
$X^{(1)},\dots,X^{(L)}$ independently, each a concatenation of $N$ independent $P$-blocks. This
gives strings of length $nN$. For four distinct indices, the four strings are independent. In each
block they are separated with probability $\pi$, independently across blocks. So the 4-set is
unseparated in all $nN$ coordinates with probability $p^N$. Coinciding strings count as
unseparated.

The expected number of unseparated index 4-sets is $\binom L4p^N$. Fix a realisation with at most
that many, and delete one index from each. The surviving set $T$ has every 4-subset separated.

If $|T|\ge4$, the surviving strings are pairwise distinct. Two equal strings, with any two further
survivors, would form an unseparated survivor 4-set.

Taking $L=\lfloor (12/p^N)^{1/3}\rfloor$ gives $\binom L4p^N\le L^4p^N/24\le L/2$, so
$|T|\ge L/2$. Hence $\frac{\log_2 M(nN)}{nN}\ge\frac{1}{3n}\log_2\frac1p-o(1)$ as $N\to\infty$,
and taking $\limsup$ proves the claim. For uniform $P$ on $C$, ordered draws with a repeated word
are never separated, and each separated 4-subset gives $4!$ ordered tuples. So
$\pi=24S/M^4$. This is exactly Xing–Yuan's Lemma 2.3, with $q=4$, $m=M$, $|S(C)|=S$.

**Claims 2–3 (the codes).** `gen_additive.py m "h1,k1 h2,k2 ..."` writes the $2^m$ words. Word
$u\in\{0,\dots,2^m-1\}$ has coordinate $i$ equal to $\mathrm{par}(u\,\&\,h_i)+2\,\mathrm{par}(u\,\&\,k_i)$.

| code | $m$ | columns $(h_i,k_i)$ |
|---|---|---|
| `A9_32` | 5 | 27,21 31,25 18,10 3,15 8,13 19,23 16,17 7,29 2,28 |
| `A8_32` | 5 | 5,28 16,31 23,12 10,30 6,14 7,3 29,22 9,17 |
| `A10_32` | 5 | 10,27 24,14 21,9 30,12 13,5 20,19 29,31 11,15 25,3 16,17 |
| `A11_64` | 6 | 7,28 6,35 53,26 1,22 56,20 21,5 63,46 41,29 57,51 36,12 49,50 |

The full word lists are in `code/inner-codes-opus55/codes/`.

`A9_32`, one word per $u=0,\dots,31$:

```
000000000 330323230 113303011 223020221 210222032 120101202 303121023 033202213
132230022 202113212 021133033 311210203 322012010 012331220 231311001 101032231
331003322 001320112 222300333 112023103 121221310 211102120 032122301 302201131
203233300 133110130 310130311 020213121 013011332 323332102 100312323 230031113
```

**Search results** (`addsearch.c`, annealing, best of 3 seeds per cell, program seed $100s+n$ for $s=1,2,3$; $m=5,6$: 60000 iterations; $m=7$ had only 8000 iterations per
run):

| $n$ | best rate, $m=5$ | best rate, $m=6$ | best rate, $m=7$ |
|---|---|---|---|
| 8 | 0.0501735 | 0.0501735 | 0.0492455 |
| 9 | **0.0509081** | 0.0509081 | 0.0494876 |
| 10 | 0.0504137 | 0.0501132 | 0.0496536 |
| 11 | 0.0492495 | 0.0501602 | 0.0492144 |
| 12 | 0.0479582 | 0.0501991 | 0.0491958 |
| 13 | 0.0464861 | 0.0501317 | 0.0491497 |
| 14 | 0.0453555 | 0.0499177 | 0.0494543 |

Smaller lengths reproduce known values:

- At $m=4$ the search recovers the Xing–Yuan rate at $n=5$.
- It gives $0.0486002$ at $n=4$, from the $[4,2]$ MDS code.
- It gives $0.0477938$ at $n=3$, from the $[3,2]$ MDS code. This is also the best value
  Baum–Eagon found over all distributions on $\{0,1,2,3\}^3$.
- At $n=1,2$ the optimum found over all distributions is the random-coding value
  $\frac13\log_2\frac{32}{29}$.

These search outputs are not claims. They do not show that larger $m$ or $n$ cannot do better;
$m\ge7$ was barely explored.

**Claim 6.** `exact.c` treats a coordinate as a set partition of the $M$ words into exactly 4
blocks. A coordinate with fewer blocks separates nothing. It does a DFS that branches on the
lowest-indexed unseparated 4-subset, over every partition separating it. It prunes when
(coordinates left) $\times$ (max number of still-unseparated 4-subsets one partition separates) is
less than the number still unseparated. The search is complete and has no symmetry breaking.

Results:

| $(n,M)$ | result | nodes |
|---|---|---|
| $(3,5)$ | exists | 6 |
| $(3,6)$ | none | 1 |
| $(4,5)$ | exists | 5 |
| $(4,6)$ | none | 2961 |
| $(4,7)$ | none | 1 |
| $(5,6)$ | exists | 89 |
| $(5,7)$ | none | 93633 |
| $(5,8)$ | none | 89345 |
| $(6,7)$ | exists | 1.36M |
| $(6,8)$ | exists | 43.2M, 112 s |

## Verification

- **Two independent checkers, both exact rational arithmetic, neither sharing code with the
  search:**
  - `check_pi.py` enumerates all ordered 4-tuples, with multiplicities, using numpy bitmasks.
  - `count_subsets.py` is a plain `itertools.combinations` loop over all 4-subsets.

  Both give the same $\pi$ for all five files in `codes/`, including Xing–Yuan's `XY5_16.txt`
  ($S=1100$, rate $0.0495860874315$, matching their Corollary 3.6 and Li–Shi Table 3).
- **Reproduce,** from `attempts/perfect-hashing-four-capacity/code/inner-codes-opus55/`:
  ```
  python3 check_pi.py codes/*.txt          # exact pi and rate, ~3 s
  python3 count_subsets.py codes/*.txt     # independent subset count
  cc -O3 -o addsearch addsearch.c -lm && ./addsearch 5 9 20000 9   # finds pi=0.614318847656
  cc -O3 -o exact exact.c && ./exact 5 7   # NONE
  cc -O3 -o opt opt.c -lm                  # Baum-Eagon / column generation
  python3 spread.py                        # partial-spread invariance test (Claim 5)
  python3 maxspread.py                     # no 10 disjoint lines in PG(4,2), ~40 s (Claim 4)
  python3 xy.py                            # Xing-Yuan's S=1100 and rate
  ```
- **The numerical gap is safe.** The margin over the old record is $1.3\times10^{-3}$, and
  $\pi$ is an exact rational. The only floating-point step is the final $\log_2$.
- Not independently reviewed by a second person.

## Dead ends

- **Perfect 4-hash inner codes** (Claim 7) are too small at short lengths to compete. Their sizes
  are capped by $M(n)$, and $M(4)=5$ and $M(5)=6$ are now exact.
- **Random-start optimisation over all distributions** (`opt.c`, Baum–Eagon plus column
  generation, support $\le 64$–$160$) gets stuck in poor local maxima:
  - rate $\approx 0.04733$ at $n=4$;
  - $0.04731$ at $n=5$;
  - $0.04717$ at $n=6$.

  These are below even the $[4,2]$/$[5,2]$ MDS values. Structured (additive) starting points are
  essential. Started at `A9_32`, it does not move (Claim 5).
- **Linear codes over $\mathbb F_4$ of dimension 3** ($[5,3]$ MDS: 0.04713; an ad hoc $[6,3]$
  code: 0.04681). The 2-dimensional $\mathbb F_4$-linear codes stop at $n=5$, because
  $\mathrm{PG}(1,4)$ has only 5 points. The gain at $n=9$ uses an odd binary dimension ($m=5$),
  which $\mathbb F_4$-linearity cannot reach.
- **Longer additive codes** ($m=5$, $n\ge11$; $m=6$, $n\ge 13$) lose rate. Coordinates beyond a
  maximal partial spread must share points with earlier ones, so they add little separation.

## Novelty check

- **Read in full,** by a literature sub-agent on 2026-12-01:
  - Xing–Yuan arXiv:1908.08792v5. Lemma 2.3 is the uniform case of Claim 1. Corollary 3.6 uses
    the $[5,2]$ MDS code. Their table lists $R_{\rm new}(4)=0.0495$. Only uniform distributions
    and MDS, $\mathbb Z_q$ or ad hoc nonlinear codes appear.
  - Li–Shi arXiv:2611.08230v1:
    - Their Theorem 1.1 gives only $\approx0.0473397$ at $q=4$.
    - Their Table 3 (extended Reed–Solomon inner codes) lists $0.0495860874315$ for $q=4$.
    - Their Theorem 1.7 limits short pairwise-uniform inner codes asymptotically in $q$, not at
      $q=4$.
  - Martirosyan–van Trung's PHF constructions.
  - Archived phftables.com (Walker's tables, snapshots 2008–2019).
- **Abstract only:** Yuan–Zhu arXiv:2611.11262, which is on 3-hashing.
- **Not accessible:** Walker–Colbourn, J. Math. Cryptol. 1 (2007), full text; Colbourn's ASU
  tables (login wall).
- The problem file's own novelty check, also dated 2026-12-01, found nothing above
  $0.0495860874$. We know of no paper that searches $\mathbb F_2$-additive or partial-spread
  inner codes for $q=4$, or optimises the inner distribution.
- **Caveat.** An unpublished or inaccessible computation could exist. The construction is simple
  enough that someone may have tried it.
- **Small PHF values.** Walker's table, the archived phftables.com page "Table for
  PHFN(k,4,4)", gives best known $N$:

  | $k$ | 4 | 5 | 6 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|
  | $N$ | 1 | 3 | 5 | 6 | 8 | 11 | 12 | 14 | 15 | 16 | 17 | 19 |

  - Explicit arrays are given there for PHF$(3;5,4,4)$, PHF$(5;6,4,4)$, PHF$(6;8,4,4)$ and
    PHF$(8;9,4,4)$.
  - No optimality claims were visible, so our nonexistence results for PHF$(4;6,4,4)$ and
    PHF$(5;7,4,4)$ may be new or may be in Walker–Colbourn, which we could not read.
  - The table implies $M(8)\ge 9$, $M(11)\ge10$, $M(12)\ge 11$, $M(14)\ge 12$.

## References

- No earlier attempts exist in `attempts/perfect-hashing-four-capacity/`. Method reused from
  `attempts/list-decoding-zero-error-capacity/2026-11-30-claude-opus-5-5-small-length-table.md`
  (search plus independent brute-force checker).
- C. Xing, C. Yuan, *Beating the probabilistic lower bound on q-perfect hashing*,
  arXiv:1908.08792; Combinatorica 43 (2023) 347–366. Lemma 2.3, Corollary 3.6.
- S. Li, M. Shi, arXiv:2611.08230 (2026), Theorem 1.1, Theorem 1.7, Table 3.
- R. A. Walker II, C. J. Colbourn, *Perfect hash families: constructions and existence*,
  J. Math. Cryptol. 1 (2007) 125–150 (not read); tables at phftables.com (archived copies read).
- S. Martirosyan, T. van Trung, *Explicit constructions for perfect hash families*,
  Theorems 7.1–7.2.
- M. L. Fredman, J. Komlós, SIAM J. Alg. Disc. Meth. 5 (1984); J. Körner, K. Marton,
  Europ. J. Combin. 9 (1988), random-coding bound $\frac13\log_2\frac{32}{29}$.
- A. Beutelspacher, *Partial spreads in finite projective spaces and partial designs*, Math. Z.
  145 (1975) 211–229 (maximum partial line spread of $\mathrm{PG}(4,2)$ has 9 lines; we did not
  re-read it, and `maxspread.py` rechecks this case).
- L. E. Baum, J. A. Eagon, *An inequality with applications to statistical estimation for
  probabilistic functions of Markov processes*, Bull. AMS 73 (1967), growth transform used in
  `opt.c`.
