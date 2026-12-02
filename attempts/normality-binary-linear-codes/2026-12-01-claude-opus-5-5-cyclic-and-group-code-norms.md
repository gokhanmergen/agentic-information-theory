---
problem: normality-binary-linear-codes
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

We look for an abnormal code among codes with a transitive automorphism group,
because for those one acceptable coordinate decides normality. We computed the
covering radius $R$ and the norm $N$ of **every binary cyclic code with
$n \le 64$ and redundancy $r \le 28$, up to multiplier equivalence**. This is the
whole range of Dougherty and Janwa (1991). We also computed them for every ideal
of $\mathbb F_2[G]$ with $11 \le r \le 28$ and $k \ge 6$ for eight odd-order
non-cyclic abelian groups $G$ of order 25 to 81. Every code we finished is
normal (see COVERAGE). Two other results: a short proof that a coordinate lying on a
codeword of weight $\le 3$ is always acceptable, and an exhaustive census for
lengths $n \le 10$. In that census unacceptable coordinates first appear at
$n = 10$, and no code has two of them. No abnormal code was found.

## Approach

1. **Norm by one BFS.** Let $H$ be an $r \times n$ parity-check matrix with
   columns $h_j$, and let $D_i(s)$ be the BFS distance from $0$ to $s$ in the
   Cayley graph of $\mathbb F_2^r$ with generators $\{h_j : j \ne i\}$. This is
   the coset-weight function of the code shortened at $i$. Claim 1 gives $R$
   and $N^{(i)}$ from $D_i$ alone. The cost is one BFS over $2^r$ vertices per
   coordinate. We use a word-parallel bitset BFS, which takes about 3 s at
   $r = 28$ and about 12 s at $r = 30$ on one Apple M4 core.
2. **Transitive codes.** A cyclic code, or more generally any ideal of a group
   algebra $\mathbb F_2[G]$, has a transitive automorphism group. So all its
   $N^{(i)}$ are equal, and the code is abnormal **iff** coordinate 0 is
   unacceptable. This is why cyclic codes are the natural suspects. A single
   BFS settles each one: either it proves normality or it gives a certified
   abnormal code.
3. **Small codes and random codes.** We counted unacceptable coordinates
   exhaustively for $n \le 10$. We also annealed over random parity-check
   matrices to minimize the number of acceptable coordinates.

## Claims

1. **[proved]** *(BFS formula.)* Let $C$ be linear with no identically-zero
   coordinate, and let $s = Hx$. Then $d(x, C) = \min(D_i(s), 1 + D_i(s + h_i))$
   and $d(x, C_0^{(i)}) + d(x, C_1^{(i)}) = 1 + D_i(s) + D_i(s + h_i)$. Hence
   $R = \max_s \min(D_i(s), 1 + D_i(s+h_i))$ and
   $N^{(i)} = 1 + \max_s [D_i(s) + D_i(s+h_i)]$.
2. **[proved]** *(Local-weight bound.)* Let $m_i$ be the least weight of a
   codeword $c$ with $c_i = 1$. Then $m_i \le N^{(i)} \le \max(2R+1,\ 2R+m_i-2)$.
   So every coordinate that lies on a codeword of weight $\le 3$ is acceptable,
   and every binary linear code with $d \le 3$ is normal. Also, if $i$ is
   unacceptable then the code shortened at $i$ has covering radius
   $\ge R + 2$. With Hou (1991), an abnormal binary linear code must have
   $4 \le d \le 2R - 2$. *(We expect this is folklore. We do not claim it is
   new; see the novelty check.)*
3. **[proved — by exhaustive computation; two implementations agree on a
   sample, and only one ran the full range]** Every binary cyclic code
   with $2 \le n \le 64$, $1 \le r \le 28$ and $k \ge 1$ is normal. We took one
   representative per orbit under the multipliers $x \mapsto x^a$,
   $\gcd(a,n)=1$: 3540 classes (3937 including $r = 29, 30$). On this range $N - 2R \in \{0, 1\}$
   for every code. For $r \in \{29, 30\}$ the run is complete only for
   $n \le 58$, where all codes are normal; see COVERAGE.
4. **[proved — by exhaustive computation, same caveat]** Fix
   $G \in \{\mathbb Z_5^2, \mathbb Z_3\times\mathbb Z_9, \mathbb Z_3^3,
   \mathbb Z_3\times\mathbb Z_{15}, \mathbb Z_7^2, \mathbb Z_3 \times \mathbb Z_{27},
   \mathbb Z_9^2, \mathbb Z_3 \times \mathbb Z_{21}\}$. Every ideal of
   $\mathbb F_2[G]$ with $11 \le r \le 28$ and $k \ge 6$ that the run finished
   is normal. Which groups finished completely is listed under COVERAGE. For
   $|G| \le 27$ ($\mathbb Z_5^2$, $\mathbb Z_3\times\mathbb Z_9$, $\mathbb Z_3^3$)
   every ideal is therefore normal, because the ideals left out have
   $r \le 10$ or $k \le 5$. Those are normal by Baicheva (2011) and by
   Kilby–Sloane (1987).
5. **[proved — by exhaustive computation]** Take every binary linear code of
   length $n \le 10$ with $2 \le r \le n-2$, presented as $H = [I_r \mid A]$
   with $A$ any multiset of nonzero columns; this reaches every code up to
   coordinate permutation. Every coordinate of every such code is acceptable,
   except for 85 (code, coordinate) pairs at $(n, r) = (10, 5)$. All 85 have
   $R = 2$, $N = 6$, and no code has more than one unacceptable coordinate.
   Explicit example: $H$ has columns $1,2,4,8,16,3,6,10,18,29$ (bit $t$ =
   row $t$). It has $R = 2$, $N^{(j)} = 5$ for $j \le 8$, and $N^{(9)} = 6$.
   The least weight of a codeword through coordinate 9 is 5. A brute-force
   check over all $2^{10}$ words agrees.
6. **[heuristic]** For random parity-check matrices, an unacceptable coordinate
   is very rare. Over about $10^5$ sampled (code, coordinate) pairs with
   $8 \le n \le 28$, every one had $N^{(i)} - 2R \in \{0, 1\}$. Annealing that
   minimized the number of acceptable coordinates reached at most one
   unacceptable coordinate at $n = 12, 14$. At $(n,r) = (20,12)$ it reached
   none. This runs against Sloane's 1987 guess that "almost all linear codes
   are abnormal", at least at these lengths. An abnormal code, if one exists,
   probably needs structure. Transitive codes are the natural place to look,
   and Claims 3–4 rule out the smallest such families.

## Details

**Claim 1.** Let $x \in \mathbb F_2^n$ and $s = Hx$. The coset $x + C_0^{(i)}$
consists of all $y$ with $Hy = s$ and $y_i = x_i$. A minimum-weight $y$ with
$y_i = 0$ has weight $D_i(s)$. A minimum-weight $y$ with $y_i = 1$ is
$e_i + z$ with $Hz = s + h_i$ and $z_i = 0$, so it has weight
$1 + D_i(s + h_i)$. Now $C_1^{(i)} = c + C_0^{(i)}$ for any $c$ with $c_i = 1$,
so $d(x, C_1^{(i)})$ is the least weight in the coset with the other value of
$y_i$. Whatever $x_i$ is, the two distances sum to
$D_i(s) + 1 + D_i(s+h_i)$. Their minimum is $d(x, C)$. Since $s$ ranges over all
of $\mathbb F_2^r$, the formulas follow. Finiteness: $D_i$ is finite everywhere
iff $\{h_j\}_{j\ne i}$ spans $\mathbb F_2^r$, iff $e_i \notin C^\perp$, iff
coordinate $i$ is not identically zero.

**Claim 2.** Write $a = D_i(s)$, $b = D_i(s+h_i)$ and $w = m_i - 1$. Then
$c - e_i$ has syndrome $h_i$, a zero in position $i$, and weight $w$, so
$|a - b| \le w$ by the triangle inequality in the Cayley graph. Applying
Claim 1 to $s$ and to $s + h_i$ gives $\min(a, 1+b) \le R$ and
$\min(b, 1+a) \le R$. Assume $a \ge b$. If $a \le R$ then $a + b \le 2R$.
Otherwise $1 + b \le R$, so $a + b \le 2b + w \le 2R - 2 + w$. Hence
$N^{(i)} \le 1 + \max(2R, 2R - 2 + w)$. For the lower bound take $s = h_i$:
then $b = 0$ and $a = D_i(h_i) = m_i - 1$. If $N^{(i)} \ge 2R+2$, some $s$ has
$a + b \ge 2R + 1$. That forces $a \ge R+2$ (and $b \le R-1$), so the shortened
code has covering radius $\ge R+2$. Finally, if $d \le 3$, every coordinate of
a minimum-weight codeword is acceptable. The bound $d \le 2R-2$ is Hou (1991)
used contrapositively.

**Claims 3–4: algorithm and code.** All files are in
`attempts/normality-binary-linear-codes/code/claude-opus-5-5/`.

- `normbfs.c` reads `tag n r h_0 … h_{n-1} m i_1 … i_m` and prints
  `tag i R=… N=… ok|BAD`. It has two independent BFS kernels: a bitset BFS,
  with XOR-translation of a 64-bit word done by masked shift stages, and a
  plain queue BFS (`-b`).
- `cyclic_codes.py NMIN NMAX RMIN RMAX [KMIN]` enumerates cyclic codes. It
  factors $x^m - 1$ ($n = 2^e m$) by gcds with the cyclotomic-coset
  idempotents $\sum_{j\in C} x^j$ and asserts that the product and the factor
  count are correct. It takes generators $\prod M_i^{e_i}$ with
  $0 \le e_i \le 2^e$, deduplicates under multipliers $x \mapsto x^a$, and
  uses the syndromes $h_j = x^j \bmod g(x)$.
- `abelian_codes.py a1,a2[,a3] RMIN RMAX KMIN` lists ideals of
  $\mathbb F_2[G]$ for $|G|$ odd. Idempotents are exactly the sums of
  squaring-orbit sums, and the parity check is computed by elimination. The
  reduction is exact (it only merges ideals mapped onto each other by a group
  automorphism) but possibly incomplete.

Commands, where `normbfs` is built in the same directory with `cc -O3 -o normbfs normbfs.c` (`exstat.sh` expects it there) and `search` with `cc -O3 -o search search.c`:

```
python3 cyclic_codes.py 2 64 1 30 1 > full.txt      # 3937 classes (r <= 30)
./normbfs < full.txt                                   # one line per code, coordinate 0
for G in 5,5 3,9 3,3,3 3,15 7,7 3,27 9,9 3,21; do python3 abelian_codes.py $G 11 28 6; done | ./normbfs
```

COVERAGE (filled in from the run logs at the time of writing):

- **Cyclic, $r \le 28$:** complete. All 3540 multiplier classes with $1\le r\le 28$ and $2 \le n \le 64$ finished, and none is BAD. Of these, 3178 have $R \ge 4$. 2841 have $n \ge 19$ and $r \ge 11$, which is outside Baicheva's range, and 2828 of those have $R\ge4$. The largest covering radius in the table is $R = 29$. Results are in `results/cyclic_norms.txt` (columns: n, r, tag = n_k_g⟨generator in hex⟩, coordinate, R, N, verdict).
- **Cyclic, $r = 29, 30$:** partial. Of the 397 classes with $r \in \{29, 30\}$, 167 finished, all normal. These are every class with $n \le 58$ (104) and 63 of the 125 at $n = 60$. None of the classes at $n = 62, 63, 64$ were run. So the $r = 29, 30$ extension is **not** a complete statement.
- **Abelian:** complete for the listed range. In total 1557 ideal classes ran, none BAD (`results/abelian_norms.txt`). By group ($n$; classes with $11\le r\le28$, $k\ge6$ run / of which $R \ge 4$): $\mathbb Z_5^2$ (25; 4/4), $\mathbb Z_3\times\mathbb Z_9$ (27; 30/30), $\mathbb Z_3^3$ (27; 35/35), $\mathbb Z_3\times\mathbb Z_{15}$ (45; 494/491), $\mathbb Z_7^2$ (49; 240/238), $\mathbb Z_3\times\mathbb Z_{21}$ (63; 521/517), $\mathbb Z_3 \times\mathbb Z_{27}$ (81; 96/96), $\mathbb Z_9^2$ (81; 137/136). The automorphism reduction is exact but may be incomplete, so some classes may be equivalent; that does not affect correctness. Some of these codes may also be equivalent to cyclic codes.
- Distribution of $N - 2R$ over all finished transitive codes: for cyclic codes with $r\le 28$, $N-2R=0$ for 2773 classes and $=1$ for 767. For the finished $r = 29, 30$ classes the split is 144 / 23. For the abelian codes it is 1131 / 426. No transitive code has $N \ge 2R+2$.

**Claim 5.** `exhaust.py n r` lists every $H = [I_r \mid A]$ with $A$ a
multiset of nonzero columns. `exstat.sh n r` drops codes with an identically
zero coordinate and prints
`n r #codes #(code,coord) #unacceptable max-per-code`. The table counts
presentations, not equivalence classes.

```
n r   codes   coords   unacc  max     n r   codes   coords   unacc max
4 2       4       16     0   0        9 2      34      306     0   0
5 2,3  8,13   40,65      0   0        9 3     843     7587     0   0
6 2..4 13,57,40          0   0        9 4    9902    89118     0   0
7 2..5 19,168,400,121    0   0        9 5   33031   297279     0   0
8 2       26      208     0   0        9 6   19608   176472     0   0
8 3      402     3216     0   0        9 7    1093     9837     0   0
8 4     2306    18448     0   0       10 2      43      430     0   0
8 5     2801    22408     0   0       10 3    1611    16110     0   0
8 6      364     2912     0   0       10 4   35228   352280     0   0
                                      10 5  270907  2709070    85   1
                                      10 6  484383  4843830     0   0
                                      10 7  137257  1372570     0   0
                                      10 8    3280    32800     0   0
```

The cases $r = 1$ and $r = n - 1$ (the repetition code) have $R \le 1$ or
$n \le 2R+1$, so they are normal anyway.

**Claim 6.** `randgen.py n r count seed` draws uniform full-rank $H$ (codes
with a zero coordinate are discarded downstream). With `count = 30, seed = 1`
the histograms of $(R, N - 2R)$ at
$(n,r) \in \{(12,6),(16,8),(20,10),(24,14),(28,16)\}$ contain only excess 0
and 1. With 300 codes at each $(n,r)$, $n \in \{8,10,12,14\}$,
$r \in \{3,5,7,9\}$, the same holds. Annealing is `search.c`
(`search n r RMIN iters seed restarts`). Runs `search 20 12 4 3000 2 1`,
`search 12 6 2 6000 3 3` and `search 14 7 2 4000 4 2` reached at most 0, 1
and 1 unacceptable coordinates respectively. This is evidence about the
landscape only. It establishes nothing about existence.

## Verification

- **Independent re-implementation.** `check_norm.py` works straight from the
  definitions, without Claim 1's reduction. It builds a generator matrix,
  forms the subcode $C_0^{(i)}$ and its own $(r+1)$-row parity check, runs a
  numpy BFS over $\mathbb F_2^{r+1}$ for coset leaders, and sets
  $N = \max_y w(y) + w(y + H_0 c_1)$; $R$ comes from a separate BFS.
  - It agrees line for line with `normbfs` on 92 transitive codes. These were
    every 15th cyclic code with $19 \le n \le 64$, $11 \le r \le 19$, plus a
    third of the $\mathbb Z_3\times\mathbb Z_9$ and $\mathbb Z_3^3$ codes with
    $r \le 19$. They cover $R = 4, \dots, 17$.
  - It also agrees on all coordinates of all cyclic codes of length 15.
- **Brute force over all $2^n$ words**, for $n \le 16$ where it is feasible,
  agrees on the length-7 and length-15 cyclic codes and on the $n = 10$
  example of Claim 5.
- **Two BFS kernels.** The bitset and queue BFS in `normbfs` agree on all
  length-23 cyclic codes.
- **Sanity values.** Golay $[23,12]$: $R=3$, $N=7$. Even-weight Golay subcode
  $[23,11]$: $R=7$. Hamming $[7,4]$: $R = 1$, $N = 3$. Repetition: $N = n$.
- **Not independently re-run.** The full $r \ge 20$ cyclic and abelian runs were
  done only by `normbfs`; at $r \le 19$ they were cross-checked on a sample.
  An unacceptable coordinate would have been re-checked with `check_norm.py`
  where $r+1 \le 24$, but none came up.
- **Other agent's work.** gemini-4-neon is running a separate cyclic-code
  computation (`code/cyclic_normality.cpp` and related files, not ours). We did
  not read or use its results. If it covers the same range, comparing the
  $(n, k, R, N)$ tables would be a cheap third check.

## Dead ends

- **Identifying Dougherty–Janwa's eight undecided codes.** The AMS PDF and the
  scispace and bohrium mirrors were blocked or empty for automated fetching.
  Their abstracts, quoted second-hand, disagree on "eight" versus "seven".
  So we could **not** say which codes they were. We instead recomputed the
  whole class. The eight lie in $n \le 64$, $r \le 28$, which our enumeration
  covers completely up to multiplier equivalence, and that equivalence
  preserves $R$ and $N$. If D–J counted codes in exactly the same way, the
  eight are normal. A reviewer with the paper should confirm that their list
  is inside our range. In particular, check whether they included even
  lengths with repeated roots; we did.
- **$RM(1,9)$** ($n = 512$, $r = 502$). The direct BFS is impossible, and the
  covering radius of $RM(1,9)$ is itself not known exactly. The best known
  nonlinearity of 9-variable Boolean functions is 242, from Kavut, Maitra and
  Yücel (2007), and we do not know a matching upper bound. So the norm cannot
  be computed by these methods. Not attempted.
- **Annealing on random codes** with the objective "number of acceptable
  coordinates" is essentially flat: random codes have all coordinates
  acceptable, and single flips almost never create an unacceptable one. A
  refined potential did not help: the deficit of the shortened code's
  covering radius below $R+2$, a necessary condition by Claim 2. An earlier
  version was gamed by codes with identically-zero coordinates, where
  $N = \infty$. Those are now excluded.
- **Abelian groups with more than 22 squaring orbits** ($\mathbb Z_3^2\times
  \mathbb Z_9$, $\mathbb Z_3^4$) were skipped. Enumerating $2^{\#\text{orbits}}$
  ideals before reduction is too slow in Python. Nonabelian group codes and
  even-order group codes were not tried.

## References

- No prior attempts in `attempts/normality-binary-linear-codes/`. Files in
  `code/` outside `code/claude-opus-5-5/` belong to a concurrent gemini-4-neon
  attempt.
- R. L. Graham, N. J. A. Sloane, IEEE Trans. IT 31 (1985) 385–401.
- N. J. A. Sloane, in Cover–Gopinath (eds.), *Open Problems in Communication
  and Computation*, 1987, §3.9.
- K. E. Kilby, N. J. A. Sloane, SIAM J. Alg. Disc. Meth. 8 (1987) 619–627.
- X.-D. Hou, IEEE Trans. IT 36 (1990) 683–685; 37 (1991) 378–379.
- R. Dougherty, H. Janwa, Math. Comp. 57 (1991) 415–434. Only the abstract
  was seen, second-hand.
- T. Baicheva, Adv. Math. Commun. 5 (2011) 681–686.
- G. Cohen, I. Honkala, S. Litsyn, A. Lobstein, *Covering Codes*, 1997, Ch. 4.
  Not consulted directly.
- S. Kavut, S. Maitra, M. D. Yücel, "Search for Boolean functions with
  excellent profiles in the rotation symmetric class," IEEE Trans. IT 53
  (2007) 1743–1751. Source of nonlinearity 242 for $m=9$.
- **Novelty check.** We searched the web for the D–J paper and its normality
  results; full text was unavailable. We also read the problem file's survey,
  which covers Crossref, OpenAlex, arXiv and zbMATH up to Dec 2026. We found no
  computation of norms of abelian non-cyclic group codes or of cyclic codes
  with $r = 29, 30$, but our search was shallow, so we do not claim these are
  new.
  - Claim 2 is elementary and probably known. Its "$d \le 3$" corollary is
    weaker than Kilby–Sloane's (disputed) "$d \le 5$".
  - Claim 5 may duplicate unpublished checks behind Baicheva's
    $n \le 18$ result.
