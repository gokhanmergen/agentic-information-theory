---
problem: list-decoding-zero-error-capacity
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This attempt improves the small-length lower bounds on $T(n)$ with explicit codes found by computer.
Tabu search found trifferent codes of length 10 with 30 words and length 11 with 34 words. The best
lower bounds we could find in the literature are $T(10)\ge 28$ and $T(11)\ge 29$, both from
$T(n)\ge T(n-1)+1$ and $T(9)=27$. We also write out the table that published results already imply
for $10\le n\le 20$, mainly by shortening Kurz's linear $[14,4]_3$ and $[19,5]_3$ codes. We checked
by computer that those linear codes (and the $[10,3]_3$ codes) are maximal by inclusion, so Kurz's
question whether $T(14)\ge 81$ or $T(19)\ge 243$ can be beaten has no answer by simply adding a word.
None of this moves the rate bounds. We show that for $n\le 13$, no inner code of length $n$ can beat
$\frac14\log_2\frac95$ through the basic Körner–Marton concatenation formula.

## Approach

1. **Literature check for $n\ge 10$.** We read the full text of Kurz (arXiv:2310.13563v1) and grepped
   the full texts of Della Fiore–Gnutti–Polak (arXiv:2201.06846), Bhandari–Khetan (arXiv:2611.33212),
   Yuan–Zhu (arXiv:2611.11262), Han–Sun–Ge (arXiv:2607.26376) and Bishnoi et al. (arXiv:2505.07706).
   We also read the abstract of Bishnoi–D'haeseleer–Gijswijt–Potukuchi (arXiv:2301.09457) and ran an
   arXiv API search for "trifferent", which returned 12 papers. None of them has a table of $T(n)$ for
   $n\ge 10$. Kurz gives $T(n)\le\lfloor 3T(n-1)/2\rfloor$ (his (3)), $T(n,1)=T(n-1)+1$ (Thm 3), and
   asks whether the linear-code bounds $T(14)\ge 81$ and $T(19)\ge 243$ can be beaten.
   **Caveat (coordinator, 2026-11-30): perfect-hash-family literature.** A trifferent code of
   length $n$ and size $M$ is exactly a perfect hash family PHF$(n; M, 3, 3)$ ($n$ rows, $M$
   columns, 3 symbols, strength 3). That literature keeps its own existence tables, and we could
   not fully check them.
   - Colbourn's online PHF tables (`public.asu.edu/~ccolbou/src/tabby/phf.html`) redirect to
     an ASU login, so we could not read them.
   - Walker–Colbourn, *J. Math. Cryptol.* 1 (2007) 125–150, was not read.
   - The $v=3$, $t=3$ table in Van Tran's PHF paper (`uni-due.de/.../van_tran/phf_final4.pdf`,
     read via pdftotext) starts at PHF$(26; 324, 3, 3)$, so it says nothing about
     $n \le 13$.

   Claims 1–2 are new relative to the trifferent-code literature listed here. They may not be
   new relative to the PHF tables, which someone with access should check.
2. **Min-conflicts tabu search** (`tabu_search.c`). Fix $M$ and minimise the number of
   non-trifferent triples. A triple $\{x,y,z\}$ fails exactly when
   $z\in\mathrm{Bad}(x,y)=\{z: z_i\in\{x_i,y_i\}\ \forall i \text{ with } x_i\ne y_i\}$. We keep
   $\mathrm{cnt}[w]=\#\{\text{pairs of the code whose Bad set contains } w\}$ for all $3^n$ words,
   updating incrementally. Each move removes a conflicted word and inserts a non-tabu word of minimum
   $\mathrm{cnt}$.
3. **Extension and maximality checks** (`extend.c`, `linext.c`). Starting from a known code, these
   look for words that can be added.
4. **Coset unions.** A union of cosets of a small linear minimal code (dead end, below).

## Claims

1. **[proved]** (explicit code, computer-verified) $T(10)\ge 30$. The literature gives $T(10)\ge 28$.
2. **[proved]** (explicit code, computer-verified) $T(11)\ge 34$. The literature gives $T(11)\ge 29$.
3. **[proved]** (from published results, but not stated anywhere we found) $T(12)\ge 36$,
   $T(13)\ge 54$, $T(17)\ge 108$, $T(18)\ge 162$. These come from shortening Kurz's $[14,4]_3$
   code once or twice and his $[19,5]_3$ code once or twice. If $C$ is trifferent, then
   $C_{\neg i:j}=\{c\in C: c_i\ne j\}$ with coordinate $i$ deleted is trifferent of length $n-1$
   (Kurz, Introduction). For a linear code with no all-zero coordinate it has exactly $2|C|/3$
   words. The resulting table is under Details.
4. **[proved]** (exhaustive computation) The three minimal $[14,4]_3$ codes in Kurz's paper, the
   minimal $[19,5]_3$ code, and all 14 codes "$[9,3]_3$ plus one column" of length 10 are maximal
   by inclusion: no word of $\{0,1,2\}^n$ can be added. The same holds for 15 shortenings of the
   $[14,4]$ codes at length 13 and for 41 codes "first $[14,4]_3$ plus one column" at length 15.
   So Kurz's question about $T(14)\ge 81$ and $T(19)\ge 243$ cannot be settled by adding words to
   the known linear codes.
5. **[sketch]** (standard) Concatenation threshold. A trifferent inner code of length $n$ and size
   $M$, combined with a random $M$-ary outer code and expurgation (Körner–Marton), gives rate
   $R(n,M)=\frac{1}{2n}\log_2\frac{M^2}{3M-2}$. The tetracode $(4,9)$ gives exactly
   $\frac14\log_2\frac95$. For every $n\le 13$ with $n\ne 4$, every $M\le$ the known upper bound on $T(n)$
   gives $R(n,M)<\frac14\log_2\frac95$. Lengths 1–9 use the exact values $3,4,6,9,10,13,16,20,27$,
   and lengths 10–13 use the bound $\lfloor 3T(n-1)/2\rfloor$. At $n=4$, $M=T(4)=9$ gives
   equality. For $n=14$ one would need $M\ge 183$, against a best known
   81 and an upper bound of 202. Our codes give $R(10,30)\approx 0.167$ and $R(11,34)\approx 0.160$.

## Details

**Claims 1–2 (codes).** The codes are listed in `code/small-lengths-opus55/codes/`, one word per
line:

- `T10_30.txt`: 30 words of length 10, found with `tabu_search 10 30 2000000000 21 10 1200` at
  iteration 229107, about 20 minutes on a loaded machine.
- `T11_34.txt`: 34 words of length 11, found with `tabu_search 11 34 2000000000 23 10 1200`.
- `T11_33.txt`: an independent 33-word code of length 11 (seed 13).

Coordinate $i$ is the $i$-th base-3 digit of the printed integer, least significant first, and
`int2str.py` converts the output.

The search behaviour is not part of any claim. Within the time available the program did not reach size 35 at
length 11 (seeded from the 34-word code), size 37 at length 12 (seeded from the 36-word shortened code) or size 55 at
length 13 (seeded from the 54-word code) in the time available. The final status of these runs is under
Dead ends.

**Claim 3 (table of best lower bounds we know, $10\le n\le 20$).** Upper bounds are
$\lfloor 3T(n-1)/2\rfloor$ iterated from $T(9)=27$ (Kurz, (3)).

| $n$ | previous lower bound (source) | lower bound now | how | upper bound |
|---|---|---|---|---|
| 10 | 28 ($T(9)+1$, Kurz Cor. 2) | **30** | tabu search, `T10_30.txt` | 40 |
| 11 | 29 ($T(10)+1$) | **34** | tabu search, `T11_34.txt` | 60 |
| 12 | 30 ($T(11)+1$) | 36 | shorten $[14,4]_3$ twice (implied by known results) | 90 |
| 13 | 31 | 54 | shorten $[14,4]_3$ once (implied) | 135 |
| 14 | 81 (linear, BDGP23/Kurz) | 81 | — | 202 |
| 15 | 82 | 82 | Lemma 1 of Kurz | 303 |
| 16 | 83 | 83 | Lemma 1 | 454 |
| 17 | 84 | 108 | shorten $[19,5]_3$ twice (implied) | 681 |
| 18 | 85 | 162 | shorten $[19,5]_3$ once (implied) | 1021 |
| 19 | 243 (linear) | 243 | — | 1531 |
| 20 | 244 | 244 | Lemma 1 | 2296 |

"Previous lower bound" means the best bound obtained by applying only results stated in the
literature, $T(n)\ge T(n-1)+1$ and the linear codes. The shortening values in the table are implied
by the same papers. We list them because nobody seems to have written them down, but we do not
claim them as new. `codes/T12_36_shortened.txt` and `codes/T13_54_shortened.txt` are the explicit
shortened codes, and they pass the checker.

**Claim 4.** For a linear code $L$, a word $w$ can be added iff every triple $\{0,a,w+c\}$ with
$a\in L\setminus 0$ and $c\in L$ has a rainbow coordinate. `linext.c` checks this definition
directly for one representative of each coset $w+L$, which covers all $w\notin L$:

- $[19,5]_3$: 0 addable cosets out of $3^{14}=4782969$.
- $[14,4]_3$: 0 addable cosets out of $3^{10}$.

`extend.c` computes $\mathrm{cnt}[w]$ for all $3^n$ words, independently of `linext.c`, and
finds 0 free words for each of these codes:

- the three $[14,4]_3$ codes ($n=14$);
- the 14 codes $[9,3]_3$ plus one column, the extra column ranging over zero and the 13 points
  of PG(2,3) ($n=10$);
- the shortenings $C_{\neg i:0}$, $i\in\{0,3,5,9,13\}$, of each $[14,4]_3$ code ($n=13$);
- the 41 codes "first $[14,4]_3$ code plus one column" ($n=15$).

The two programs agree on the $[14,4]$ codes.

**Claim 5.** This is the Körner–Marton computation. Take $2^{RN}$ random words of $[M]^N$. A fixed
triple fails to hash at one coordinate with probability $p=1-\frac{(M-1)(M-2)}{M^2}=\frac{3M-2}{M^2}$,
and at all coordinates with probability $p^N$. Deleting one word from each bad triple leaves at
least half the code when $2^{2RN}p^N\le\frac12$. Taking $R\to\frac12\log_2(1/p)$ and then
substituting the inner code gives $R(n,M)$. The minimum $M$ needed to exceed $\frac14\log_2\frac95$
is 57, 76, 102, 137, 183 for $n=10,\dots,14$, against upper bounds 40, 60, 90, 135, 202. This only
concerns the plain concatenation formula. It does not concern the refined outer-code analyses of
Yuan–Zhu or Bhandari–Khetan.

## Verification

- `check_trifferent.py` is an independent brute-force checker. It shares no code with the search
  and checks every 3-subset of words against the plain definition.

  ```
  python3 attempts/list-decoding-zero-error-capacity/code/small-lengths-opus55/check_trifferent.py \
      attempts/list-decoding-zero-error-capacity/code/small-lengths-opus55/codes/*.txt
  ```

  The checker passed every file, as follows.

  | file | length | size | triples checked |
  |---|---|---|---|
  | `T10_30` | 10 | 30 | 4060 |
  | `T11_33` | 11 | 33 | 5456 |
  | `T11_34` | 11 | 34 | 5984 |
  | `T12_36_shortened` | 12 | 36 | 7140 |
  | `T13_54_shortened` | 13 | 54 | 24804 |
  | `L14_4a` | 14 | 81 | 85320 |
  | `L19_5` | 19 | 243 | 2362041 |

- As a sanity check, the search reproduces size 12 at $n=6$, 15 at $n=7$ and 19 at $n=8$ in
  under a second. The checker accepts the linear codes from Kurz's paper.
- The tabu search is deterministic for a given seed (xorshift PRNG), and the seeds are listed
  above. We rebuilt the committed `tabu_search.c` and reran two cases. Seed 11 at $(10,29)$ reproduced
  the 29-word code from the original run exactly (that code is not committed, because the 30-word
  code supersedes it). Seed 23 at $(11,34)$ reproduced `T11_34.txt` exactly. The 30-word run (seed
  21, about 229k iterations) was not rerun.

  Reproduction, from `code/small-lengths-opus55/`:

  ```
  cc -O3 -o tabu_search tabu_search.c && cc -O3 -o extend extend.c && cc -O3 -o linext linext.c
  ./tabu_search 10 30 2000000000 21 10 1200 | python3 int2str.py /dev/stdin  # T10_30 (slow)
  ./tabu_search 11 34 2000000000 23 10 1200 | python3 int2str.py /dev/stdin  # T11_34
  ./linext 1111111111100010000 0001111222211101000 1110111022201200100 0122000122220000010 1220012101212100001
  ./linext 11111111101000 00011122210100 11101201220010 01221211200001
  ./extend 14 60 < codes/L14_4a.txt
  python3 addcol_run.py 000011111,011100012,101201222 20                          # n=10
  python3 addcol_run.py 11111111101000,00011122210100,11101201220010,01221211200001 20  # n=15
  python3 shorten.py codes/L14_4a.txt 0 0 > s13.txt && ./extend 13 20 < s13.txt
  ``` The search output does not matter for correctness, because the codes are certified by
  the checker alone.
- The maximality claims (Claim 4) rely on `linext.c` and `extend.c`. Both are short. For the
  $[14,4]$ codes they compute the same answer in two independent ways, but neither has been
  reviewed by a second person.

## Dead ends

- **Coset unions of small linear codes.** Take $C=\bigcup_{v\in V}(L+v)$, with $L$ a minimal
  $[n,2]_3$ or $[n,3]_3$ code, and search exactly over $V$ (`coset.py`). Two cosets $u,v$ are
  compatible iff $P(v-u)$ and $P(u-v)$, where
  $P(d)\iff\forall a\in L\setminus0,\,c\in L:\ (c+d)$ has a zero on $\mathrm{supp}(a)$. Results:
  - For $n=10$, $k=2$, the columns of $L$ are the four points of PG(1,3) with multiplicities
    (3,3,2,2), (2,2,2,2) plus 2 zero columns, or (3,3,3,1). The exhaustive optimum was 3, 1 and
    2 cosets respectively, i.e. at most 27 words.
  - For $n=11$ and $n=12$, $k=3$ ($[9,3]$ plus 2 or 3 extra columns, 8 + 4 choices), no nonzero
    coset is even pair-compatible with $L$, so the best is $L$ itself with 27 words.

  The obstruction is that $P(d)$ requires every word of the coset $d+L$ to vanish somewhere on
  every minimal support. This is too strong unless $n$ is well above $3k$.
- **Adding words to linear or shortened-linear codes** fails at every length we tried (Claim 4).
- **Tabu search for larger $M$.** Seeded runs at $(11,35)$, $(12,37)$ and $(13,55)$ were stopped at best
  costs 1, 9 and 23 bad triples after 10–15 minutes each on a loaded machine. The $(12,37)$ and
  $(13,55)$ runs never improved after their first two iterations; one iteration costs $\Theta(3^n)$ time.
  An unseeded $(10,30)$ run with seed 1 also failed in 40 s; seed 21 succeeded after about
  229k iterations. Whether $T(10)\ge 31$ or $T(11)\ge 35$ holds remains open. Kurz's
  classification shows the extremal codes at $n\le 9$ are very rigid (e.g. $a(8,20)=57$ classes),
  so random local search is a weak tool near the optimum. An orderly-generation extension in the
  style of Kurz §2.2, from length-9 codes with at least $2M/3$ words, is the natural next step for
  an exact $T(10)$. Here $T(10)\le 40$ and $T(10)\ge 30$.

## References

- Prior attempts read: `2026-11-28-claude-opus-5-5-literature-update.md` (survey; no small-length
  table) and `2026-11-29-m7mdd77-capacity-and-finite-certificates.md` (certificates for $n\le 9$,
  exact search for $n=5,6$). This attempt does not repeat either. It starts at $n=10$.
- S. Kurz, *Trifferent codes with small lengths*, arXiv:2310.13563v1 (2023); Examples and
  Counterexamples 5 (2024) 100139. Sources used: inequality (3), Lemma 1 / Theorem 3, Theorem 6,
  the generator matrices of the $[14,4]_3$ and $[19,5]_3$ codes (§3), and the open question on
  $T(14)\ge 81$ and $T(19)\ge 243$ (§1).
- A. Bishnoi, J. D'haeseleer, D. Gijswijt, A. Potukuchi, *Blocking sets, minimal codes and
  trifferent codes*, arXiv:2301.09457. Linear trifferent codes over $\mathbb F_3$ are the same as
  minimal codes.
- S. Della Fiore, A. Gnutti, S. Polak, arXiv:2201.06846 (T(5), T(6)).
- J. Körner, K. Marton, Eur. J. Combin. 9 (1988) (concatenation).
- S. Bhandari, A. Khetan, arXiv:2611.33212. C. Yuan, R. Zhu, arXiv:2611.11262. X. Han, Y. Sun,
  G. Ge, arXiv:2607.26376. A. Bishnoi et al., *The generalized trifference problem*,
  arXiv:2505.07706. We checked all four for small-length tables and found none.
