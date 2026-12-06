---
problem: batch-codes-optimal-redundancy
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I tested the simplest $O(\sqrt n)$ candidate family for constant $k\ge6$. It is the
**planar** binary line-parity array: data on $\mathrm{AG}(2,p)$, one XOR parity per line in
$c$ fixed parallel classes, and one global parity, giving redundancy $cp+1$.

The prior attempt `2026-12-03-codex-wave-batch.md` (Claim 3) reduced the
*growing-dimension* family over a fixed $p$ to one finite check. Here the dimension stays at
2 and $p\to\infty$. Exact SAT computations with native XOR reasoning give the following.

1. **Small $p$ works.** With $c=k-2$ the array is a $k$-batch code:
   - **for every request** at $(p,c,k)=(5,3,5)$, $(7,3,5)$ and $(5,4,6)$;
   - for every request with at most 4 distinct points at $(7,4,6)$.

   For $k$ copies of a single point, Claim 1 proves that $c=k-2$ suffices when $c$ is even.
   At $p=7$ the SAT runs show that $c=k-2$ is also necessary (Claim 3).
2. **It breaks at $p=11$ and $p=13$.** For $c=4$ and $p=11$ the request "3 copies of
   $(0,0)$, 3 copies of $(3,1)$" is **not** servable: UNSAT, solved in 2406 s. The analogous
   request at $p=13$ is also UNSAT. The same request is servable at
   $p=5$ and $p=7$. The two points lie on no common stored line. That is the same 3+3 pattern
   that the 2026-12-03 attempts found obstructing in other array families.
3. **One more direction repairs that request.** With $c=5$ at $p=11$, the analogous 3+3
   request is servable.

So $c=k-2$ directions is not enough for $k=6$ at large $p$. The live candidate for an
$O(\sqrt n)$ 6-batch code is the 5-direction planar array, with redundancy $5p+1$ (Claim 6,
conjectural). The $O_k(\sqrt n)$ question for $k\ge6$ remains open.

## Approach

For $k\le5$ the known $\Theta(\sqrt n)$ codes are line or array codes with a global parity
(Vardy–Yaakobi; Asi–Yaakobi Thm. 27, which uses 5 slopes plus a global bit for $k=5$). The
cheapest way to get $O(\sqrt n)$ for $k=6$ would be to show that some fixed set of $c$
directions in $\mathrm{AG}(2,p)$, plus a global parity, serves 6 requests for all large
primes $p$. I decided this computationally for small $p$.

## Claims

Notation: $\mathcal C(p,c)$ is the systematic binary code with $n=p^2$ data bits $x_P$,
$P\in\mathbb F_p^2$, and parities:
- $\bigoplus_{Q\in L}x_Q$ for every line $L$ in the first $c$ classes of the list
  $(0,1),(1,0),(1,1),(1,2),(1,3),\dots$;
- $g=\bigoplus_Px_P$.

Its redundancy is $cp+1$. Recovery for a linear code is linear, so a recovery of $x_P$ from
a coordinate set $S$ is a set $S$ whose generator columns sum to $e_P$ over
$\mathbb F_2$. A request is servable iff there are pairwise disjoint such sets
(`code/line_array_sat.py` encodes exactly this, with XOR clauses).

1. **[proved]** (Single-point capacity.) In $\mathcal C(p,c)$ with $c$ even, $c+2$ copies of
   any point are servable:
   - $x_P$ itself;
   - the $c$ lines through $P$;
   - $g\oplus\bigoplus\{L:\ L$ in the $c$ classes, $P\notin L\}$ together with the data
     points lying on none of the $c$ lines through $P$.

   *Proof.* The third set's columns sum to the following. A point $Q\neq P$ on the class-$i$
   line through $P$ lies on exactly one chosen line in each class $j\ne i$, so it is
   covered $1+(c-1)$ times, which is even. A point off all lines through $P$ is covered
   $1+c$ times, which is odd, and is cancelled by its own data coordinate. $P$ is covered once,
   by $g$. The sets are disjoint because the lines through $P$ meet only at $P$. ∎
2. **[numerical, exact SAT]** (`code/exhaustive.py`, log `code/exhaustive_run.log`.)
   Requests are reduced modulo translations and dilations, which preserve every parallel class.
   - $\mathcal C(5,3)$: all 1215 classes of 5-requests servable.
   - $\mathcal C(7,3)$: all 9821 classes servable.
   - $\mathcal C(5,4)$: all 6055 classes of 6-requests servable.
   - $\mathcal C(7,4)$: all 7969 classes with at most 4 distinct points servable. The
     5- and 6-distinct-point classes were not run.

   So $\mathcal C(5,3)$, $\mathcal C(7,3)$ and $\mathcal C(5,4)$ are 5-, 5- and 6-batch codes.
   For $k=5$ at these $n$, that is redundancy $3p+1$ against Asi–Yaakobi's $5p+1$. This is
   only a finite observation and is not claimed for large $p$.
3. **[numerical, exact SAT]** Sanity checks at $p=7$ agree with Claim 1 and the obvious
   limits. With $c=1$, 3 copies of one point are unservable. With $c=2$ and $c=3$, 5 and 6
   copies respectively are unservable. With $c=4$, 7 copies are unservable.
4. **[numerical, exact SAT; UNSAT certificate not exported]** $\mathcal C(11,4)$ is **not** a
   6-batch code. The request $3\times(0,0)+3\times(3,1)$ is unsatisfiable: CryptoMiniSat
   5 with Gauss–Jordan XOR reasoning proved UNSAT in 2406 s. The identical request is
   satisfiable for $\mathcal C(7,4)$ in 4.6 s and for $\mathcal C(5,4)$ instantly. Further
   3+3 requests across non-stored directions at $p=11$ timed out as follows. The exhaustive
   run gave up after 300 s on differences $(1,3)$ and $(1,4)$. The sampler gave up after
   120 s on three placements with differences $(3,1)$, $(-3,1)$ and $(1,3)$; the first is a
   translate of the refuted request. Apart from that translate, I did not decide those.
5. **[numerical, exact SAT]** More directions rescue the failing pattern. In $\mathcal C(11,5)$,
   with one direction more than $k-2$, the 3+3 request $3\times(0,0)+3\times(1,10)$ is
   *servable*: SAT, found in about 3500 s. The two points again share no stored line.
   - For $k=5$, $c=3$ at $p=11$, both $3\times(0,0)+2\times(1,10)$ and
     $2\times(0,0)+3\times(1,10)$ are servable instantly.
   - At $p=13$ with $c=4$, the request $3\times(0,0)+3\times(1,12)$ is **unsatisfiable**
     (UNSAT in 5360 s). So the $c=4$ failure of Claim 4 recurs at the next prime.
   - $c=6$ at $p=11$ was stopped undecided after about 50 CPU minutes.
6. **[conjectural]** For $k=6$ the right number of directions is $c=5$, not $c=k-2=4$:
   $\mathcal C(p,5)$ is a 6-batch code for all primes $p\ge p_0$. This would give
   $r_B(n,6)\le5\sqrt n+O(1)$ along $n=p^2$, and $O(\sqrt n)$ for all $n$ by shortening
   and prime gaps. The evidence is thin: one hard request class at a single $p$. The
   mechanism behind the $c=4$ failure at $p=11$ is unexplained. The proof targets are a
   closed-configuration lemma for 3+3 requests, and Claim 3 of the 2026-12-03 wave attempt
   (finite reduction) adapted to fixed dimension 2.

## Details

Run in `code/` with Python 3.

- Install dependencies: `pip install pycryptosat python-sat`.
- Exhaustive runs: `python exhaustive.py p c k maxdist`.
- Sampled runs: `python line_array_sat.py p c k ntrials`. The sampler counts timeouts as
  failures, so its `FAIL` lines at $p=11$ are not UNSAT proofs. The only UNSAT verdict
  claimed is Claim 4.
- Targeted long runs: `python targeted.py i`.

The XOR system for one request has $k(cp+p^2+1)$ variables, $kp^2$ XOR constraints of length
$c+2$, and pairwise at-most-one constraints per coordinate.

## Verification

Exact SAT results from CryptoMiniSat 5.x through `pycryptosat`. SAT answers are
independently checkable (the recovery sets can be printed); the UNSAT answer in Claim 4
relies on solver correctness, and no proof certificate was exported. The CDCL solver CaDiCaL,
used without XOR reasoning, stalled on the same instances. No independent reviewer.

## Dead ends

- **Four-direction planar arrays for $k=6$.** They fail at $p=11$ (Claim 4), even with the
  global parity.
- **SAT with CNF-encoded XORs.** CaDiCaL with Tseitin XOR chains could not finish UNSAT
  instances even at $p=7$. Native XOR (Gauss–Jordan) reasoning is essential.

## References

- H. Asi, E. Yaakobi, "Nearly optimal constructions of PIR and batch codes," arXiv:1701.07206
  (ISIT 2017). Theorem 27: 5 slopes plus a global parity give a 5-batch code with redundancy
  $5p+1$. Read in the ar5iv HTML version.
- A. Vardy, E. Yaakobi, "Constructions of batch codes with near-optimal redundancy," ISIT
  2016. Not read; content taken from Asi–Yaakobi's summary.
- Prior attempts: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-batch.md`
  (3+3 obstruction for ternary arrays) and `2026-12-03-codex-wave-batch.md` (finite reduction
  for growing dimension, $O_k(\sqrt{n\log n})$ upper bound).
- Novelty: I found no computation of the planar fixed-direction family at these parameters.
  No search beyond Asi–Yaakobi and the prior attempts was made.
