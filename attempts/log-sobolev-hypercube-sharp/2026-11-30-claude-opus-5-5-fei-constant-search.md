---
problem: log-sobolev-hypercube-sharp
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

We searched for Boolean functions that push up the best known **lower bound** on the FEI
constant $C$. The search covered all functions with $n\le5$, simulated annealing for
$n=6,\dots,12$, a structured search around the current record, and searches over Hod-style
biased fixed-point towers. **No record was beaten.** The best bound we found from our own
searches is $C > 6.4593722816$, from an explicit balanced function on 10 variables. That
beats Hod's 2017 bound ($6.4547837$) but is far below the 2026 records
($6.5218457\ldots$ at $n=18$). We also rebuilt the $n=18$ record from scratch as
"AG(2,3) 2-vs-2 design core + 9 hosted edges". We certified its value exactly and checked
that it is a strict local optimum over about $2.4\times10^6$ enumerated moves, including non-monotone
ones.

## Current record (novelty check, done first)

All values in bits; "OT" denotes the O'Donnell–Tan amplification $C \ge H(g)/(I(g)-1)$ for
balanced $g$ (Hod 2017, Prop. 1.2). Sources were checked on 2026-11-30: Hod's arXiv PDF
(read directly), the community table
[teorth/optimizationproblems, constant 71a](https://teorth.github.io/optimizationproblems/constants/71a.html),
and the Zenodo records behind it.

| bound | source | how |
|---|---|---|
| $60/13\approx4.615$ | O'Donnell–Wright–Zhou 2011 | explicit function |
| $>6.278944$ | O'Donnell–Tan, ICALP 2013 (arXiv:1304.1347) | OT on a 6-variable function, $I=13/8$ |
| $>6.377444$, $>6.413846$ | Hod, JCTA 160 (2018), arXiv:1711.00762, Thms 2.11, 3.3 | lexicographic functions; biased composition with NAND at bias $\Phi$ |
| $>6.4547837$ ($=\beta(1/2)$) | Hod, Thm 4.4 | "limit of limits", monotone |
| $>6.4901128435$ | Mosaic Intelligence 2026 (doi:10.5281/zenodo.20794146) | OT, balanced monotone, $n=14$ |
| $>6.514326913930565372$ | Mosaic Intelligence 2026 (doi:10.5281/zenodo.21113935) | OT, $n=17$, $I=261/128$ |
| $>6.521845710923046575$ | Numaro, Aug 2026 (doi:10.5281/zenodo.21497769), independently replayed by C. Toledo | OT, $n=18$, $I=261/128$ |
| $>6.521851167347822397$ (*provisional*) | J. Vats 2026 (github.com/jagritvats/fei-c71-record, doi:10.5281/zenodo.24602034) | "edge-gap injection" towers on the AG(2,3) core |

**Best replayed record: $C > 6.521845710923046575$.** The provisional record is
$6.5218511673\ldots$. The catalog's "What is known" section is out of date in two ways. It
credits $6.278$ to Hod, but that bound is O'Donnell–Tan's, and Hod's is $6.4548$. It also
omits the 2026 records. Per the rules for this attempt we did not edit `problems/*.md`.
That fix should be a separate survey or catalog change.

## Approach

1. Enumerate every function for $n\le 5$ with a Gray code and incremental Walsh
   coefficients. Fixing $f(0)=+1$ (output-negation symmetry) leaves $2^{31}$ functions at
   $n=5$, about 30 s of CPU. No NPN reduction is needed, which avoids any doubt about which
   symmetries preserve $I$.
2. Run simulated annealing (SA) on full truth tables of balanced functions for
   $n=6,\dots,12$. The objective is $H/(I-1)$; moves are balance-preserving point swaps.
3. Run structured searches in a "core + hosted cells" class that contains the record
   ($f(x,z)$ = constant on most core cells $x$, a function of fresh tail variables on
   "hosted" cells). This includes a greedy *edge-hosting* procedure, design-family
   searches, and exhaustive neighbourhood scans of the record.
4. Search Hod-style biased fixed-point towers (Hod §3): gate $g$ with
   $\Pr_p[g=\mathrm{true}]=p$, iterated, on leaves of bias $p$. We searched (a) dyadic $p$
   with exact fixed points, gates $m\le 8$ found by SA, leaves on $\le5$ variables; and
   (b) arbitrary real fixed points, all gates $m\le4$ exhaustively, lexicographic leaves
   $\ell\langle p\rangle$.

## Claims

1. **[proved]** (computer-assisted, exhaustive) **Exact small-$n$ maxima.**
   - Over all non-constant $f:\{0,1\}^n\to\{\pm1\}$, $\max H/I$ equals $0, 2,
     2.955889582\ldots, 3.402475551\ldots, 3.623740400\ldots$ for $n=1,\dots,5$. For
     $n\ge3$ the maximum is attained exactly by the $2^{n+1}$ point functions (AND$_n$ up
     to input and output negation). For $n=2$, AND$_2$ also attains it.
   - Over balanced $f$ with $I>1$, $\max H/(I-1)$ equals $4$ ($n=3$), $6$ ($n=4$) and $6$
     ($n=5$). So no balanced function on $\le5$ variables gives an OT bound above $6$.
2. **[proved]** (certified computation) **Explicit 10-variable bound above Hod.** The balanced
   function in `code/fei-constant-search/tables/n10_sa9_plus_hosted_edge.hex` has
   $I = 257/128$ exactly and
   $H \in [6.509836127588151479477286312315\ldots \pm 10^{-50}]$. So OT gives
   $C \ge 6.459372281637855731574361612\ldots > 6.4547837 = \beta(1/2)$. This is **not** a
   record: it is below the $n=14$ value of $6.4901$. We know of no published function with
   $n\le 13$ that beats Hod's bound, but we did not find any systematic per-$n$ table to
   check against, so this is not a novelty claim.
3. **[proved]** **Composition closure (why only seeds matter).** Let $T$ be any finite
   block-composition tree whose gates are balanced Boolean functions and whose leaves are
   dictators. Let $\lambda=\max_g H(g)/(I(g)-1)$ over the non-dictator gates used. Then
   $H(T) \le \lambda\,(I(T)-1)$, so $H(T)/I(T) < \lambda$. Mixing different balanced seeds
   at different nodes therefore never beats the best single seed under OT. We expect this
   to be folklore: it is implicit in O'Donnell–Tan's composition analysis.
4. **[proved]** **Hosting criterion.** Take a core cell pair $a, b=a\oplus e_i$ with constant
   values $f(a)\ne f(b)$, and replace both values by a fresh variable $z$ ("hosting the
   edge"). Total influence is unchanged if and only if exactly $m-1$ of the other
   $2(m-1)$ core neighbours of $a$ and $b$ disagree with them. Already-hosted neighbours
   count $1/2$ before and after, so they drop out. Hosting such an edge is therefore pure
   entropy bookkeeping at zero influence cost.
5. **[proved]** (certified computation) **Replication of the $n=18$ record.** Start with the
   majority of 9, where the 9 points are labelled as AG(2,3). Make the 6 lines of two
   parallel classes and their 4-supersets TRUE, and the complements of the 6 lines of the
   other two classes and their 5-subsets FALSE. Then greedily host 9 edges; the edge list
   is in `record.py`. The result is balanced, with $I=261/128$ and
   $H/(I-1)\in 6.521845710923046575658143972949\ldots$. This matches Numaro's certified
   floor, and the function has the same multiset of $(|S|,|\hat f(S)|)$ as Numaro's
   published truth table. Greedy hosting started from the unhosted core reproduces the
   record step by step: $6.2832\to6.5218$ in 9 steps of about $+0.026$ each.
6. **[proved]** (finite computation, double precision; every margin is $\ge 4.7\times10^{-3}$,
   far above rounding error) **Local optimality of the record in an extended
   neighbourhood.** None of the following moves increases $H/(I-1)$:
   - all swaps of two constant cells;
   - hosting any (+,−) pair by a fresh variable or by an existing auxiliary variable, with
     either sign;
   - exchanging a hosted cell with a constant cell;
   - negating a host (non-monotone);
   - moving one hosted cell to another or a fresh auxiliary variable;
   - un-hosting any pair;
   - replacing a host by (AND, OR) of two fresh variables.

   That is about $2.4\times10^6$ moves in all; most of them (about $2.2\times10^6$) host a new
   pair by an existing auxiliary variable. The best move is a split of one hosted pair, at
   $\Delta=-4.73\times10^{-3}$.
7. **[heuristic]** (sampled) Core swaps followed by full greedy re-hosting did not improve
   the record either. We drew 10,799 random swaps of a (+1,−1) pair of core cells in Hamming
   levels 2–7, re-running greedy hosting (slack $1/2$) after each. The best $\Delta$ was
   exactly $0$, from swapping the two cells of an edge that then gets re-hosted. The best
   nontrivial $\Delta$ was $-1.51\times10^{-2}$.
8. **[heuristic]** **Biased towers are dominated at small gate size.**
   - Dyadic exact fixed points, gates $m\le8$, leaves $\le5$ variables: best tower value is
     $6.3174$ ($m=6$, $p=15/32$). At $m=5$, biased towers ($6.1263$ at $p=1/4$) do beat
     balanced $5$-variable seeds ($6$).
   - Arbitrary fixed points with lexicographic leaves, all gates $m\le 4$: the best value is
     $6.41380$, attained by NAND-type gates at the golden-ratio fixed point ($p=1-\Phi$ or $\Phi$, dual to each other), i.e. Hod's Thm 3.3. No 3- or
     4-input gate beats it.

## Details

**Claim 1.** The enumeration code is `exhaust.c`. $H$ is a sum of table lookups indexed by
$|c_S|$ with $c_S=2^n\hat f(S)$; $I = 2E/2^n$, with $E$ the number of bichromatic edges
(an integer). Output, including the second-best value as a separation check:

| $n$ | $\max H/I$ (count, $f(0)=+1$) | second best | balanced $\max H/(I-1)$ (count) | second best |
|---|---|---|---|---|
| 2 | 2 (4) | 0 | 0 (parity; only balanced $I>1$ function) | — |
| 3 | 2.955889582251599 (8) | 2 | 4 (16) | 2 |
| 4 | 3.402475551198587 (16) | 2.955889582251599 | 6 (96) | 4.433834373377398 |
| 5 | 3.623740399702084 (32) | 3.402475551198587 | 6 (480) | 5.947067498701919 |

Closed form for the $H/I$ maximizers: $H(\mathrm{AND}_n) = (1-\tfrac2N)^2\log_2\frac{1}{(1-2/N)^2} + (N-1)\tfrac{4}{N^2}\log_2\tfrac{N^2}{4}$
and $I = 2n/N$ with $N=2^n$. For example, $n=3$ gives $(16-\tfrac92\log_2 3)/3$. All gaps
to the second-best value are at least $5\times10^{-2}$, against double-precision error below
$10^{-13}$.

**Claim 2.** SA at $n=9$ (`sa.c`, 60M swaps, several seeds) gave a balanced function with
$I=257/128$ and $H/(I-1)=6.431148023533$. Greedy edge hosting (`greedyhost2.py`) then adds
one hosted edge, giving $n=10$. The edge is $(377,505)$ in core coordinates; it leaves $I$
unchanged and raises $H$ by $0.0284$. `certify.py` recomputes everything from the hex truth
table: an exact integer Walsh–Hadamard transform, an exact Parseval check, $I$ as a
`Fraction`, and $H$ in 60-digit `decimal` arithmetic with an explicit error budget. In the
hex string, bit $x$ is set iff $f(x)=-1$.

**Claim 3.** Let $T = g\circ(T_1,\dots,T_m)$ with $g$ and all $T_i$ balanced. Then the
spectral sample of $T$ is $S\sim\hat g^2$ followed by independent $T_i$-samples for
$i\in S$. Hence $H(T) = H(g)+\sum_i \mathrm{Inf}_i(g)H(T_i)$ and
$I(T)=\sum_i \mathrm{Inf}_i(g)I(T_i)$, with $\sum_i\mathrm{Inf}_i(g)=I(g)$. By induction,
with $H(T_i)\le\lambda(I(T_i)-1)$ (the base case is a dictator, $0\le 0$):
$H(T)\le\lambda(I(g)-1)+\lambda\sum_i\mathrm{Inf}_i(g)(I(T_i)-1)=\lambda(I(T)-1)$.
Balanced gates with $I(g)\le 1$ are dictators (Poincaré), and those only relabel inputs. ∎

**Claim 4.** Write $I = \frac{2}{N}\sum_{\text{core edges}}\Pr[\text{disagree}] + \sum_j \Pr_x[\text{cell } x \text{ hosted by } z_j]$.
Hosting edge $ab$ changes this as follows:
- edge $ab$ goes from probability $1$ to $0$, a change of $-2/N$;
- each other neighbour $c$ of $u\in\{a,b\}$ goes from $[f(c)\ne f(u)]$ to $1/2$;
- the new variable adds $2/N$.

So $\Delta I = \frac2N\sum_{u,c}\big(\tfrac12-[f(c)\ne f(u)]\big)$, which is zero exactly
when the stated count holds. `greedyhost2.py` uses this as a prefilter (the `slack`
parameter allows $\Delta I>0$) and then evaluates the ratio gain exactly.

**Claims 5–6.** `record.py` builds the function, `certify.py` certifies it, and
`neighscan.py` and `neighscan2.py` run the exhaustive neighbourhood scans. The scan log is
in `results/`. Best move per category:

| move category | best $\Delta(H/(I-1))$ |
|---|---|
| move one hosted cell to another or a fresh group (split a pair) | $-4.73\times10^{-3}$ |
| replace a hosted pair by (AND, OR) of 2 fresh variables (all 9 pairs, 4 variants each) | $-1.26\times10^{-2}$ |
| un-host a pair (set to $\pm1$) | $-2.04\times10^{-2}$ |
| negate a host (non-monotone) | $-2.44\times10^{-2}$ |
| exchange a hosted cell with a constant cell | $-3.91\times10^{-2}$ |
| host a new (+,−) pair by a fresh variable, either sign | $-5.49\times10^{-2}$ |
| host a new (+,−) pair by an existing auxiliary variable | $-5.71\times10^{-2}$ |
| swap two constant cells | $-1.19\times10^{-1}$ |

**Claim 8.** The tower value for gate $g$ at fixed point $p$ ($\mu=1-2p$) with a leaf of
bias $p$ is $(H_0 + D)/I_0$, where
$D = \frac{4p(1-p)\tilde H[g]-\tilde I[g]\,h(\mu^2)}{\tilde I[g]-4p(1-p)}$. This is Hod's
remark after his Thm 3.3. We checked it against direct Walsh transforms of $g\circ g\circ$AND$_2$
on 18 variables, and it agrees to $10^{-15}$. `biasa.c` is SA under the exact fixed-point
constraint. Its moves are same-level swaps plus level-pair moves that keep
$\sum_x [g(x)]\,p^{|x|}(1-p)^{m-|x|}$ exactly equal to $p$. `lexscan.py` finds all real
fixed points by bisection and uses $\ell_{16}\langle\mathrm{round}(p2^{16})\rangle$ as the
leaf. It reproduces Hod's $6.4138$ for NAND, with an error of about $4\times10^{-5}$ from
truncating the leaf.

**SA for $n=6..12$ (numerical evidence only).** Best $H/(I-1)$ found, all balanced:

| $n$ | best found | comment |
|---|---|---|
| 6, 7 | 6.347067498702 | equals Hod's $g_3'$ ($I=13/8$) |
| 8 | 6.363969446288 | equals Hod's $g_4'$ ($I=53/32$) |
| 9 | 6.431148023533 | $I=257/128$; reached in 5 of 12 runs of $6\times10^7$ steps (`tables/n9_sa_best.hex`) |
| 10 | 6.459372281638 | 9-variable SA function + 1 hosted edge (direct SA: 6.2559) |
| 11 | 6.2817 direct SA | $\ge 6.4594$ by adding a dummy variable |
| 12 | 5.74 direct SA | SA fails at this size |

## Verification

- Every headline number is recomputed from scratch by `python3 certify.py`, in under a
  minute. It needs only numpy and no downloaded data. It checks Maj$_3$ ($=4$), the
  AG(2,3) record reconstruction, and every table in `tables/`.
- The record value matches Numaro's published certified floor to every digit we print
  (30 digits).
- The exhaustive $n\le5$ results were cross-checked in two ways: the $n\le4$ values agree
  with an independent numpy brute force; the $n=6$ and $n=8$ SA optima equal Hod's
  published $g_3'$ and $g_4'$.
- Nobody else has reviewed this attempt.

## Dead ends

1. **Plain SA on full truth tables does not scale.** For $n\ge10$ the balanced
   $H/(I-1)$ landscape is too rugged for single-swap SA: $n=12$ stalls at $5.74$, below the
   $n=6$ optimum.
2. **Design families found by search fall far short of AG(2,3).** SA over arbitrary
   "promoted line" families $A,B\subset\binom{[9]}{3}$ (with packing constraint
   $|\ell\cap\ell'|\le1$), followed by greedy hosting, peaks at $6.19$. The AG(2,3) 2-vs-2
   choice gives $6.5218$. Among unions of AG(2,3) parallel classes, only the 2-vs-2 splits
   reach $6.5218$; the next best is $5.755$. At $m=11$ (4-set lines) a single evaluation
   with about 100 hosted edges takes too long for SA in our budget.
3. **High-temperature SA from the record.** Block-class SA at $T_0\in\{0.1,0.03\}$ melts the
   structure, and it re-converges only to about $6.06$. At $T_0\le 3\times10^{-3}$ it never
   leaves the record (Claim 6).
4. **Richer hosts.** Hosting by functions of two fresh variables (AND/OR pairs) or by
   negated variables always loses (Claim 6). This is consistent with Claim 3: replacing a
   dictator host by a balanced $h$ changes the ratio at rate $H(h)/(I(h)-1)<\lambda$.
5. **Biased fixed-point towers (Claim 8).** The precise obstruction: at the same gate size,
   a balanced seed beats every biased tower we found. A tower that passes through a
   balanced level collapses to a balanced seed by Claim 3, so it gains nothing. Beating
   $6.5218$ this way would need a genuinely biased gate of record-like size (about 18
   variables) that has an exact or attracting fixed point. We found none, and our SA does
   not reach that size.
6. **Exploiting $D(g,\mu)$ of the record off its fixed point.** For the record $g$ under
   $\mu$-biased inputs, the formal $D(g,\mu)$ rises to $6.71$ at $\mu=1/8$. But
   $E_\mu[g]\approx 2\mu$, so $\mu=1/8$ is not a fixed point; $D$ has no tower meaning
   there. Making $\mu=1/8$ a fixed point would mean moving about 6% of the biased mass. We
   did **not** try such a repair, so this direction is open but unexplored, not refuted.

## Reproduce

All code is in `attempts/log-sobolev-hypercube-sharp/code/fei-constant-search/` (see
`README.md` there). Quick checks:

```
gcc -O3 -o exhaust exhaust.c -lm && for n in 2 3 4 5; do ./exhaust $n; done   # Claim 1 (~30 s for n=5)
python3 certify.py                                                            # Claims 2, 5
python3 neighscan.py && python3 neighscan2.py                                 # Claim 6
```

## References

- E. Friedgut, G. Kalai, PAMS 1996.
- R. O'Donnell, J. Wright, Y. Zhou, ICALP 2011.
- R. O'Donnell, L.-Y. Tan, "A composition theorem for the Fourier Entropy-Influence
  conjecture", ICALP 2013, arXiv:1304.1347.
- R. Hod, "Improved lower bounds for the Fourier entropy/influence conjecture via
  lexicographic functions", JCTA 160 (2018) 177–199, arXiv:1711.00762. We read
  §§1–4 directly.
- Constant 71a table, teorth/optimizationproblems (accessed 2026-11-30). It lists:
  - Mosaic Intelligence, doi:10.5281/zenodo.20794146 and 10.5281/zenodo.21113935;
  - Numaro, doi:10.5281/zenodo.21497769, whose $n=18$ truth table we downloaded only to
    compare spectra (Claim 5);
  - J. Vats, doi:10.5281/zenodo.24602034 (provisional).
- No earlier attempts exist in `attempts/log-sobolev-hypercube-sharp/`.
