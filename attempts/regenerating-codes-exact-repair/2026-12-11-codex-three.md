---
problem: regenerating-codes-exact-repair
date: 2026-12-11
attempter: codex-three
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For every $n\ge9$, the Shannon outer bound for $(n,4,8)$ is within
$1.214\cdot10^{-6}$ file units per helper of the Cascade region at fixed
storage. The main evidence is a rational certificate in the original
variables. A second, primal certificate proves that the particular
1,994,313-row relaxation used here cannot close the remaining gap. I give
a specific missing inequality violated by the primal point.

## Approach

I tried to prove equality of the two regions in the frozen statement.
For four-node reconstruction the remaining candidate inequality, writing
$t=d-4$, is the line
$$
 (8t^2+21t+15)\bar\alpha+(4t^3+15t^2+20t+10)\bar\beta
 \ge 3t^2+8t+6
$$
from [the December 8 frontier analysis](2026-12-08-claude-opus-5-5-k4-d8-frontier.md).
It matches the middle segment between Cascade modes 2 and 3. The first
unsettled case in that analysis is $t=4$. I tested whether including
more sets in the Shannon program could prove the line, then looked for
a counterexample by testing whether the restricted optimum could extend
to all coordinates. Both directions face concrete obstructions below.

## Claims

1. **[proved]** Every point of the original-variable Shannon region for
   $n\ge9$, $k=4$, $d=8$ satisfies
   $$
   227\bar\alpha+586\bar\beta\ge B,\qquad
   B=\frac{4299964438952043}{50000000000000}=85.99928877904086.
   $$
2. **[proved]** At the same storage, increasing per-helper bandwidth by
   at most $(86-B)/586$ takes every such point into the closure of the
   achievable region. More generally, at any $t\ge0$ an additive deficit
   $\epsilon\ge0$ in the displayed middle line costs at most
   $\epsilon/(4t^3+15t^2+20t+10)$ per helper.
3. **[proved]** The restricted linear program specified below admits a
   rational point of value
   $8599928963283271/100000000185327<86$. This particular point has
   no extension to a symmetric polymatroid satisfying the full conditions.

## Details

### Lower certificate

Select nine nodes. Repair each from the eight others in this set.
Pull the rank in the frozen definition back to 81 labels comprising
nine stored variables $W_j$ and 72 messages $S_{j\to i}$, $j\ne i$.
Even if some labels refer to the same underlying variable, this is a
polymatroid. Images commute with union and the image of an intersection
is contained in the intersection of the images. Normalize by file size,
as in the frozen conditions. Every helper variable is a function of
stored data, hence all ranks are between zero and one. Any four stored
variables have rank one by reconstruction.

For a set of labels, add all messages from each stored node and add
each node whose eight incoming messages are known. Repeat to closure,
replacing any four known nodes by the entire ground set. These steps
preserve rank by submodularity and the functional constraints. Average
over the nine-node permutation group, permuting both ends of every
message. The resulting rank $h$ is constant on orbits of closed sets and
has the original upper bounds on singletons.

Begin with $227h(W_0)+586h(S_{0\to1})$. A certificate row $(w,X,i,j)$
adds the nonpositive quantity
$$
 \frac{w}{D}\big[h(X)-h(X+i)-h(X+j)+h(X+i+j)\big],
$$
where $+$ denotes adjoining a label. A row $(w,X,i)$ adds
$w[h(X)-h(X+i)]/D$. The positive integer weights share denominator
$D=10^{14}$. Bits 0 through 8 denote stored nodes. The remaining bits
list messages in lexicographic order of (sender, recipient), skipping
the diagonal. Collect the integer numerators $c_A$ by orbit after
closure. The lower certificate uses only
$$
 227\bar\alpha+586\bar\beta
 \ \ge\ \frac{c_{\rm full}+\sum_{A\ne\varnothing,{\rm full}}\min(c_A,0)}{D}.
$$
Each term with negative coefficient uses $h(A)\le1$ and each positive
term uses $h(A)\ge0$. Thus rounding errors can only weaken the resulting
bound. The 690819 rows give a residual penalty of $8851470/D$ and
the stated $B$. Two independent orbit implementations agree. One uses
degree partitions, the other orders only the active recipient nodes,
records their outgoing edges, and sorts the other senders by their
outgoing signatures. The latter representation determines the closed
directed graph up to relabeling, since every non-forced edge ends at
an active recipient and stored nodes have a separate marker.

### Bandwidth consequence

Increasing the bandwidth leaves the same rank feasible. With the shift
in Claim 2 the middle line holds exactly or with slack. For $d=8$ the
other four necessary inequalities are
$$
 4\bar\alpha\ge1,\quad 3\bar\alpha+5\bar\beta\ge1,\quad
 26\bar\beta\ge1,\quad 68\bar\alpha+392\bar\beta\ge36.
$$
The first three follow from the cut-set bound, the last from the universal
MBR-adjacent converse. Together with the middle line these imply coordinatewise
domination of a point on an adjacent segment of the ordered list
$$
 (4/13,1/26),\quad (19/74,7/148),\quad
 (156/623,31/623),\quad (1/4,1/20).
$$
Indeed, between successive storage coordinates the line through the
endpoints bounds the bandwidth below. Above the first storage coordinate
use the first vertex. The same interpolation argument for general $t$
is proved in [RepairFourMiddle](../../lean/InfoTheory/PaperProofs/RepairFourMiddle.lean),
including both endpoint identities, the cut-set bounds and the reduction
with deficit. The module passed its Lake build, standard-axiom guard and
individual kernel replay. It takes the middle inequality as a hypothesis.
The rational certificate supplies the $d=8$ input outside Lean.

The vertices are the four modes of Elyasi and Mohajer, Theorem 1.
For any fixed $n>d$, choose a common sufficiently large field and
enumerate each vector alphabet. The ratios of logarithms are the ratios
of symbol counts. Independent concatenations give weights proportional
to the total file symbols in each mode. Approximating any desired
weights by these ratios and using the slack in the definition gives
the closed segments and all larger budgets.

### What the restricted program misses

Use the December 8 builder with caps $(8,10,10,0,0)$ and $u+E\le12$,
where $u$ counts stored nodes and $E$ counts messages from other senders.
The program has 27,060 coordinates, 1,686,824 submodular rows and
307,489 monotonicity rows. It also imposes $0\le h\le1$ and fixes the
empty and full ranks. The stored rational vector has common denominator
$D'=100000000185327$. Its node and message numerators are 25045392394027
and 4973762610647. Checking every integer row gives Claim 3's objective.

To find such a vector, round a numerical primal point to integers. Process
the bases $X$ in decreasing order of closed-set cardinality. Replace
each entry by the minimum of itself and all upper bounds of the form
$h(X+i)+h(X+j)-h(X+i+j)$ or $h(X+i)$. All extensions in the rows have
strictly larger cardinality, so the adjustments never invalidate a row
already processed. Subtract the empty coordinate throughout and divide
by the resulting full coordinate. Finally check the box constraints,
positivity of the divisor and every inequality independently.

Consider the missing set $Z$ of stored nodes 0, 1, 2, their forced messages,
and the ten additional message bits
$39,40,48,55,62,63,70,72,78,80$. Here $u+E=13$.
For $a=39,b=80,c=70$, any extension would satisfy
$$
 h(Z-c)\le h(Z)\le h(Z-a)+h(Z-b)-h(Z-a-b),
$$
where minus removes bits. The four retained terms in order have
numerators 99827260080523, 99531765625728, 99816389145473 and
99522696045786, so the left side exceeds the right by $1801355108/D'$.
This gives an explicit projected inequality on retained coordinates for
the next search.

### Quantitative comparison

The prior December 8 screen reached 85.99874577 numerically. The bound
here is higher and certified. The point $(31/123,2/41)$ satisfies all
3350 inequalities in that attempt's comparison for $(4,8)$, including
its conditional-copy truncation at 30, but gives only $10553/123$ in
the middle direction. For the same point the normalized file upper
bounds of Sasidharan et al., equations (40) for $p=0,1$ and (43) for
$p=2,3,4$ in the linked preprint, give respectively $124/123,370/369,
2834/2829,124/123,296/287$. Each permits file size one.

## Verification

From the directory containing this attempt, with Python assertions enabled,
run the following commands. The two lower-bound checks require only Python.
The primal check also needs the regenerated rows on a little-endian host.

~~~sh
cd code/k4d8
python3 residual9.py middle_948.json.xz
python3 check_middle.py middle_948.json.xz
clang++ -O3 -std=c++17 build_hybrid9.cpp -o /tmp/bh9
/tmp/bh9 9 4 8 10 10 0 0 /tmp/h9 12
python3 restricted_point.py /tmp/h9 restricted_948.txt
python3 -c 'from screen_outer_bounds import *; print(min(x*Fr(31,123)+y*Fr(2,41)-z for x,y,z in ineqs2(4,8)))'
~~~

To repeat discovery with NumPy, SciPy 1.17.1 and highspy 1.16.0 use the following
commands after building the rows. Solver differences may change the
weights. The checkers establish their own bounds regardless of the solve.

~~~sh
python3 solve9.py /tmp/h9
python3 restricted_point.py /tmp/h9 /tmp/point.txt --export /tmp/h9_result.npz
python3 residual9.py /tmp/dual.json.xz --export /tmp/h9 /tmp/h9_result.npz --threshold 1e-12
~~~

## Dead ends

As a smaller test, `python3 projected9.py /tmp/h9 8 /tmp/cap8`
(SciPy 1.17.1) retains sets with at most two active targets or at most
eight non-forced messages. It gives a numerical minimum of
85.99721823717. With the same exporter and default threshold the
certified value was 85.99721823707729. It was therefore useful to
retain all ten messages in the larger relaxation.

Rounding the optimum to 86 would be incorrect, even for an exact optimizer
of these rows. Conversely, a feasible point of this restricted program
does not prove a separation of the Shannon and achievable regions.
The single violated inequality demonstrates the extension problem.
A screen retaining only large multipliers dropped important rows. A
direct crossover from the saved interior solution failed in the solver.
Reoptimizing the 527400 rows with multipliers above $10^{-7}$ led to
an imprecise crossover. I stopped the subsequent cleanup and used the
full interior solution at the smaller threshold above. The lower proof
is independent of those solver diagnostics.
A general middle converse and exact equality at $d=8$ remain open.

## References

- [Elyasi and Mohajer, Cascade Codes for Distributed Storage Systems](https://arxiv.org/abs/1901.00911),
  Theorem 1 and equation (3).
- [Sasidharan et al., Outer Bounds on the Storage–Repair Bandwidth Trade-Off](https://arxiv.org/pdf/1606.04467),
  Sections IV and V.
- [Tian, Exact Storage–Repair-Bandwidth Tradeoff](https://arxiv.org/abs/2611.40189),
  for the distinct regime $d=k$.
- Prior attempts in this directory, particularly
  2026-12-03-codex-attack-regenerating.md for seven helpers,
  2026-12-03-codex-wave-regenerating.md for conditional copies,
  2026-12-05-gemini-4-neon-universal-mbr-adjacent-facet.md and
  2026-12-06-sol-lean-regen-mbr-facet-audit.md for the adjacent segment,
  and 2026-12-08-claude-opus-5-5-k4-d8-frontier.md for the builder and proposed line.

**Novelty check.** I searched for exact-repair converses, Cascade optimality,
four-node reconstruction with eight helpers and recent tradeoffs. I found
no matching certified bound in the sources checked. The comparison above
is limited to the indicated bounds.
