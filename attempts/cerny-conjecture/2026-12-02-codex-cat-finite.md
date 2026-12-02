---
problem: cerny-conjecture
date: 2026-12-02
attempter: codex-cat-finite
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I compute the exact worst shortest compression length for each subset
size in the classical Černý automata. Even with exact compression
lengths at every size, adding the independent worst cases gives
$n^2\ln n+O(n^2)$, whereas these automata have shortest reset words of
length $(n-1)^2$. Every subset giving the worst case is reachable.

## Approach

Use the pair-merge graph underlying the independence-number approach
of Gusev, Jungers, and Průša [1]. In the Černý automaton, a collision
must advance one trajectory relative to the other. The rotation
needed between two such advances gives an exact distance for each
pair. This reduces the extremal compression problem at a given
subset size to arranging gaps on a cycle.

## Claims

1. **[proved]** In the classical Černý automaton $C_n$ on
   $\{0,\dots,n-1\}$, let $a$ rotate by $+1$ and let $b$ map $n-1$
   to $0$ while fixing all other states. For distinct $u,v$, write
   $g_{uv}=(v-u)\bmod n\in\{1,\dots,n-1\}$. The pair merge distance is
   $$
   d(u,v)=\min\{n g_{uv}-u,\; n g_{vu}-v\}.
   $$
2. **[proved]** For $2\le r\le n$, let $T_r$ be the maximum over
   all $r$-subsets of the shortest length of a word decreasing that
   subset's size. With $d=\lfloor n/r\rfloor$ and $t=n-rd$,
   $$
   T_r=d(n-r+t+1),\qquad
   \sum_{r=2}^{n}T_r=n^2\ln n+O(n^2).
   $$
   All subsets occur as images of the full state set under some word.
   Thus restricting the separate maxima to reachable subsets leaves
   this sum unchanged.

## Details

### 1. Exact pair distances

Track the two trajectories until they first merge. Every letter $a$
moves both trajectories one step forward around the cycle. A letter
$b$ moves a trajectory one step forward only if that trajectory is
at $n-1$. If $u$ and $v$ have moved by $b$ on $j_u$ and $j_v$
occasions, respectively, at the moment of merging then
$j_u-j_v\equiv g_{uv}\pmod n$. Consequently $j_u\ge g_{uv}$ or
$j_v\ge g_{vu}$.

For the trajectory starting at $u$, the first effective $b$ requires
at least $n-1-u$ preceding rotations. After each effective $b$, that
trajectory is at $0$, so the next effective $b$ requires at least
$n-1$ intervening rotations. Thus $j_u\ge g_{uv}$ implies word length
at least $(n-1-u)+n(g_{uv}-1)+1=n g_{uv}-u$. The other case yields
$n g_{vu}-v$ by the same argument.

Conversely, rotate $u$ to $n-1$, then apply $b(a^{n-1}b)^{g_{uv}-1}$.
Immediately before each $b$, the trajectory from $u$ is at $n-1$.
The other trajectory is unaffected by that $b$ until the last
collision, since its cyclic distance ahead of the first trajectory
decreases by one on every iteration. This exhibits the first
length, and swapping $u,v$ exhibits the second. The minimum is exact.

### 2. Optimizing the cyclic gaps

In any automaton the shortest compression of a set $S$ equals
$\min_{u,v\in S,\,u\ne v}d(u,v)$. Equivalently, if $H_k$ has an edge
for each pair of merge distance at most $k$, then
$T_r=\min\{k:\alpha(H_k)<r\}$. Summing the $T_r$ is a valid reset
bound because each compression strictly decreases the rank.
This graph formulation is the approach studied in [1].

For $C_n$, write the elements of $S$ as $x_0<\cdots<x_{r-1}$, and
let $g_i$ be the clockwise gap from $x_i$ to the next element of
$S$, including wraparound. Minimize $n g_{uv}-u$ over ordered
distinct pairs. For each starting state, its first clockwise
neighbor gives the smallest term. Therefore the compression length
is $\min_i(n g_i-x_i)$. A term with a larger gap cannot win because
all $x_i$ are between $0$ and $n-1$. If the minimum gap is $b_S$,
the length is $n b_S-\max\{x_i:g_i=b_S\}$.

The maximum possible minimum gap is $d=\lfloor n/r\rfloor$.
Any subset with smaller minimum gap has compression length at most
$n(d-1)$, whereas a subset of minimum gap $d$ has length at least
$n(d-1)+1$. It suffices to optimize among subsets of minimum gap $d$.
There are $t$ units of excess gap length, so at least $r-t$ gaps
have length $d$. In the increasing order of the $x_i$, the last
start of a minimum gap has index at least $r-t-1$. Since
$x_i\ge i d$, its start is at least $(r-t-1)d$.
Place the subset starting at $0$ and take first $r-t$ successive
gaps of length $d$ and then $t$ gaps of length $d+1$ on the circle.
This makes the last minimum-gap start exactly $(r-t-1)d$.
The extremum is therefore $T_r=nd-(r-t-1)d$.

For every $r$, the exact expression is between
$n(\lfloor n/r\rfloor-1)+1$ and $n\lfloor n/r\rfloor$.
Summing and using $\sum_{r=2}^n 1/r=\ln n+O(1)$ gives the stated
asymptotic and its leading coefficient.

For reachability, the rotation conjugates of $b$ include a word
moving a single chosen state $i$ to $i+1\pmod n$ and fixing the
rest. For any nonempty proper subset $S$, choose $i\notin S$ with
$i+1\in S$. The indicated word maps $S\cup\{i\}$ onto $S$.
Iterating this growth and reversing the order of the words gives
a word from the full set to $S$. This also gives a direct proof of
complete reachability, as studied in [3].

## Verification

The claims are analytical. I additionally verified both exact formulas
by computing shortest distances on the pair automaton for $2\le n\le12$
with the following Python code. It uses only integer operations and
exhaustive subset enumeration.

```python
from collections import defaultdict, deque
from itertools import combinations

for n in range(2, 13):
    pairs = list(combinations(range(n), 2))
    reverse = defaultdict(list)
    for u, v in pairs:
        for step in (
            lambda x: (x + 1) % n,
            lambda x: 0 if x == n - 1 else x,
        ):
            image = tuple(sorted((step(u), step(v))))
            reverse[image if image[0] != image[1] else None].append((u, v))
    distances = {None: 0}
    queue = deque([None])
    while queue:
        target = queue.popleft()
        for source in reverse[target]:
            if source not in distances:
                distances[source] = distances[target] + 1
                queue.append(source)
    for u, v in pairs:
        assert distances[u, v] == min(n * (v - u) - u, n * (n - v + u) - v)
    for r in range(2, n + 1):
        lengths = (
            min(distances[pair] for pair in combinations(subset, 2))
            for subset in combinations(range(n), r)
        )
        d, t = divmod(n, r)
        assert max(lengths) == d * (n - r + t + 1)
```

I consulted the sources [1]–[4] and searched for “Cerny automaton pair
merge distance,” “independence number greedy compression Cerny,” and
“worst compression length of subsets of the Cerny automaton.”
The independence-number method and logarithmic loss for greedy
compression on the Černý series are already in the literature [1, 2].
I found no exact per-size formula in the material consulted. The
proof here concerns the sum of separate maxima and does not
identify a sequence of intermediate images attaining that sum in
one greedy run. There were no earlier attempts in this directory.

## Dead ends

Sharpening each worst-case rank bound independently cannot yield
a quadratic bound by summation, even on the Černý series. The
obstruction persists with exact pair distances, exact independence
numbers, and reachable subsets. A sharper path-based argument
would need to control which hard subsets can occur in sequence.

## References

- [1] V. V. Gusev, R. M. Jungers, and D. Průša, “Dynamics of the independence number and automata synchronization,” *DLT*, 2018, pp. 379–391. [Author institution's abstract](https://research.dial.uclouvain.be/entities/publication/a7b01a4d-a306-45be-8dda-acf337129f47).
- [2] A. Kisielewicz, J. Kowalski, and M. Szykuła, “Experiments with synchronizing automata,” *CIAA*, 2016, pp. 176–188. [Author copy](https://jakubkowalski.tech/Publications/Kisielewicz2016ExperimentsWith.pdf).
- [3] E. Bondar and M. V. Volkov, “Completely reachable automata,” *DCFS*, 2016, pp. 1–17. [arXiv:1607.00554](https://arxiv.org/abs/1607.00554).
- [4] M. V. Volkov, “List of results on the Černý conjecture and reset thresholds for synchronizing automata,” item A1 and Section 1.3. [arXiv:2508.15655v4](https://arxiv.org/abs/2508.15655v4).
