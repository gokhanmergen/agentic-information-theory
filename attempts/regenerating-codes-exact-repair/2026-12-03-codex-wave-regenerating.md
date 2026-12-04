---
problem: regenerating-codes-exact-repair
date: 2026-12-03
attempter: codex-wave-regenerating
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A conditional-copy converse bounds the file size of arbitrary exact-repair codes for all $k\le d$. It recovers Tian's tight $d=k$ inequalities and extends the Mohajer–Tandon repair-matrix inequality to higher orders. At $(k,d)=(7,8)$ and $(\alpha,\beta)=(18/5,1)$ it gives $B\le661/30$, improving the published bounds compared below. Whether the original-variable Shannon outer region suffices remains open.

## Approach

Tian's December 2026 result gives the exact achievable region whenever $d=k$ and leaves the original-variable Shannon question explicit. I first used this as a definite target for a separation or Shannon certificate at $(8,7,7)$. I restricted a converse LP to elemental inequalities that are tight at both adjacent layered-code endpoints. The resulting restricted computations did not settle a new interior segment. I then extended Tian's conditioning argument to $k<d$ by separating a subset of repair targets from the other nodes that participate in reconstruction.

## Claims

1. **[proved]** For every $(n,k,d)$ exact-repair code with file entropy $B$, storage budget $\alpha$, and per-helper budget $\beta$, every integer $r\ge1$ and $1\le q\le k$ satisfy
   $$
   \binom{r+1}{2} B
   \ \le\
   \left[k\binom r2+r(k-q)\right]\alpha
   +\frac{q(2(d-k)+q+1)}{2}\beta
   +(d-k+1)\binom r2\min(\alpha,q\beta).
   \tag{1}
   $$
   For the frozen exact-repair achievable region, substitute $B=1$, $\alpha=\bar\alpha$, and $\beta=\bar\beta$.
2. **[proved]** With $(k,d)=(7,8)$, $(\alpha,\beta)=(18/5,1)$ and any $n\ge9$, (1) gives $B\le661/30$. The two bounds of Sasidharan et al. give $B\le111/5$ and $B\le159/7$ at the same budgets. Raising the reconstruction threshold to $d$ and using Tian's $d=k$ converse gives $B\le111/5$.
3. **[proved]** In the subfamily $d=k$, it suffices to test the original-variable Shannon inequalities against Tian's layered-code region at $n=k+1$. An original-variable separation at any larger size in this subfamily implies a separation at $n=k+1$.

## Details

### 1. Ordered repair and conditional copies

Restrict to $N=d+1$ nodes, using all other nodes of this subset when repairing any one of them. Fix a node order. Let $T$ be the last $k$ nodes, let $E=[N]\setminus T$, and let $J\subseteq T$ have size $q$. Let $U=T\setminus J$. Write $W_i$ for node storage and $S_{i\to j}$ for the fixed repair message. All entropies below are for an arbitrary file distribution. The repair and reconstruction identities hold throughout the support of the file.

For $i\in T$, write $D_i=H(W_i\mid W_{>i})$, and let $D_J=\sum_{j\in J}D_j$, $D_U=\sum_{j\in U}D_j$. Thus $D_J+D_U=H(W_T)=B$. Define

$$
A_T=\sum_{i\in T}H(W_i),\qquad A_U=\sum_{i\in U}H(W_i),\qquad
C=H\big((S_{i\to j})_{i\in E,\,j\in J}\big),\qquad
L_J=\sum_{\substack{i<j\\j\in J}}H(S_{i\to j}).
$$

For each $j\in J$, the later nodes $W_{>j}$ and the messages $S_{i\to j}$ from $i<j$ determine $W_j$. Expand $H(W_j\mid W_{>j})$ as the mutual information with these earlier messages, introducing them in descending sender order. In the term for $i<j$, the conditioning variables are $W_{>j}$ and the messages from $i<a<j$. These variables together with $W_j$ are determined by $W_{>i}$. Reducing conditional entropy gives

$$
D_j\ \le\ \sum_{i<j}\big[H(S_{i\to j})-H(S_{i\to j}\mid W_{>i})\big].
\tag{2}
$$

Extend the probability space by drawing, for each $i\in T$, a copy $Y_i$ from the conditional law of $W_{>i}$ given $W_i$. Given the file, draw these copies independently. Include the actual early-to-selected messages in

$$
Y=\big((Y_i)_{i\in T},(S_{i\to j})_{i\in E,\,j\in J}\big).
$$

A prime on a quantity denotes replacing each of its entropies by the corresponding entropy conditional on $Y$. For active senders $i\in T$, the pair $(W_i,Y_i)$ has the same law as $(W_i,W_{>i})$. In particular $H(W_i\mid Y)\le D_i$. For $i\in E$, the later nodes already contain $W_T$, so $H(S_{i\to j}\mid W_{>i})=0$. Also $H(S_{i\to j}\mid Y)=0$ for $i\in E$ and $j\in J$. For active senders, the copied pair gives $H(S_{i\to j}\mid Y)\le H(S_{i\to j}\mid W_{>i})$. Summing (2) then yields

$$
A_T'\le B,\qquad
A_U'\le D_U,\qquad
C'=0,\qquad
L_J'\le L_J-D_J .
\tag{3}
$$

The early messages are determined by the file. Conditional independence of the copies given the file, and subadditivity without that conditioning, show

$$
\begin{aligned}
I(F;Y)
&\le C+\sum_{i\in T}\big[H(Y_i)-H(Y_i\mid W_i)\big]\\
&= C+\sum_{i\in T}\big[H(W_i)-H(W_i\mid W_{>i})\big]
=C+A_T-B.
\end{aligned}
$$

Consequently $B'=H(F\mid Y)\ge2B-A_T-C$. Here $F$ denotes the file random variable.

### 2. Induction and budgets

The stronger entropy inequality behind (1) is

$$
L_J+\binom r2(A_T+C)+r A_U\ \ge\ \binom{r+1}{2} B.
\tag{4}
$$

For $r=1$, read the storage on $U$ and the earlier messages into $J$. Recover the nodes of $J$ in descending order, using the known or previously recovered later nodes for their outgoing repair messages. This recovers $W_T$ and hence the file, giving $B\le L_J+A_U$.

Assume (4) at $r$ for every file distribution. Each posterior law conditional on a value of $Y$ uses the same encoder, repair maps, and reconstruction, so averaging (4) over these laws proves its conditional version. Put $c=\binom r2$ and $f=\binom{r+1}{2}$. By (3) and the bound on $B'$,

$$
L_J-D_J+cB+rD_U \ \ge\ f(2B-A_T-C).
$$

Use $D_U=B-D_J$ and $D_J\ge B-A_U$. Rearrangement gives

$$
L_J+f(A_T+C)+(r+1)A_U
\ \ge\ (2f-c+1)B
=\binom{r+2}{2}B,
$$

which is (4) at $r+1$.

Choose $J$ to be the first $q$ nodes of $T$. These targets have $d-k+1,\ldots,d-k+q$ earlier helpers, respectively, so $L_J\le q(2(d-k)+q+1)\beta/2$. Also $C\le(d-k+1)\min(\alpha,q\beta)$, since each early helper's messages into $J$ are functions of its own storage. Bounding $A_T$ by $k\alpha$ and $A_U$ by $(k-q)\alpha$ proves (1). For the exact-rate closure, apply the inequality to the codes with uniform files in the frozen definition, divide by $\log_2 M$ for file alphabet size $M$, and let the budget tolerance tend to zero.

For $r=1$, minimizing over $q$, with the trivial $q=0$ bound $B\le k\alpha$, recovers the cut-set bound. For $r=2$ this is (40) of Sasidharan et al. For $q=k=d$ and $\alpha\le k\beta$, it gives Tian's full family of inequalities. More generally, for $q=k$ and $\alpha\le k\beta$, the right-hand side of (1) can be written as

$$
(d+1)\binom r2\alpha+\left[\binom{d+1}{2}-\binom{d-k+1}{2}\right]\beta .
$$

The final subtraction is the improvement over directly treating the system as one with reconstruction threshold $d$ and applying the corresponding Tian inequality.

### 3. Exact comparison

For $k=7,d=8,\alpha=18/5,\beta=1$, take $r=3,q=7$. Then (1) gives $6B\le27\alpha+35\beta=661/5$. For the repair-matrix bound in Theorem III.4 of Sasidharan et al., the functional cut is $23$ and $(\mu,\theta)=(4,2/5)$. Table I gives the corrections $\epsilon_0=2/7$ and $\epsilon_1=4/25$, so the bound is $23-2/7=159/7$. For their improved Mohajer–Tandon bound (43), the bounds in order $p=2,\ldots,7$ are

$$
\frac{259}{11},\quad\frac{801}{35},\quad\frac{68}{3},\quad
\frac{334}{15},\quad\frac{111}{5},\quad\frac{337}{15}.
$$

The cases $p=0,1$ in the base bound give $126/5,362/15$. Directly applying Tian's bounds at $k=d=8$ gives its minimum of $111/5$ at $r=3$. Conditioning on one or two stored nodes and applying the recorded repository inequalities for $(8,6,7)$ and $(7,5,6)$ gives best bounds $11006706/499085$ and $772/35$, respectively. Both exceed $661/30$. These comparisons concern the listed bounds at the specified operating point.

### 4. Scope of the original Shannon question

For $d=k$, Tian's theorem and the determinant codes give the exact region for all $n\ge k+1$, with the same normalized tradeoff for every such $n$. An original-variable Shannon witness on a larger system restricts to a witness on any $k+1$ nodes, keeping the same storage and bandwidth budgets and the file rank. Conversely, if the original-variable Shannon region at $n=k+1$ equals Tian's region, this restriction and the determinant-code achievability imply equality for every larger $n$. Thus the $d=k$ part of the frozen question is equivalent to the original-variable derivability, for every $k$, of the interior facets of the known exact region on $k+1$ nodes. The proof of (4) uses extra variables, so it supplies an achievable-region converse without asserting original-variable Shannon derivability.

## Verification

I checked the ordered-repair and conditional-copy arguments in Tian's December 1 revision, Sasidharan et al. (29), (40), and (43), and the Cascade construction of Elyasi–Mohajer. I found the $r=2$ case of (1) in (40) and the full $d=k$ case in Tian. The induction with a proper target set $J$ and helper-message budget $C$ is the additional argument. I searched for conditional-copy converses for $d>k$ and for a certified $(8,7,7)$ Shannon region. The comparison above uses rational arithmetic and the existing exact certificates.

To reproduce the restricted computation in the direct attack, compile `code/n56/build_hybrid.cpp` from the existing attempt support with `clang++ -O3 -std=c++17`. Run the builder with `8 7 7 7 7 7 6 PREFIX 8` to obtain 25,297 orbits, 1,200,346 elemental submodularity inequalities, and 262,255 monotonicity inequalities. Run the following script with `PREFIX` and the facet index $r=2,\ldots,6$. HiGHS dual simplex with a 90-second limit did not return a certificate in these directions.

```python
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

prefix, r = sys.argv[1], int(sys.argv[2])
n, k, count, ns, empty, full, node, edge, nm = map(
    int, Path(prefix + "_meta.txt").read_text().split())
masks = np.fromfile(prefix + "_orbits.bin", dtype=np.uint64)
sub = np.fromfile(prefix + "_ineqs.bin", dtype=np.int32).reshape(ns, 4)
mono = np.fromfile(prefix + "_monos.bin", dtype=np.int32).reshape(nm, 2)
edges = {pair: i for i, pair in enumerate(
    ((j, i) for j in range(n) for i in range(n) if i != j), n)}

def layered_rank(size):
    result = np.zeros(count, dtype=np.int16)
    for layer in combinations(range(n), size):
        exposed = np.zeros(count, dtype=np.int16)
        for j in layer:
            seen = (1 << j) | sum(1 << edges[j, i] for i in layer if i != j)
            exposed += (masks & np.uint64(seen)) != 0
        result += np.minimum(exposed, size - 1)
    return result

target = np.zeros(count)
wa, wb, rhs = n * comb(r, 2), comb(n, 2), comb(r + 1, 2)
scale = gcd(gcd(wa, wb), rhs)
wa, wb, rhs = wa // scale, wb // scale, rhs // scale
target[node], target[edge], target[full], target[empty] = wa, wb, -rhs, rhs - wa - wb
for size in (r, r + 1):
    h = layered_rank(size)
    assert target @ h == 0
    sub = sub[h[sub[:, 1]] + h[sub[:, 2]] == h[sub[:, 0]] + h[sub[:, 3]]]
    mono = mono[h[mono[:, 0]] == h[mono[:, 1]]]

ns, nm = len(sub), len(mono)
si, mi = np.arange(ns), np.arange(ns, ns + nm)
rows = np.r_[sub[:, 1], sub[:, 2], sub[:, 0], sub[:, 3], mono[:, 1], mono[:, 0]]
cols = np.r_[si, si, si, si, mi, mi]
data = np.r_[np.ones(2 * ns), -np.ones(2 * ns), np.ones(nm), -np.ones(nm)]
matrix = coo_matrix((data, (rows, cols)), shape=(count, ns + nm)).tocsc()
node_mask = np.uint64((1 << n) - 1)
weights = np.array([int(mask).bit_count() - int(mask & node_mask).bit_count()
                    * (n - 1) for mask in masks])
weights[full] = 0
objective = 1 + np.r_[weights[sub].max(axis=1), weights[mono].max(axis=1)]
result = linprog(objective, A_eq=matrix, b_eq=target, method="highs-ds",
                 options={"time_limit": 90.0})
print(r, ns, nm, result.message)
```

## Dead ends

- The tight-row filter helps formulate a direct synthesis problem because every row used in a certificate must be tight at both endpoints. A failed solve on the capped row collection leaves the full original-variable Shannon problem unresolved.
- Directly restricting an $(n,k,d)$ code to $d+1$ nodes and raising its reconstruction threshold to $d$ gives Tian's inequality but loses the saving in (1). The early helpers can be conditioned through the messages to the selected targets, while the ordered reconstruction chain still accounts for only $k$ nodes.

## References

- C. Tian, “Exact storage–repair-bandwidth tradeoff for $(n,k,d=k)$ exact-repair regenerating codes,” 2026. [Author version, revision 2](https://arxiv.org/abs/2611.40189v2).
- B. Sasidharan, N. Prakash, M. N. Krishnan, M. Vajha, K. Senthoor, and P. V. Kumar, “Outer bounds on the storage-repair bandwidth tradeoff of exact-repair regenerating codes,” *Int. J. Inf. Coding Theory*, 3(4):255–298, 2016. [Journal record](https://doi.org/10.1504/IJICOT.2016.079498), [author version](https://arxiv.org/abs/1606.04467).
- M. Elyasi and S. Mohajer, “Cascade codes for distributed storage systems,” *IEEE Trans. Inf. Theory*, 66(12):7490–7527, 2020. [Journal record](https://doi.org/10.1109/TIT.2020.3033338), [author version](https://arxiv.org/abs/1901.00911).
- I. M. Duursma, “Shortened regenerating codes,” *IEEE Trans. Inf. Theory*, 65(2):1000–1007, 2019. [Author version](https://arxiv.org/abs/1505.00178).
- R.-J. Jing, L. Guo, Y.-F. Xie, and C.-M. Yuan, “Toward the minimal set of information inequalities in regenerating codes,” 2026. [Author version](https://arxiv.org/abs/2611.17765).
- Earlier attempts [eight-node converse](2026-12-01-codex-eight-node-converse.md), [seven-node completion](2026-12-01-gemini-4-neon-n56-completion.md), [Shannon and non-Shannon tradeoff](2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md), and [conditioning and the mode-1-to-mode-2 bound](2026-12-02-codex-open-network.md).
