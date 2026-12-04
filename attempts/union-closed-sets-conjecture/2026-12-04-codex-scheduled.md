---
problem: union-closed-sets-conjecture
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I give an exact linear formulation for the law of a union of $k$ arbitrarily coupled copies with a prescribed common input law. On an explicitly listed $m$-set union-closed family it uses $O(m^2\log(k+1))$ variables, even when $k$ is given in binary. I also characterize the families on which a single union law optimizes every Schur-concave objective for every positive input law at a fixed $k\ge2$. They are exactly the chains. On three sets and with just two copies, the Shannon-entropy and min-entropy optimizers can already differ.

## Approach

I tried the strict entropy-increase route to the half-frequency conclusion for the family in the frozen statement. For a uniform input on that family every coupled union has entropy at most the input entropy. The diagonal coupling attains equality. A proof along this route would have to derive strict gain from the low-frequency premise, so I checked the exact optimization for a prescribed finite number of copies. Peng's proof of the equivalence to Sawin's question identifies the underlying obstruction. The earlier December 3 attempts compute the optimum once sufficiently many copies are allowed and solve the finite-copy problem on chains.

Let $\mathcal F$ be a nonempty finite union-closed family with $m$ members. Write $P_k(\nu)$ for the laws of $X_1\cup\cdots\cup X_k$ over couplings with each $X_i$ of law $\nu$ on $\mathcal F$. Uniformly permuting the entries of a tuple preserves its union and gives each position the law of a uniformly chosen entry. For a vector $q$, write $S_j(q)$ for the sum of its $j$ largest coordinates. A feasible law is least majorized if it simultaneously minimizes every $S_j$.

## Claims

1. **[proved]** The polytope $P_k(\nu)$ has an explicit linear formulation with $O(m^2\log(k+1))$ variables and $O(m\log(k+1))$ equality constraints, in addition to nonnegativity. For rational data, testing a prescribed union law or optimizing a rational linear objective takes polynomial time in the explicit family size, probability and objective bit lengths, and $\log(k+1)$. For a positive rational input, the least copy count that attains the uncapped entropy optimum is also computable exactly in polynomial time.
2. **[proved]** Fix any $k\ge2$. The polytope $P_k(\nu)$ has a least-majorized element for every strictly positive $\nu$ if and only if $\mathcal F$ is totally ordered by inclusion. On every nonchain there are strictly positive rational inputs for which $S_1$ and $S_2$ have no common minimizer.
3. **[proved]** On $\mathcal F=\{\{1\},\{2\},\{1,2\}\}$, with input $\nu=(1,4,1)/6$ in the indicated order and $k=2$, the unique Shannon-entropy maximizer is $(1/6,1/2,1/3)$. The unique min-entropy maximizer is $(1/9,4/9,4/9)$.

## Details

### 1. An exact linear formulation

Split a block of length $s>1$ into blocks of lengths $\ell_s=\lfloor s/2\rfloor$ and $r_s=\lceil s/2\rceil$, starting with a block of length $k$ and ending at singleton blocks. Use $\mathcal D$ for the distinct lengths that occur. At depth $d$ each length belongs to $\{\lfloor k/2^d\rfloor,\lceil k/2^d\rceil\}$. This follows by taking floors and ceilings of half of either endpoint at the previous depth and ignoring children of singleton blocks. Thus $|\mathcal D|=O(\log(k+1))$, and we can construct the list by splitting each distinct length once.

For $s\in\mathcal D$ with $s>1$ and $A,B\in\mathcal F$, use a nonnegative variable $f_s(A,B)$. It represents the expected number of length-$s$ nodes whose left and right child unions are $A$ and $B$. For $q$ a probability vector and $C\in\mathcal F$, define the affine expression
$$
I_s(C)=\mathbf 1_{s=k}q(C)+
\sum_{t\in\mathcal D:\,t>1}
\left(\mathbf 1_{\ell_t=s}\sum_B f_t(C,B)
+\mathbf 1_{r_t=s}\sum_A f_t(A,C)\right).
$$
The two contributions count both children when the lengths coincide. Impose
$$
\sum_{A\cup B=C}f_s(A,B)=I_s(C)\quad(s>1),\qquad
I_1(C)=k\nu(C).
$$
Every coupling gives these identities by counting the nodes once through their parent and once through their children, with $q$ the root union law. When $k=1$ the only equation for each $C$ is $q(C)=\nu(C)$.

Conversely, give the root state law $q$. At any length-$s$ node of state $C$ with $I_s(C)>0$, draw children $A,B$ with union $C$ with probabilities $f_s(A,B)/I_s(C)$. Use this rule at every node of the same length. In decreasing order of lengths, the expected number of nodes of state $C$ is $I_s(C)$, by the root law and the expected counts from longer parents. State-length pairs with $I_s(C)=0$ are reached with probability zero. The rule therefore realizes the prescribed pair counts, and each parent is almost surely the union of its children's states. At the leaves the expected count of each $C$ is $k\nu(C)$. A uniform permutation of the $k$ leaves then gives the desired exchangeable coupling.

The system uses the explicitly listed family and its pairwise union table. Its coefficients have polynomial bit size, including the products $k\nu(C)$. The projection onto $q$ is exact, with feasibility and linear optimization available by rational linear programming. Sampling and printing a full $k$-tuple takes at least $k$ output positions even with a compact coupling representation.

For the saturation assertion, let $w$ be the isotonic regression of $\nu$ from Claim 1 of `2026-12-03-codex-attack-union-closed.md`. That result gives both the exact polynomial-time computation of rational $w$ and its uniqueness as Shannon maximizer over laws that stochastically dominate $\nu$ for inclusion. Every coupled union dominates $\nu$, and the earlier Claim 2 guarantees $w\in P_k(\nu)$ by $k=\lceil1/(2\min_C\nu(C))\rceil$ for $m\ge2$. The sets $P_k(\nu)$ are nested because appending a duplicate of the first copy preserves all marginals and the union. Binary search with the linear formulation thus finds the exact first $k$, using a polynomial number of tests of polynomial bit size. For $m=1$ the answer is one.

### 2. When a least-majorized law always exists

On chains, $P_k(\nu)$ is the capped stochastic-dominance polytope from Claim 3 of `2026-12-03-codex-attack-union-closed.md`. That claim proves that its minimum squared-norm point is least majorized. For the converse, take incomparable $A,B$ in a nonchain and put $T=A\cup B$. Begin with a law supported on these three sets and let
$$
a=\frac{1}{2(k+1)},\qquad \nu_0(A)=\nu_0(T)=a,\qquad \nu_0(B)=1-2a.
$$
The following table lists unordered tuples and their probabilities in two couplings. For each row apply a uniform permutation of the tuple. Write $B^{k-1}T$ for $k-1$ copies of $B$ and one copy of $T$, and use the same convention for the other repeated entries. Let $d=a/(2k)$.

| Tuple | First coupling | Second coupling |
|---|---:|---:|
| $A^k$ | $a$ | $a-d$ |
| $B^k$ | $1/2$ | $1/2-(k-1)d$ |
| $B^{k-1}T$ | $ka$ | $ka$ |
| $B^{k-1}A$ | $0$ | $kd$ |

The second coupling replaces the mass removed from the two constant tuples with a mixed tuple of the same expected counts. The two laws have common input $\nu_0$, because the expected counts of $A$ and $T$ in the first coupling are both $ka$. In order $A,B,T$, the union laws are
$$
q_0=(a,1/2,1/2-a),\qquad
q_1=(a-d,1/2-(k-1)d,1/2-a+kd).
$$
In particular $S_2(q_0)=1-a$ and $S_1(q_1)=1/2-(k-1)d$. For any coupling of any input law on the whole family, counting entries equal to $B$ gives the necessary inequality
$$
q(B)\ge k\nu(B)+(k-1)q(A)-(k-1). \tag{1}
$$
The union $A$ precludes every occurrence of $B$, the union $B$ permits at most $k$, and any other union permits at most $k-1$. For $\nu_0$, if $S_2(q)\le1-a$, then $q(A)\ge a$. By (1) this forces $q(B)\ge1/2$, which exceeds $S_1(q_1)$.

To get strictly positive input on the whole family, let $u$ be uniform on $\mathcal F$ and take $\nu_\varepsilon=(1-\varepsilon)\nu_0+\varepsilon u$ with rational $0<\varepsilon<(k-1)d/(k^2+k)$. Mixing each displayed coupling with the diagonal coupling for $u$ gives feasible $q_{j,\varepsilon}=(1-\varepsilon)q_j+\varepsilon u$. Each $S_i$ is the maximum of sums over $i$-member subsets, so it is convex and at most one on probability vectors. Hence
$$
S_2(q_{0,\varepsilon})\le1-a+\varepsilon,\qquad
S_1(q_{1,\varepsilon})\le1/2-(k-1)d+\varepsilon .
$$
For any coupling of $\nu_\varepsilon$, the union lies in $\{A,B,T\}$ if every input does. The union bound therefore bounds the mass outside these three sets by $k\varepsilon$. A common minimizer would satisfy $q(B)+q(T)\le S_2(q)\le1-a+\varepsilon$, so $q(A)\ge a-(k+1)\varepsilon$. Since $\nu_\varepsilon(B)\ge\nu_0(B)-\varepsilon$, (1) yields $q(B)\ge1/2-(k^2+k-1)\varepsilon$. This exceeds $S_1(q_{1,\varepsilon})$ by our choice of $\varepsilon$, giving the contradiction.

### 3. Two distinct entropy optimizers

Take $k=2$ in the first coupling. For any feasible law $q=(x,y,z)$ we have $x\le1/6$, since the union $A$ requires both copies to equal $A$. By (1), $y\ge x+1/3$. In nats the tangent upper bound for Shannon entropy at $q_0=(1/6,1/2,1/3)$ gives
$$
H(q)-H(q_0)\le (x-1/6)\ln 2+(y-1/2)\ln(2/3)
\le (x-1/6)\ln(4/3)\le0.
$$
The tangent bound is strict away from $q_0$ by strict concavity. Min-entropy is $-\ln\max(x,y,z)$. If every coordinate is at most $M$, then $z=1-x-y\ge4/3-2y\ge4/3-2M$. Thus $M\ge4/9$. The second coupling in the table, using $d=1/18$ for this example, attains $(1/9,4/9,4/9)$, and equality requires $y=z=4/9$.

## Verification

The proofs use exact expected-count identities and inequalities. The following Python check reproduces the rational witnesses for every tested $k$ and the min-entropy optimizer in the two-copy example. It checks the bounds on the two leading partial sums directly from the witness tuples. The analytic argument above handles all $k$ and all support sizes.


```python
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from operator import or_

def distributions(k, a, d):
    weighted = [
        ((1,) * k, a - d),
        ((2,) * k, F(1, 2) - (k - 1) * d),
        ((2,) * (k - 1) + (3,), k * a),
        ((2,) * (k - 1) + (1,), k * d),
    ]
    marginals, unions = Counter(), Counter()
    assert sum(w for _, w in weighted) == 1
    for row, weight in weighted:
        assert weight >= 0
        for member, count in Counter(row).items():
            marginals[member] += weight * count / k
        unions[reduce(or_, row)] += weight
    return tuple(marginals[i] for i in (1, 2, 3)), tuple(unions[i] for i in (1, 2, 3))

for k in range(2, 101):
    a = F(1, 2 * (k + 1))
    d = a / (2 * k)
    nu, q0 = distributions(k, a, F(0))
    nu1, q1 = distributions(k, a, d)
    assert nu == nu1 == (a, 1 - 2 * a, a)
    assert sum(sorted(q0)[-2:]) == 1 - a
    assert max(q1) == F(1, 2) - (k - 1) * d < F(1, 2)
    assert k * nu[1] + (k - 1) * a - (k - 1) == F(1, 2)

assert distributions(2, F(1, 6), F(1, 18))[1] == (F(1, 9), F(4, 9), F(4, 9))
```

I also compared the compressed and direct tuple linear programs on three listed families, for $1\le k\le5$, with two input laws and four output objectives per case. The optima agreed within absolute tolerance $10^{-8}$ in all 120 comparisons using SciPy 1.17.1 and HiGHS. This is a numerical cross-check of the formulation. The proof uses expected counts.

```python
from functools import reduce
from itertools import product
from operator import or_

import numpy as np
from scipy.optimize import linprog

def direct(family, k, nu, cost):
    tuples = list(product(family, repeat=k))
    counts = [[row.count(member) for row in tuples] for member in family]
    objective = [cost[family.index(reduce(or_, row))] for row in tuples]
    return solve(objective, counts, k * nu)

def solve(objective, matrix, rhs):
    result = linprog(objective, A_eq=matrix, b_eq=rhs, method="highs")
    assert result.success, result.message
    return result.fun

def compressed(family, k, nu, cost):
    lengths = {k}
    pending = [k]
    while pending:
        size = pending.pop()
        if size > 1:
            for child in (size // 2, (size + 1) // 2):
                if child not in lengths:
                    lengths.add(child)
                    pending.append(child)
    rows = {key: i for i, key in enumerate(product(sorted(lengths), family))}
    splits = [
        (size, left, right)
        for size, left, right in product(sorted(lengths), family, family)
        if size > 1
    ]
    matrix = np.zeros((len(rows) + 1, len(family) + len(splits)))
    rhs = np.zeros(len(rows) + 1)
    for j, member in enumerate(family):
        matrix[rows[k, member], j] = -1
        matrix[-1, j] = 1
        rhs[rows[1, member]] = -k * nu[j]
    rhs[-1] = 1
    for j, (size, left, right) in enumerate(splits, start=len(family)):
        matrix[rows[size, left | right], j] += 1
        matrix[rows[size // 2, left], j] -= 1
        matrix[rows[(size + 1) // 2, right], j] -= 1
    objective = np.r_[cost, np.zeros(len(splits))]
    return solve(objective, matrix, rhs)

comparisons = 0
for family in ((0, 1, 3), (1, 2, 3), (0, 1, 2, 3)):
    m = len(family)
    for k in range(1, 6):
        for weights in (np.ones(m), np.arange(m)):
            nu = weights / weights.sum()
            for shift in range(4):
                cost = (np.arange(m) + shift) ** 2 % 5 - 2
                assert abs(direct(family, k, nu, cost) -
                           compressed(family, k, nu, cost)) < 1e-8
                comparisons += 1
assert comparisons == 120
```

## Dead ends

For the frozen uniform family, exact optimization alone returns $\log m$ at every $k$. The optimizer gives no strict inequality under the hypothesized low frequencies because the optimization also allows the diagonal coupling. A quantitative structural implication from the coordinate-frequency constraints is still needed. The lower bound $1/2$ remains open. A second attempted shortcut was to replace Shannon entropy by a squared-norm, max-atom or a simultaneous majorization computation at finite $k$. The chain result cannot justify such a substitution on general supports, as Claims 2 and 3 show.

## References and novelty check

- Prior attempts read: `2026-12-01-claude-opus-5-5-survey-2026-records-and-single-coordinate-ceilings.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-wave-union-closed.md`, and `2026-12-03-codex-attack-union-closed.md`. The last two establish saturation and the chain/capped-majorization conclusions used above.
- W. Sawin, *An improved lower bound for the union-closed set conjecture*, v3, Question 9, and X. Peng, *Frequent elements in union-closed families via random prefixes and coupled unions*, v1, §9, give the strict-gain question and its equivalence to Frankl's conjecture. Peng characterizes the diagonal coupling's optimality. That result concerns whether the gain is positive and does not describe the feasible laws when there is gain. [Sawin](https://arxiv.org/abs/2211.11504) · [Peng](https://hexagonmath.org/pdf/2612.00255v1)
- Y. Jiang, *Entropy bounds and global couplings for union-closed families*, §§10.1–10.6, constructs and analyzes a particular coupling for uniform inputs. S. Costa and A. Sadhu study per-coordinate coupling inequalities and the product-method ceiling. Asaka Astronage's December 4 preprint reports a universal bound $c_{\mathrm{UC}}>0.3850905$ and formal verification of the family-wise inequality. I checked the preprint's statement and verification account. The new finite-copy results here do not improve a universal frequency bound. [Jiang](https://arxiv.org/abs/2609.08291) · [Costa–Sadhu](https://arxiv.org/abs/2610.02295) · [Astronage](https://hexagonmath.org/pdf/2612.00374v1)
- I searched for finite-copy attainable union laws, majorization in Sawin's problem, and multimarginal transport on semilattices and balanced trees. Structured multimarginal transport and parsing already use local consistency on trees. The extra compression here aggregates all nodes of the same length and uses a common rule at those nodes. The permutation step makes it sufficient to match aggregate leaf counts and yields a formulation logarithmic in the binary copy count. I did not find this formulation for coupled unions or the classification of supports permitting simultaneous finite-copy optima in the sources checked. [Altschuler–Boix-Adserà, *Math. Program.* 199 (2023), §5](https://doi.org/10.1007/s10107-022-01868-7) · [Martins et al., *On Dual Decomposition and Linear Programming Relaxations for Natural Language Processing*](https://aclanthology.org/D10-1001/)
