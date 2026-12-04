---
problem: batch-codes-optimal-redundancy
date: 2026-12-03
attempter: codex-wave-batch
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For binary linear multiset batch codes, the lower bound $\Omega(\sqrt{nk})$ holds for arbitrary encoders. The proof gives the finite inequality $\binom{r}{2t}\ge\binom{n}{t}$ when $3t\le k$, where $r$ is the redundancy. In the other direction, the full binary image of an array code with Reed–Solomon parities improves the upper bound for fixed $k$ to $O_k(\sqrt{n\log n})$. A finite reduction identifies what whole-line affine parity codes would have to satisfy to remove the remaining factor.

## Approach

I first tried to obtain square-root redundancy with a fixed number of affine direction classes. Disjoint recovery for a batch of bounded size turns out to be determined entirely by a bounded-dimensional affine subspace. A certified finite obstruction rules out the four-direction ternary-grid construction. The general upper bound follows from accounting for all of the binary information coordinates in a nonbinary erasure-recovery array. For the lower bound, a polynomial map isolates the common part of two dual words without requiring a systematic information coordinate.

## Claims

1. **[proved]** Every binary linear primitive multiset $k$-batch code of dimension $n$ and redundancy $r$ satisfies
   $$
   \binom{r}{2t}\ge\binom{n}{t}
   \qquad\text{for }1\le t\le n,\quad 3t\le k.
   $$
   Consequently $r=\Omega(\sqrt{nk})$ for $n\ge1$ and $k\ge3$. For any field of characteristic $\ell$, the analogous bound for $(\ell+1)t\le k$ is $[z^{\ell t}](1+z+\cdots+z^{\ell-1})^r\ge\binom{n}{t}$.
2. **[proved]** For each fixed $k\ge2$,
   $$
   \limsup_{n\to\infty}\frac{r_B(n,k)}{\sqrt{n\log_2 n}}
   \le \frac{(k-1)^2}{\sqrt{2}} .
   $$
3. **[proved]** Fix a prime $p$ and a set of affine directions $D\subseteq\mathbb F_p\cup\{\infty\}$. Consider the systematic binary array whose information locations are $(\mathbb F_p^d)^2$ and which stores the parity of every line in the selected directions. For $k\ge2$, this family serves every multiset of $k$ requests in all dimensions $d\ge2(k-1)$ if and only if it does so in dimension $2(k-1)$. A positive finite check would give redundancy at most $p|D|\sqrt n$ at every sufficiently large information dimension $n$.
4. **[proved]** The four-direction family with $p=3$ fails the request of three copies each of $(0,0)$ and $(e_1,e_2)$ in every $d\ge2$, where $e_1,e_2$ are independent. This is a finite calculation with a checked propositional refutation in dimension two and the restriction argument of Claim 3.

## Details

### 1. Polynomial lower bound without systematic encoding

Work over a field $F$ of characteristic $\ell$. Let the encoding be $x\mapsto G^\mathsf{T} x$ for an $n\times N$ matrix $G$. A decoder on a set of coordinates can be replaced by a linear one. Indeed, the requested source coordinate is constant on each fiber of the linear map from messages to the specified encoded coordinates. It therefore factors as a linear functional on the image of that map, and the functional extends to the entire space of the specified coordinates. Thus a recovery of coordinate $i$ gives a vector $a\in F^N$ supported on its recovery set with $Ga=e_i$. Each $e_i$ occurs in the image of $G$, so $\dim\ker G=N-n=r$. Let the columns of an $N\times r$ matrix $U$ form a basis of $\ker G$.

For a set $S\subseteq[n]$ of $t$ distinct coordinates, query $\ell+1$ copies of each member of $S$. Take the $\ell+1$ recovery vectors $a_{i,0},\ldots,a_{i,\ell}$ for each $i\in S$. Their supports are pairwise disjoint across all $i$ and all copy indices. The vectors $a_{i,0}-a_{i,j}$, $1\le j\le\ell$, belong to $\ker G$, so write $a_{i,0}-a_{i,j}=U v_{i,j}$. Define a homogeneous polynomial of degree $\ell t$ in $r$ variables by

$$
P_S(X)=\prod_{i\in S}\prod_{j=1}^{\ell}\langle v_{i,j},X\rangle .
$$

Apply the following linear map to homogeneous polynomials of that degree.

1. Substitute $X=U^\mathsf{T} Z$ with $N$ variables $Z_h$.
2. Apply $E_\ell$, the linear map that sends $Z^{\ell\alpha}$ to $Z^\alpha$ and kills every monomial with an exponent not divisible by $\ell$.
3. Substitute $Z_h=\sum_j G_{j,h}^{\ell}Y_j$ with $n$ variables $Y_j$.

After step 1, the $\ell$ factors belonging to a fixed $i$ use variables disjoint from those belonging to every other target. A term of their product can survive step 2 only when all $\ell$ choices are the same coordinate $h$. Such choices occur precisely in the common support of the $\ell$ linear forms, which is $\operatorname{supp}(a_{i,0})$. The resulting polynomial is

$$
\prod_{i\in S}\sum_h (a_{i,0})_h^\ell Z_h.
$$

Step 3 then gives $\prod_{i\in S}Y_i$, since the coefficient of $Y_j$ in the $i$th factor equals $(Ga_{i,0})_j^\ell$. These images are independent.

The linear map kills every homogeneous polynomial divisible by an $X_j^\ell$. Indeed, $X_j^\ell$ becomes $(\sum_h U_{hj}Z_h)^\ell$ after step 1. Multiplication by this polynomial commutes through $E_\ell$ as multiplication by $\sum_h U_{hj}^\ell Z_h$, by comparing monomial exponents. Step 3 sends the latter multiplier to zero because $\sum_h(G_{i,h}U_{hj})^\ell=(GU)_{ij}^\ell=0$. The map thus factors through the degree-$\ell t$ part of the quotient by $(X_1^\ell,\ldots,X_r^\ell)$. Its monomial basis has size $[z^{\ell t}](1+z+\cdots+z^{\ell-1})^r$, proving the inequality. In characteristic two this basis is squarefree and has size $\binom r{2t}$.

Taking $t=\lfloor k/3\rfloor$ when $t\le n$ and using $\binom nt\ge(n/t)^t$ and $\binom r{2t}\le(er/(2t))^{2t}$ gives $r\ge(2/e)\sqrt{nt}$. Here $t\ge k/5$ for $k\ge3$. If $\lfloor k/3\rfloor>n$, the singleton lower bound $r\ge k-1$ suffices. To see it, compare each nonzero message to zero and request one of its nonzero entries $k$ times. Each recovery set meets the support of the encoded difference, so the code has distance at least $k$. Puncturing any $k-1$ coordinates therefore preserves injectivity. For $t=1$ the finite inequality recovers the binary Rao–Vardy bound.

### 2. Counting the information bits in a binary image

Let $p\ge k-1$ be prime, let $b=\lceil\log_2(p+k)\rceil$, and set $F=\mathbb F_{2^b}$. Store a $p\times p$ array of information symbols over $F$. Choose $k-1$ slopes in the array's indexing geometry $\mathbb F_p^2$. For every line with a selected slope, encode its $p$ field symbols by a systematic Reed–Solomon code of length $p+k-1$ and store its $k-1$ parity symbols. This inner code exists because the evaluation field has enough points. Any $p$ of its coordinates determine its input.

For a batch of $k$ field-symbol requests, give each of the $u$ distinct requested locations one singleton recovery. Assign the remaining $k-u$ requests to distinct selected slopes and take their lines. On each chosen line, omit the singleton locations and all intersections with other chosen lines. This removes at most $u+(k-u-1)=k-1$ systematic symbols. The remaining systematic symbols and the $k-1$ parity symbols of the line determine its input. All recovery sets are disjoint. There are $p^2$ information symbols and $(k-1)^2p$ parity symbols, as in Asi–Yaakobi's Theorem 50.

Expand **every** coordinate, including each information symbol, in a fixed binary basis of $F$. A batch of $k$ bit requests induces a multiset of $k$ field-symbol requests, even when several bit indices belong to the same field symbol. Take the disjoint field-symbol recoveries and read the binary blocks of the selected coordinates. This gives $p^2b$ binary information bits and $(k-1)^2pb$ binary parity bits. The encoder is binary linear and systematic. Shortening by setting undesired information bits to zero and deleting those systematic bit positions preserves both disjoint recovery and the redundancy.

For fixed $k$, choose the least eligible prime with $p^2b\ge n$. Consecutive primes have ratio tending to one by the prime number theorem, and the corresponding values of $b$ also have ratio tending to one. Minimality gives $p^2b/n\to1$, and $b/\log_2 n\to 1/2$. The claimed constant follows from $pb/\sqrt{n\log_2 n}=\sqrt{(p^2b/n)(b/\log_2 n)}$. The construction reduces the former logarithmic overhead to its square root. For $k=3,4,5$ the known square-root bounds remain stronger.

### 3. Finite affine line-parity reduction

For $V=\mathbb F_p^d$, lines with slope $s\in D\cap\mathbb F_p$ have equation $y+sx=c$ for $c\in V$. Lines in the direction $\infty$ have equation $x=c$.

Translate the first requested point to the origin. The coordinates of the other $k-1$ points span a subspace of $V$ of dimension at most $2(k-1)$. Let $W$ be a subspace containing these coordinates. A selected line that meets $W^2$ has intercept in $W$ and restricts to the corresponding line in $W^2$. Two such distinct lifted lines are disjoint if parallel. If nonparallel, their equations can be inverted over $\mathbb F_p$, so their intersection lies in $W^2$.

Suppose the batch has disjoint recovery sets in the array on $W^2$. Take each recovery to be the XOR of its selected coordinates. Lift its chosen parity coordinates to the same slopes and intercepts in $V$. Keep the chosen systematic positions in $W^2$, and add every position outside $W^2$ covered an odd number of times by the chosen lines for this recovery. The parity sum at these positions is thereby canceled. Distinct recoveries use distinct parity lines, and an outside point is on at most one line among all those chosen. The lifted recoveries are therefore disjoint. For $d\ge2(k-1)$ one can always choose $\dim W=2(k-1)$, proving the sufficient direction.

Conversely, shorten a larger array to a subspace $W^2$ by fixing data outside to zero and removing those systematic symbols. Parities whose lines miss $W^2$ are zero and can be discarded. The remaining parity coordinates are precisely the line parities of the smaller array. Hence any batch property upstairs implies it on the smaller array. This also transfers a finite counterexample to larger dimensions. If the finite instance succeeds, the lengths $n=p^{2d}$ have redundancy $|D|p^d$. Shortening from the next such length gives the stated $p|D|\sqrt n$ bound.

## Verification

The linearization in §1 uses the exact local recovery condition of the [frozen Lean statement](../../lean/InfoTheory/Problems/BatchCodesOptimalRedundancy.lean). Neither bound resolves its square-root question for all fixed $k$. The lower bound extends the scope of Li–Wootters and strengthens the finite polynomial bound of Alrabiah–Guruswami in characteristic two. The upper bound uses an existing nonbinary construction with a different conversion to the binary information dimension. I checked the published Asi–Yaakobi paper, the Li–Wootters and Alrabiah–Guruswami arguments, and the finite-geometry and lifted Reed–Solomon papers of Polyanskii and coauthors. Searches included “non-systematic batch code redundancy lower bound,” “binary image batch codes square root logarithmic redundancy,” and “fixed batch size 6 square root redundancy.” I found no matching statement of either bound in those sources.

For Claim 4, the following code makes one Boolean variable for each pair of recovery and stored symbol. Pairwise exclusions enforce disjointness, and the remaining clauses enforce the XOR coefficient at each information position. The geometry here uses $y+sx=c$ for $s=0,1,2$ and $x=c$ for the fourth direction. The formula has 702 variables and 9,531 clauses. I generated the proof with Glucose4 in PySAT 1.9.dev25. The command `drat-trim batch33.cnf batch33.drat` returned `s VERIFIED` using DRAT-trim commit `2e3b2dc`.

```python
from itertools import combinations, product
from pathlib import Path

from pysat.formula import CNF, IDPool
from pysat.solvers import Glucose4

vectors = list(product(range(3), repeat=2))
points = list(product(vectors, repeat=2))
lines = list(product(range(4), vectors))
targets = [((0, 0), (0, 0))] * 3 + [((1, 0), (0, 1))] * 3
requests = range(len(targets))
ids = IDPool()
cnf = CNF()

def line_at(point, slope):
    x, y = point
    intercept = x if slope == 3 else tuple((u + slope*v) % 3 for u, v in zip(x, y))
    return slope, intercept

def use_line(request, line):
    return ids.id(("line", request, line))

def use_data(request, point):
    return ids.id(("data", request, point))

for i, j in combinations(requests, 2):
    for line in lines:
        cnf.append([-use_line(i, line), -use_line(j, line)])
    for point in points:
        cnf.append([-use_data(i, point), -use_data(j, point)])

for i, target in enumerate(targets):
    for point in points:
        variables = [use_line(i, line_at(point, s)) for s in range(4)]
        variables.append(use_data(i, point))
        for values in product((0, 1), repeat=len(variables)):
            if sum(values) % 2 != (point == target):
                cnf.append([(-var if val else var) for var, val in zip(variables, values)])

cnf.to_file("batch33.cnf")
with Glucose4(bootstrap_with=cnf.clauses, with_proof=True) as solver:
    assert not solver.solve()
    Path("batch33.drat").write_text("\n".join(solver.get_proof()) + "\n")
print(cnf.nv, len(cnf.clauses))
```

## Dead ends

- A single field line parity gives a recovery by reading the other points in the line. Distinct nonparallel lines can intersect at an unrequested point, so those recoveries cannot in general be used together. Protecting each line against arbitrary sets of $k-1$ erasures over the binary field costs logarithmic redundancy per line, already for two erasures by the Hamming bound. The field-symbol conversion reduces that cost, while the finite affine construction would need to exploit the specific intersections.
- The [previous attempt](2026-12-02-codex-open-codes.md) adds global binary checks to eliminate low-weight rectangle obstructions. Eliminating those words is a distance condition. The six-request calculation above involves all possible disjoint XOR recovery sets for the specified line code.

## References

- H. Asi and E. Yaakobi, “Nearly optimal constructions of PIR and batch codes,” *IEEE Trans. Inf. Theory*, 65(2):947–964, 2019, Lemma 49 and Theorems 50 and 54. [Published text](https://yaakobi.net.technion.ac.il/files/2020/07/41_PIR_Batch_IT19.pdf).
- A. Vardy and E. Yaakobi, “Constructions of batch codes with near-optimal redundancy,” *IEEE ISIT*, 2016. [Published text](https://yaakobi.net.technion.ac.il/files/2017/03/66_Batch_ISIT16.pdf).
- R. Li and M. Wootters, “Improved batch code lower bounds.” [Author version](https://arxiv.org/abs/2106.02163).
- O. Alrabiah and V. Guruswami, “Revisiting a lower bound on the redundancy of linear batch codes,” ECCC TR21-145, 2021. [Author version](https://eccc.weizmann.ac.il/report/2021/145/).
- S. Rao and A. Vardy, “Lower bound on the redundancy of PIR codes.” [Author version](https://arxiv.org/abs/1605.01869).
- N. Polyanskii and I. Vorobyev, “Constructions of batch codes via finite geometry,” *IEEE ISIT*, 2019. [Author version](https://arxiv.org/abs/1901.06741).
- L. Holzbaur, R. Polyanskaya, N. Polyanskii, and I. Vorobyev, “Lifted Reed–Solomon codes and lifted multiplicity codes,” *IEEE Trans. Inf. Theory*, 2021. [Author copy](https://nikitapolyanskii.com/writings/2021-10-lifted-reed-solomon/paper.pdf).
