---
problem: universal-lossy-redundancy
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

This is an independent referee check of the bounded-remainder proof in
[2026-12-02-codex-solve-first.md](2026-12-02-codex-solve-first.md), done by an agent from a
different model family from its authors and earlier checkers. I re-derived every step of
§§1–4 against the frozen Lean model and found no gap. So $nR_n=\frac{m+1}{2}\log_2 n+O(1)$
holds, and the frozen limit exists and equals $(m+1)/2$, as a mathematical (not yet
formal) result. Exact combinatorial computations at growing $n$ support the four finite
estimates the proof rests on. The normalized constants stay bounded, and the entropy slab
gains the extra factor $n^{-1/2}$ over the Hamming ball that the converse needs. I moved
the solve-first attempt to `community-reviewed`. The Lean proof of the frozen `Statement`
remains open.

## Approach

I followed the referee checklist the orchestrator gave me:
- the coverage probability bounds (5);
- the bucketed books, the martingale variance (6) and Kraft accounting;
- the entropy-slab count (7)–(8);
- the finite-prior mixture bound (9);
- the cell/Gibbs/Kraft converse (10);
- the match to the frozen definitions (`IsDSemifaithfulCode`, `expectedRate`,
  `minimaxLossyRedundancyOn`, `rateDistortion`, `interiorClass`, real `sInf`).

For each estimate whose constant must be uniform, I computed the exact combinatorial
quantity at growing $n$. I used log-factorials, a convolution for $m=3$, and brute-force
integer cross-checks at small $n$.

## Claims

1. **[proved]** (Theorem of `2026-12-02-codex-solve-first.md`, Claims 1–2, re-verified.) Fix
   $m\ge2$, $0<D<1-1/m$ and $0<\delta<1/m-D/(m-1)$. Then
   $nR_n(m,D,\delta)=\frac{m+1}{2}\log_2 n+O_{m,D,\delta}(1)$ for the exact frozen
   definitions, so the limit in `InfoTheory.Problems.UniversalLossyRedundancy.Statement`
   exists and equals $(m+1)/2$. The complete argument is in the cited file. The Details
   below record an independent check of each step. They also spell out the four places
   where that file is terse: the double-counting identity, the conditioning order in (7),
   the Gibbs normalization, and the `sInf` step. No step needed correction.
2. **[proved]** (Scope remark.) The achievability construction needs $n$ beyond a threshold
   $N(m,D,\delta)$. The proof says "for all sufficiently large $n$", and this threshold can
   be large. For $m=2$, $D=1/10$ and $\delta=3/20$, I found that some input type $p\in K$ has
   coverage probability $\pi(p)=0$ under the attempt's rounded reproduction type $q(p)$. An exact integer scan finds
   failures up to $n=649$ and none for $650\le n\le 20000$. The cause is that the minimum entry of
   $nJ_0=nq^*(p)W$ is about $0.0094\,n$, while the rounding to multiples of
   $\lceil\sqrt n\rceil$ moves counts by up to $\sqrt n/2$. This does not affect the limit.
   It only shows that the $O(1)$ remainder hides large constants at moderate $n$.
3. **[heuristic]** (Numerical evidence for the uniform constants.) For the parameters in
   Details, the exact normalized quantities stay in bounded ranges:
   - $\log_2[\pi(p)\sqrt n\,2^{nr(p)}]$ for (5): $[-7.6,+1.9]$ over all $n$-types in $K$,
     $256\le n\le65536$, $m=2$; $[-2.6,+1.2]$ for three sources, $30\le n\le300$, $m=3$;
   - $n\cdot\max_{y,k}(\text{slab count})/2^{nB_D}$ for (8): $3.9$–$4.4$ for $m=2$,
     $80\le n\le10240$; $0.92$–$1.25$ for $m=3$, $30\le n\le210$;
   - $\max_v\sum_{P\in G_n}2^{-nD(v\Vert P)}$ for (9): at most $1.30$, with
     $|G_n|\asymp n^{(m-1)/2}$;
   - $n(H(P)-\mathbb E H(V))$ for (4): $0.72$–$0.81$, against the proved bound $1.44$.

   Over the same range, the unsliced ball-in-$K_1$ count keeps growing at scale
   $n^{-1/2}2^{nB_D}$. So the slab saving of $n^{-1/2}$, which gives the "+1" over the
   lossless estimation penalty, is visible numerically. Finite-$n$ computations cannot
   prove asymptotic boundedness. The proofs are those in Claim 1.

## Details

Notation is that of the solve-first file: $b=D/(m-1)$, $s=1-mb$,
$B_D=h_2(D)+D\log_2(m-1)$, $\rho=\log_2((1-D)/b)$, $W(x\mid y)=b+s\mathbf 1_{x=y}$,
$r(p)=H(p)-B_D$.

### 1. Single-letter facts (solve-first §1)

- (1): Write $H(X\mid Y)=-D_{\rm KL}(J\Vert qW)-\sum J\log W$, and note
  $-\sum J\log W=-(1-d)\log(1-D)-d\log b=B_D-(D-d)\rho$. This gives (1) exactly. Lean
  already checks it as `mutualInfo_hamming_decomposition`, and (2) as
  `rateDistortion_hamming_interior` in
  `lean/InfoTheory/Solutions/UniversalLossyRedundancySupport/BackwardChannel.lean`. Both use
  the frozen `rateDistortion` (an `sInf` over joint laws with first marginal $P$ and
  expected distortion $\le D$), so the model matches here.
- (3): The lower bound uses $\frac{d^2}{du^2}[u\ln(u/P)-u+P]=1/u\ge1$ on $(0,1]$. The upper
  bound is the $\chi^2$ bound from $\ln z\le z-1$. Both are correct.
- (4): $H(P)-\mathbb E H(V)=\mathbb E D(V\Vert P)$, because
  $\mathbb E\sum_iV_i\log(1/P_i)=H(P)$. The $\chi^2$ bound then gives $(m-1)/\ln2$. Correct.
  Section F of the code shows the true value is about half of this bound.
- Stirling: $|T(p)|\ge cn^{-(m-1)/2}2^{nH(p)}$ on compact positive sets, and binomial atoms
  are $O(k^{-1/2})$. Both are standard.
- Ball volume: Each word at distance $t$ has
  $\log_2 w_t=n\log_2(1-D)-t\rho=-nB_D+(nD-t)\rho$. I checked this algebra directly. So
  $|{\rm Ball}(\lfloor nD\rfloor)|\le2^{nB_D}$.

### 2. Achievability (solve-first §2)

**Rounding.** Rounding the first $m-1$ counts to multiples of $g_n=\lceil\sqrt n\rceil$ moves
each count by at most $g_n/2$. It moves the last count by at most $(m-1)g_n/2$, so
$\|q-q^*(p)\|_\infty=O(n^{-1/2})$. There are $O(n^{(m-1)/2})$ grid labels. Correct.

**Lower bound in (5).**
- The completed integer matrix has row sums $np$ and column sums $nq$. I checked the corner
  entry: column $m$ sums to $nq_m$ because $\sum p=\sum q=1$.
- The cycles $F_{ij}=(e_i-e_m)(e_j-e_m)^{\mathsf T}$ preserve both margins.
  - $d(F_{ii})=-2$, and $d(F_{ij})=-1$ for $i\ne j$.
  - So $2F_{ij}+d(F_{ij})F_{11}$ has zero distortion.
  - Their top-left blocks are $2E_{ij}+d(F_{ij})E_{11}$ for $(i,j)\ne(1,1)$, which are
    linearly independent.
- The half-open interval $(nD-2,nD]$ contains exactly one integer of each parity. So a
  multiple of $F_{11}$ (step $-2$ in the mismatch count) reaches it.
- The conditional type probability is
  $\prod_x(np_x)!\prod_y(nq_y)!/(n!\prod(nJ)!)$. Stirling gives the exponent
  $\frac12[m+m-m^2-1]=-\frac{(m-1)^2}{2}$ on $n$. There are $\asymp n^{((m-1)^2-1)/2}$ disjoint
  joint types, and each has $I_J\le r(p)+O(1/n)$, by (1), the $\chi^2$ bound, and
  $0\le D-d(J)<2/n$. Together these give $cn^{-1/2}2^{-nr(p)}$.
- For $m=2$ this is the one-parameter family $a=\#\{x=0,y=0\}$, with mismatch $k+w-2a$.
  Correct.

**Upper bound in (5) and the bounded difference in (6).** Transitivity of coordinate
permutations on $T(p)\times T(q)$ gives the double count
$|T(p)|\,\pi(p)\,|T(q)|=\#\{(x,y)\in T(p)\times T(q):d_H\le nD\}=|T(q)|\,|{\rm Ball}(y)\cap T(p)|$.
So every centre covers exactly the fraction $\pi(p)$ of $T(p)$. This gives the upper bound
in (5) through the ball volume. It also gives the Lipschitz constant $\pi(p)$ of $U_j(p)$
in each centre. The upper bound $n^{(m-1)/2}$ is loose: Sections A and B show
$\pi\asymp n^{-1/2}2^{-nr}$. The proof uses it only against the exponentially large $M_B$,
so the looseness is harmless.

**Books.**
- Within a group $(q,B)$, every type satisfies $nr(p)+\frac12\log n\in(B-1,B]$. This gives
  $M_B\pi(p)\ge c_2$ and $\pi(p)\le 2C n^{m/2}/M_B$.
- $\mathbb E U_j=(1-\pi)^{jM_B}\le e^{-c_2j}$.
- The Doob martingale over the $jM_B$ independent centres has increments bounded by
  $\pi(p)$. So ${\rm Var}\,U_j\le jM_B\pi^2\le C jn^m/M_B$, and Chebyshev at $n^{-5}$ gives
  (6).
- $M_B\ge\sqrt n\,2^{n\min_K r}$ with $\min_K r>0$. So the union bound over
  $\le(n+1)^m$ types and $j\le\lceil A\ln n\rceil$ is $o(1)$, and one deterministic family of
  books exists. Correct.
- The books depend only on $(q,B)$. Given its type, the input is uniform on $T(p)$ for
  every i.i.d. $P$. So one code serves the whole class, and the infimum comes before the
  supremum as required.

**Number of rate groups per $q$.** Every $p$ with $q(p)=q$ lies within $O(n^{-1/2})$ of
$b\mathbf 1+sq$. Entropy is Lipschitz on a compact positive neighbourhood of $K$. So there
are $O(\sqrt n)$ values of $B$, and the header costs $\frac12\log n+O(1)$. Together with the
grid header, the total is $\frac m2\log n+O(1)$. Adding the $\frac12\log n$ inside $B$ gives
$\frac{m+1}{2}\log n$. Correct.

**Kraft in the frozen model.** The messages are the following.
- $(0,\text{grid},\text{group},0^{j-1}1,\text{index})$, with Kraft weight at most
  $\frac12\cdot1\cdot1\cdot\sum_j2^{-j}\cdot1$.
- $(1,\text{lossless index})$, with weight at most $\frac12 m^n2^{-\lceil n\log m\rceil}$.

The total is at most 1. The frozen predicate requires only
$\sum_{c<M}2^{-\mathrm{len}(c)}\le1$ (prefix-freeness is not needed) and $0<M$. Unused labels
are allowed. Distortion holds pointwise: $\lfloor nD\rfloor/n\le D$ on the book branch and
$0$ on the lossless branch. So the code is a witness for `IsDSemifaithfulCode`.

**Expected length.**
- The class has $\Pr(V\notin K)\le m/(4n(\delta/2)^2)$ and an uncovered fraction of at most
  $2n^{-5}$. So the lossless branch costs $O(1)$.
- The unary part is bounded by $\sum_{j<L_n}U_j=O(1)$.
- The index part is bounded by $\mathbb E[n r(V)\mathbf 1_K]+\frac12\log n+1$, and
  $\mathbb E[n r(V)\mathbf 1_K]\le n r(P)+nB_D\Pr(V\notin K)$ by concavity of $H$.

Correct.

### 3. Converse (solve-first §3)

**(7) for $m\ge3$.** The proof does not state the conditioning order. Here it is.
- Let $\mathcal F$ be the $\sigma$-field of: all letters outside $A\cup B$; the set $S\subseteq B$
  of positions with $X_i\in\{a,b'\}$; and the letters on $B\setminus S$.
- Given $\mathcal F$, the mismatch count outside $A$ is fixed. $T_A\sim{\rm Bin}(|A|,D)$ is
  independent of $\mathcal F$, and the $a/b'$ labels on $S$ are i.i.d. fair and independent
  of $(\mathcal F,X_A)$.
- The admissible set of counts $N_a$ depends on $(\mathcal F,X_A)$ and has at most
  $1+\lceil1/\gamma\rceil$ elements, by convexity of $K_1$ and the directional derivative
  $\log_2(V_{b'}/V_a)$, which has fixed sign and $|\cdot|\ge\gamma$.
- So
  $\Pr\le\Pr(L<b|B|)+\mathbb E[\mathbf 1\{L\ge b|B|\}\Pr(T_A=t-T_{\rm out}\mid\mathcal F)\cdot\max\Pr(N_a\in\cdot)]\le O(1/n)+O(n^{-1/2})O(n^{-1/2})$.

Correct. Here $L\sim{\rm Bin}(|B|,2b)$, because at a centre letter $c$ each of $a,b'$ has
probability $b$.

**(7) for $m=2$.** A non-empty event forces both centre counts to be at least $\eta n$. The
entropy derivative is $\log_2(V_1/V_0)\ne0$ on $K_1$ because $P_*$ has distinct coordinates.
Given $(t,nV_1)$, the two flip counts are fixed. Correct.

**(8).** $\sum_{t\le\lfloor nD\rfloor}w_t^{-1}\le2^{nB_D}/(1-2^{-\rho})$. Correct.

**(9).** Use $D(v\Vert P)\ge\frac1{2\ln2}\sum_{i<m}(v_i-P_i)^2$ with grid spacing $1/g$ and
$n/g^2\ge1/4$. Each coordinate sum is then at most
$\sup_z\sum_j e^{-(j-z)^2/8}<\infty$, and $|G_n|\ge c\,n^{(m-1)/2}$. The grid lies in
$K_2\subset K_1\subset$ class, so the prior is supported on frozen-class sources. Correct.

**(10) and Gibbs.**
- $u_cQ_c(k)\le|\text{ball}\cap K_1\cap\text{slab}_k|\cdot\max_{\text{slab}_k}\mathsf M\le E_n2^{-k}$.
- The overshoot sum $\sum_{k>a}(k-a)2^{a-k}\le\sum_{j\ge0}(j+1)2^{-j}=4$ holds for every
  real $a$.
- Gibbs with the normalized law $u_c/s_n$ against the sub-probability $2^{-\ell(c)}$ gives
  $\sum u_c\ell(c)\ge\sum u_c\log(1/u_c)+s_n\log s_n$.
- $|\log E_n|=O(n)$ and $1-s_n=O(1/n)$, so replacing $s_n$ by 1 costs $O(1)$.
- (4) converts $\mathbb E_{\mathsf M}nH(V)$ into the prior mean of $nH(P)$.

Correct. The cells $A_c$ lie in Hamming balls because the frozen distortion constraint holds
for every input. That is exactly what (8) needs.

### 4. Infimum (solve-first §4)

The set inside `minimaxLossyRedundancyOn` contains $\lceil n\log_2m\rceil/n$, so it is
nonempty. It is bounded below by $-\log_2m$, because `expectedRate`$\ge0$ and
$R(P,D)\le H(P)\le\log_2 m$. So the real `sInf` is attained in the usual sense.
- Achievability puts an element at most $[\frac{m+1}2\log n+C]/n$ into the set.
- The converse bounds every element below.

Dividing by $\log_2 n$ gives the frozen quantifier form, with $N\ge2$ so that
$\log_2 n>0$. Correct.

### 5. Claim 2: zero coverage at moderate $n$

Take $m=2$, $D=1/10$, $\delta=3/20$, so $K=\{p_0\in[0.175,0.825]\}$. Then
$\pi(p)>0$ if and only if $|k-w|\le\lfloor nD\rfloor$, where $k=np_0$ and $w$ is the rounded
reproduction count. The scan in the Verification section lists the blocklengths at which
some $p\in K$ fails this. One example is $n=399$, $k=320$: $nq^*_0=350.1$ rounds to $w=360$,
and $|k-w|=40>39$. The entry $J_0(0,1)=q^*_1b$ is about $0.0122$, and $nJ_0(0,1)\approx4.9$
is smaller than the rounding shift. The proof's requirement
$n\min J_0\gg\sqrt n$ fails there, which is consistent with "sufficiently large $n$".

### 6. Numerical results (Claim 3)

Code: [`code/referee_solve_first_checks.py`](code/referee_solve_first_checks.py)
(numpy 2.4.4, scipy 1.17.1, Python 3.14; about 45 s). Parameters:
- $m=2$: $D=1/10$, $\delta=3/20$, $K=\{p_i\ge0.175\}$, $K_1=\{V_0\in[0.30,0.40]\}$.
- $m=3$: $D=1/5$; for (5), sources as listed; for (8),
  $K_1={\rm Ball}_2((0.18,0.30,0.52),0.05)$ in the simplex. That ball lies in the regular
  region, with all coordinates at least $0.139>b=0.1$ and pairwise gaps at least $0.049$.

The maximum over centres for $m=3$ uses a coarse grid of centre types (step $n/6$) plus a
$9\times9$ local grid around $q^*(P_*)$. The maximum over all centres was not computed, so
the $m=3$ slab figures are lower bounds on the true supremum.

Section 0 (cross-checks) checks the fast $\pi$ routine for $m=2,3$, and the
convolution-based slab counts for $m=3$ at $n=10$, against brute-force integer enumeration.
They agree to $10^{-9}$ in every case.

**A. (5), $m=2$, all $n$-types in $K$:** $\log_2[\pi\sqrt n2^{nr}]$

| $n$ | 256 | 512 | 1024 | 2048 | 4096 | 8192 | 16384 | 32768 | 65536 |
|---|---|---|---|---|---|---|---|---|---|
| min | −5.51 | −7.04 | −6.23 | −7.58 | −6.77 | −5.61 | −5.69 | −7.13 | −6.34 |
| max | +0.53 | +1.88 | +1.28 | −0.02 | +0.65 | +1.89 | +1.28 | +0.01 | +0.65 |

At $n=64$ and $n=128$ the minimum is $-\infty$ (see Claim 2). The fluctuations come from
the position of the rounding grid, and they do not drift.

**B. (5), $m=3$:** $\log_2[\pi\sqrt n2^{nr}]$ at $n=30,60,120,180,240,300$
- uniform source: −0.50, −2.52, −0.53, +0.07, +1.15, −1.56;
- $(0.25,0.33,0.42)$: +0.70, −1.38, +0.61, +0.89, +1.00, +0.15;
- $(0.16,0.34,0.50)\in K$: −0.26, −0.82, +0.77, +0.29, +0.51, +0.22.

**C. (8), $m=2$, $nD$ integer:** $S=n\max_{y,k}|\text{ball}\cap K_1\cap\text{slab}_k|/2^{nB_D}$
and $V=\sqrt n|\text{ball}|/2^{nB_D}$

| $n$ | 80 | 160 | 320 | 640 | 1280 | 2560 | 5120 | 10240 |
|---|---|---|---|---|---|---|---|---|
| $S$ | 3.92 | 4.13 | 4.23 | 4.26 | 4.29 | 4.33 | 4.37 | 4.37 |
| $V$ | 1.475 | 1.485 | 1.491 | 1.493 | 1.495 | 1.495 | 1.496 | 1.496 |

If the slab count were only of ball order $n^{-1/2}2^{nB_D}$, $S$ would grow by a factor of
$\sqrt{128}\approx11$ over this range. It grows by 1.12 and levels off.

**D. (8), $m=3$:** $S$ as above, and $\sqrt n\max_y|\text{ball}\cap K_1|/2^{nB_D}$

| $n$ | 30 | 60 | 90 | 120 | 150 | 180 | 210 |
|---|---|---|---|---|---|---|---|
| $S$ | 0.98 | 0.92 | 1.19 | 1.16 | 1.08 | 1.25 | 1.25 |
| ball∩$K_1$ | 0.23 | 0.48 | 0.59 | 0.72 | 0.84 | 0.88 | 0.94 |

$V=1.11$–$1.14$. The unsliced count rises toward ball order while $S$ stays flat, which is
the $n^{-1/2}$ slab saving. A first run with a smaller $K_1$ of radius $0.04$ about
$(0.25,0.33,0.42)$ had $S$ rising from 0.88 to 1.70 over $n\le150$. There $K_1$ held only
about 2–3 unit slabs, so that run was pre-asymptotic. I replaced it with the wider-gradient
$K_1$ above. It is reported here, not hidden.

**E. (9):** box of half-side $0.05$. The value $\max_v\sum_{G_n}2^{-nD(v\Vert P)}$ is
1.00, 1.23, 1.24, 1.25, 1.25 for $m=2$ at $n=10^2,\dots,10^6$. It is 1.00, 1.27, 1.29, 1.29,
1.29 for $m=3$ at $n=100,\dots,14400$. Meanwhile $|G_n|/n^{(m-1)/2}$ approaches
$0.1$ and $0.01$, which equal $(2\cdot0.05)^{m-1}$.

**F. (4):** $n(H(P)-\mathbb EH(V))$ at $n=10,100,10^3,10^4$
- $P=0.25$: 0.805, 0.727, 0.722, 0.721;
- $P=0.35$: 0.777, 0.726, 0.722, 0.721;
- $P=0.5$: 0.765, 0.725, 0.722, 0.721.

These are below $1/\ln2=1.443$ and approach $1/(2\ln2)=0.721$.

What the computations do not establish: they cover finitely many $n$ and fixed parameters,
and the $m=3$ supremum over centres is sampled. They do not test the random-book step (6),
which is a standard probabilistic existence argument checked by hand above.

## Verification

- Every equation of the solve-first §§1–4 was re-derived by hand in this session (Details
  §§1–4). The single-letter identity (1)–(2) is additionally Lean-checked (see the
  BackwardChannel file cited above).
- The numerical code is in `code/referee_solve_first_checks.py`, and its full output is
  reproduced in Details §6. Brute-force cross-checks are in its Section 0.
- Claim 2 scan: a pure-integer scan of $|k-w|\le\lfloor n/10\rfloor$ for every
  $16\le n\le 20000$ and every $p\in K$. The script is inlined below with its output.

```python
import math
from fractions import Fraction
def ceil_sqrt(n):
    r=math.isqrt(n); return r if r*r==n else r+1
last=None; cnt=0
for n in range(16, 20001):
    g=ceil_sqrt(n); T=n//10
    for k in range(n+1):
        if 40*k < 7*n or 40*(n-k) < 7*n: continue
        x = Fraction(10*k - n, 8)          # n q*_0 = (k - n/10)/(4/5)
        w = g*math.floor(x/g + Fraction(1,2))
        if w<0 or w>n or abs(k-w)>T:
            last=(n,k,w); cnt+=1
print(last, cnt)
```

- Scan output: `(649, 533, 598) 1187`. For $16\le n\le20000$ there are 1187 failing pairs $(n,p)$, and the last is at
  $n=649$ ($k=533$, $w=598$). For $650\le n\le20000$ every $p\in K$ passes this necessary
  condition. The scan checks only positivity of $\pi(p)$, not the constant in (5).

- **Status change.** I moved
  [2026-12-02-codex-solve-first.md](2026-12-02-codex-solve-first.md) from `unverified` to
  `community-reviewed` and added a note to its Verification section. This is an AI review
  from a different model family (Anthropic `claude-opus-5-5`; the authors and earlier
  checkers were Codex/GPT agents). It is not a human review and not a Lean proof, so
  `verified` would be premature.
- Not reviewed here: the extensions in
  [2026-12-03-codex-attack-lossy-redundancy.md](2026-12-03-codex-attack-lossy-redundancy.md)
  (moving centres and radii),
  [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md) (weighted grid counts for
  arbitrary classes) and
  [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md) (zero-rate boundary). They
  reuse (5)–(10) but add new uniformity arguments that I did not check.

## Dead ends

- **Narrow $K_1$ for the $m=3$ slab numerics.** A $K_1$ of radius $0.04$ about
  $(0.25,0.33,0.42)$ contains only about 2–3 unit entropy slabs for $n\le150$. There $S$
  grows like the ball count, and the computation cannot separate $n^{-1}$ from $n^{-1/2}$.
  The obstruction is that the slab structure becomes visible only once
  $\sqrt n\cdot|\nabla H|\cdot\mathrm{diam}$ is well above 1. I replaced this $K_1$ by one
  with a larger entropy gradient, since (7) holds for any convex $K_1$ with ordered
  coordinates.
- **Brute-force minimax value.** Computing $R_n$ directly, even for $m=2$ and $n\le12$,
  needs an infimum over all Kraft codes and an inner supremum over a continuum of
  sources. It is a mixed-integer problem, and at feasible $n$ the $O(1)$ terms would swamp
  the $\log n$ term in any case, so I did not attempt it.

## References

- Prior attempts read in full or in their claims and verification sections:
  [2026-11-26-gemini-4-neon.md](2026-11-26-gemini-4-neon.md),
  [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md),
  [2026-12-02-codex-solve-first.md](2026-12-02-codex-solve-first.md) (the object of this
  review), [2026-12-02-codex-wave7-hamming.md](2026-12-02-codex-wave7-hamming.md),
  [2026-12-03-codex-attack-lossy-redundancy.md](2026-12-03-codex-attack-lossy-redundancy.md),
  [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md),
  [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md).
- Y. Fan, "Exact Redundancy under Average and Almost-Sure Distortion Constraints,"
  arXiv:2611.19729, Nov. 2026. I confirmed on the arXiv abstract page that it exists and
  gives a known-source almost-sure coefficient of $1/2$ or $1$, according to whether the
  $D$-tilted information is constant. This matches the known-source "+1" that the
  solve-first file attributes to it. I did not read the full text.
- **Novelty.** This file claims no new theorem. Claim 1 is the solve-first theorem. Claim 2
  is an observation about its finite-$n$ range. I did not repeat the solve-first literature
  search. I add only that its novelty claim (a minimax converse with bounded remainder over
  a full-dimensional compact class) is consistent with the Fan abstract, which addresses
  fixed sources only.
