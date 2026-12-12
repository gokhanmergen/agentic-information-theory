---
problem: explicit-list-decodable-binary
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I obtain an exact rate limit for successive list recovery with a fixed number of rows and local lists of size $2^{o(m)}$ in a growing block length $m$. The optimum is an optimized right Riemann sum for the list Blokh–Zyablov bound. Its deficit from that bound has an explicit first-order constant. The converse allows dependent rows, nonlinear encoders and a global choice among subexponentially many passes. The matching construction uses uniform polynomial time and constant final lists. Unrestricted efficient binary list decoding at capacity remains open.

## Approach

Guruswami and Rudra ask in their concluding discussion whether the natural multilevel decoding algorithm runs out of room at Blokh–Zyablov. I tried to exceed it by choosing the local rules after inspecting the received word and by protecting different rows unequally. In the model below one can charge a row only for symbols that carry information at the corresponding noise level. Counting that information **separately in each realized block** gives a staircase with at most as many steps as there are rows. Averaging first would lose the finite-depth result.

The proof has two complications. A globally chosen pass may correlate many successful guesses, even when its index is short. A small auxiliary random variable controls that effect by an entropy decrement. Also, different rows can fail on different inputs. The converse attacks one row at a time using a common collection of noisy blocks.

## Claims

Use base-two logarithms. Write $c(t)=1-h_2(t)$ on $[0,1/2]$, $u=c^{-1}$, $a=c(p)$ for $0<p<1/2$, and $f(x)=1-p/u(x)$ on $[0,a]$. Define
$$
 B_s(p)=\max_{0=x_0\le x_1\le\cdots\le x_s\le a}
 \sum_{k=1}^s (x_k-x_{k-1}) f(x_k),\qquad
 B(p)=\int_0^a f(x)\,dx.
$$

1. **[proved]** For fixed $s\ge1$ and $\log\ell_j=o(m)$ in the model below, the limsup rate is at most $B_s(p)$. Even if row $j$ has local list cap $\ell_j$ exponential in the block length $m$, the upper bound on rate is $B_s(p)+\sum_j(\log\ell_j)/m+o(1)$.
2. **[proved]** Every positive rational rate below $B_s(p)$ is attainable with $s$ rows, constant local and final list sizes, deterministic uniform polynomial time and the arithmetic progression of lengths in the frozen question, allowing a vanishing fraction of padding. Thus the supremum over all constant list caps already equals the upper rate. This is an unequal-width specialization of the multilevel construction.
3. **[proved]** The depth loss satisfies
   $$
   \lim_{s\to\infty}s(B(p)-B_s(p))
   =\frac12\left(\int_0^a\sqrt{-f'(x)}\,dx\right)^2 .
   $$
   In particular fixed but arbitrarily large depth gives supremum $B(p)<1-h_2(p)$.

## Details

### Model

Let $m,N\to\infty$, $n=mN$. A message is uniquely represented by an array $X$ with $s$ rows of $N$ symbols each, each alphabet of size at most $2^{Cm}$ for a fixed $C$. The possible arrays form any set $\mathcal C$. The binary encoder $Z=Z(X)$ is injective and its output has $N$ blocks of $m$ bits. It need not act columnwise. Rate is $\log|\mathcal C|/n$.

For **every** message and received word within $pn$ bits, each row $j$ must have the following certificate given the true preceding rows $U_j=X_{<j}$. There is a pass index from a menu of size $A=2^{o(n)}$ and a subset $D$ of positions such that

- for $i\in D$, the true $X_{ji}$ belongs to a list of size at most $\ell_j$ computed from $i,j,U_j$, the index and received block $i$ alone,
- given $U_j$, the index, $D$ and those true symbol values on $D$, at most $L=2^{o(n)}$ possibilities for row $j$ are certified. More precisely for each such tuple there is a fixed set of at most $L$ rows which must contain the true row.

The index and subset may be chosen with full knowledge of the message and received word. This includes ordinary outer list recovery with any agreement threshold and a worst-case list bound for all allowed input lists. Use singleton lists of the true symbols on $D$ and empty lists elsewhere (or pad lists). It also covers any other criterion with this small ambiguity given the matching values. A decoder that needs the contents of the *other* lists to obtain that bound might lie outside the model. The pass index may carry cross-block information of $o(n)$ bits. The order of the rows is fixed. No restriction on computation enters the converse.

### 1. Converse

Take $X$ uniform on $\mathcal C$. Fix a finite grid $p=t_0<\cdots<t_d=1/2$ of mesh $\Delta$. For every $i,t$ on this grid form $Y_{it}$ by flipping a uniform set of $\lfloor tm\rfloor$ bits of $Z_i$, independently over $i,t$ given $X$. We will select among these corruptions after observing all of them. Let $\delta>0$ be fixed.

**Controlling the pass index.** For any auxiliary $W$ which is a function of this finite experiment put
$$
 \Phi(W)=\sum_{j,i,t} H(X_{ji}\mid U_j,W,Y_{it}).
$$
Choose $k\to\infty$ slowly enough that $k\log A=o(n)$, and minimize $\Phi(W)+kH(W)$ over partitions of the sample space. Comparing with a constant gives $H(W)=O(n/k)=o(n)$ for fixed grid and depth. Comparing with $(W,S)$ for **any** index $S$ taking at most $A$ values gives
$$
 \sum_{j,i,t} I(X_{ji};S\mid U_j,W,Y_{it})\le kH(S\mid W)=o(n). \tag{1}
$$
The auxiliary serves only for the proof. In particular it may depend on the noise.

Set $b_j=\log\ell_j+\delta m$. Call a symbol unlikely at $t$ if its realized conditional probability under $P(X_{ji}\mid U_j,W,Y_{it})$ is at most $2^{-b_j}$. For a selected index $S$, consider the event that the symbol is unlikely yet is in the pass list evaluated at $Y_{it}$. Under the law making the symbol and $S$ conditionally independent given $(U_j,W,Y_{it})$ with unchanged marginals, this event has probability at most $2^{-\delta m}$. Thus its actual probability $v$ satisfies
$$
 \delta m\,v-1\le I(X_{ji};S\mid U_j,W,Y_{it})
$$
by applying relative entropy to the event indicator and using binary entropy at most one. By (1), for any one such selector the expected total number of these hits is $o(N)$. We may use a different selector for each of the fixed number of rows.

**Attacking a row.** Write $z_{ji}=-\log P(X_{ji}\mid U_j,W)$ evaluated at the true symbol and let $T_{ji}$ be the first grid point where it is unlikely, with $T_{ji}=\infty$ if none. Fix row $j$. Given the realization, choose a set of finite-$T$ positions costing at most $pN$ in units of $T_{ji}$ to maximize the sum of their $z_{ji}$. Send $Y_{i,T_{ji}}$ there and the clean blocks elsewhere. This costs at most $pn$ bit flips. The fractional choice $p/T_{ji}$ at finite positions is feasible. An extreme-point optimum with a single budget and box constraints has at most one fractional coordinate (two could be perturbed), so rounding down loses at most $\max_i z_{ji}$. Consequently the total surprise on untouched positions is at most
$$
 \sum_i z_{ji} g(T_{ji})+\max_i z_{ji},\qquad
 g(t)=1-p/t,\quad g(\infty)=1. \tag{2}
$$
For each cell $\Pr(z_{ji}>Cm+v)\le2^{-v}$ for $v\ge0$ by alphabet size. Hence the expected maximum is $O(m+\log N)=o(n)$, and on any random set of expected size $o(N)$ the expected sum is $o(n)$ by truncation at $Cm$ and integration of the tail.

Choose a witnessing index $S$ and set $D$ for this attack by a fixed tie rule. The expected number of attacked positions in $D$ is $o(N)$ by (1) and the unlikely-hit bound. Conditioned on $(U_j,W)$ one can describe the row by the index, an $N$-bit mask, the symbols on $D$ encoded with the product of their prior conditional laws given $(U_j,W)$, and an index among $L$ possibilities. The product law gives prefix lengths at most $\sum_{i\in D}z_{ji}+1$ for each fixed mask, even for dependent symbols. The other costs total $o(n)$. By (2),
$$
 H(X_j\mid U_j,W)\le \mathbb E\sum_i z_{ji}g(T_{ji})+o(n).
$$
Summing the chain rule and adding $H(W)=o(n)$ bounds $\log|\mathcal C|$. Each row was tested on its own received word, as permitted by the universal coverage assumption.

**A capacity bound in each block.** We show there are nonnegative errors $e_i$ with $\sum_i\mathbb E e_i=o(n)$ such that simultaneously at every grid point
$$
 \sum_{j:T_{ji}>t} z_{ji} \le m c(t) + \sum_j b_j + e_i . \tag{3}
$$
Suppress $i,t$ in $Y=Y_{it}$. Put
$$
 I_j^*=\log\frac{P(Y\mid X_{\le j},W)}{P(Y\mid U_j,W)},\qquad
 J_j^*=\log\frac{P(Y\mid X_{ji},U_j,W)}{P(Y\mid U_j,W)} .
$$
These are realized log likelihood ratios. When $T_{ji}>t$, Bayes' rule gives $z_{ji}\le b_j+J_j^*$. Replacing $J_j^*$ by $I_j^*$ costs at most $(J_j^*-I_j^*)_+$, and including the missing rows costs at most $\sum_j(-I_j^*)_+$. Both kinds of error have expectation at most $1/\ln 2$ per term. Indeed for a finer conditioning and a coarser one, the ratio of the coarser probability of the observed outcome to the finer has expectation at most one, by summing over the finer conditional support. Integrate the resulting $2^{-v}$ tail of its log. The full sum telescopes to
$$
 \log\frac{P(Y\mid X,W)}{P(Y\mid W)}
 =m-\log\binom m{\lfloor tm\rfloor}
 +\log\frac{P(Y\mid X,W)}{P(Y\mid X)}
 +\log\frac{2^{-m}}{P(Y\mid W)}.
$$
The first term including the binomial correction is $mc(t)+O(\log(m+1))$ by the binomial type bounds. The last log has positive part of bounded expectation by the same ratio argument. The middle log has negative part of bounded expectation and mean $I(Y;W\mid X)$. For fixed $t$ these means sum over $i$ to at most $H(W)$ by conditional independence of the blocks given $X$ and subadditivity given $(X,W)$. This pays for the possible dependence of $W$ on the experiment. Summing all positive error allowances over the fixed grid proves (3).

**From (3) to a right sum.** Drop cells with $T=p$ since their weight in (2) is zero. Replace each remaining finite $T$ by its grid predecessor $v$, and $\infty$ by $v=1/2$. The finite replacements cost at most $(\Delta/p)\sum_{ji}z_{ji}$ in the upper bound since $g'\le 1/p$. Its expectation is at most $sCn\Delta/p$. The extra weight at infinity costs at most $\sum_i(\sum_j b_j+e_i)$ by (3) at $1/2$. More precisely we can charge the two errors involving $\sum b_j+e_i$ just once as follows.

In each block sort the remaining cells by decreasing $v$, and write $x_k=c(v_k)$, $x_0=0$. The first $k$ cells all have $T>v_k$. Thus their cumulative surprise is at most $m x_k+E_i$, where $E_i=\sum_j b_j+e_i$. Summation by parts against the decreasing weights $g(v_k)=f(x_k)$ gives at most
$$
 m\sum_k(x_k-x_{k-1})f(x_k)+(1-2p) E_i .
$$
Here the maximum grid weight is $g(1/2)=1-2p$. Restoring the infinite weights adds at most $2p E_i$. Empty sums cause no difficulty, and repeated endpoints pad any shorter sum to $s$. Dividing by $n$ gives the upper bound
$$
 B_s(p)+\sum_j \frac{\log\ell_j}{m}+s\delta+sC\Delta/p+o(1).
$$
Take the length limit first and then send $\delta,\Delta$ to zero. This proves Claim 1. In particular, for a fixed positive improvement over $B_s$ with fixed depth, at least one local list must have exponentially many entries in $m$ along the improving lengths.

**Message-dependent order.** With small local lists the same proof bounds the number of messages covered for every allowed corruption by $2^{n(B_s(p)+o(1))}$, even if each such message has its own row order that works for all its corruptions. Restrict to the largest class with a common order, losing a factor at most $s!$, and use the uniform law on that class in the proof. In particular a fixed rate excess forces the fraction of fully covered messages to be exponentially small.

### 2. Matching construction

Here are details to ensure the list and uniformity requirements do not change the lower bound. They use the nested inner codes of Guruswami–Rudra and the linear interpolation and pruning ideas for folded Reed–Solomon codes cited below.

Fix a positive rational target $R<B_s(p)$. By continuity take strictly increasing rational $x_k<a$ giving a sum above $R$. Put $d_k=x_k-x_{k-1}$. Choose rational $p'>p$, rational radii $\tau_k<u(x_k)$ above $p'$, positive rational outer rates $r_k$ and a common rational slack $\eta>0$ so that
$$
 r_k+\eta<1-p'/\tau_k,\qquad \sum_k d_k r_k>R .
$$
All these constants can be fixed in the machines. Decode in order $s,s-1,\ldots,1$, so when row $k$ is reached the unknown inner rate is $x_k$.

**Binary inner map.** Use $d_k m$ bits for symbol $k$, choosing $m$ below so all widths are integral. Take a random binary linear map on $x_s m$ bits into $m$ bits. For each $k$ require every radius $\lfloor m\tau_k\rfloor$ ball to contain images of at most $\ell=2^J$ inputs supported on rows $1,\ldots,k$, counting inputs. Choose fixed $J$ with $J(c(\tau_k)-x_k)>1$ for every $k$. Count bad ordered independent $J$-tuples of inputs at each center, and also all nonzero full inputs sent to zero. Their total expectation is at most
$$
 \sum_k 2^{m(1-J(c(\tau_k)-x_k))}+2^{-m(1-x_s)}<1
$$
for large $m$, since independent inputs have independent uniform images. A set of more than $2^J$ inputs contains such a tuple. Fix the output rows of the matrix one at a time by minimizing conditional expectation. Enumerate all row choices, centers and tuples. For each independent tuple the remaining output bits are still independent fair bits, so the probability is a product of binomial tails with the used distances subtracted from the radii. The kernel events are just as direct. Exact dyadic calculations take $2^{O(m)}$ time with constants depending on the fixed parameters.

**Outer codes.** Choose positive integers $F_k$ proportional to $d_k$ with common factor $M$ so $F_k=M d_k$, all sufficiently large constants. Over $q=2^b$ with $q-1\ge N\max_k F_k$ use $m=Mb$. For row $k$ put $F=F_k$, $K=\lfloor r_k FN\rfloor$. The symbols are bundles of $F$ consecutive evaluations of one polynomial $P$ of degree below $K$ at $\gamma^0,\ldots,\gamma^{FN-1}$ for a primitive field element $\gamma$. Each symbol uses $Fb=d_km$ bits. For fixed $\ell,\eta$ we need all polynomials matching lists of size $\ell$ on at least $(r_k+\eta)N$ bundles.

For completeness, choose an integer $w$ with $\ell/(w+1)<\eta/3$, and take $F$ so large that $F\ge w$ and $r_k F/(F-w+1)<r_k+\eta/3$. Let $D=\lfloor N\ell(F-w+1)/(w+1)\rfloor$. Interpolate a nonzero
$$
 A_0(X)+\sum_{h=0}^{w-1}A_{h+1}(X)V_h,\qquad \deg A_i\le D,
$$
vanishing at every length-$w$ consecutive window of every listed bundle, with $X$ the window's first evaluation point. There are more unknowns than equations. Substitution $V_h=P(\gamma^h X)$ gives degree at most $D+K$ and at least $(r_k+\eta)N(F-w+1)>D+K$ distinct roots for each match-qualified $P$. It therefore vanishes identically. If the system of resulting coefficient equations is consistent, some $A_{h+1}$ is nonzero. Divide out the common power of $X$ in these coefficients (consistency gives the same divisibility for $A_0$). In increasing degree $l$ the multiplier on the next unknown coefficient of $P$ is $\sum_h A_{h+1}(0)\gamma^{hl}$. It vanishes at most $w-1$ times since $\gamma^l$ are distinct. Thus the solution space is affine of dimension at most $w-1$. Enumerate it and filter.

The surviving count is constant. In any positive-dimensional affine subspace of solutions, the bundles constant on that subspace number at most $(K-1)/F\le r_k N$ by taking a nonzero direction. Each survivor matches at least $\eta N$ nonconstant bundles. Each prescribed value there cuts dimension by at least one. Counting incidences and inducting from a singleton gives at most $(\ell/\eta)^d$ survivors in dimension $d$. This argument also bounds ambiguity given only the matched values. No nonuniform list pruning is needed.


**Lengths and decoding.** For requested length $n'=B l$ and message length $A' l$ where $R=A'/B$, take $b=\lceil\log_2(n'+1)\rceil$, $N=\lfloor n'/m\rfloor$. Then $q$ is polynomial in $n'$ and $N\max F_k\le n'$ for large lengths. Field construction and primitive element search can use exhaustive polynomial and element tests in time polynomial in $q$. The coefficient bits number $\sum_k b\lfloor r_k F_k N\rfloor>Rn'$ eventually. Set unused bits to zero and pad the output with zeros. Both maps in the encoding are injective. Ignoring the padding leaves at most $pn'\le p'mN$ errors for large lengths. At the correct prefix, subtract the known inner contributions, enumerate the inner ball of radius $\lfloor m\tau_k\rfloor$, and project onto row $k$. The true symbol appears on at least $(1-p'/\tau_k)N$ blocks by counting errors. Outer recovery therefore continues the correct branch. There are only constantly many branches at fixed depth. Discard candidates violating the fixed coefficient bits and fill unused list slots with zeros. No comparison with a possibly noncomputable $p$ is needed.

All enumerations use polynomial time since $m=O(\log n')$ and $s,w,J$ are constants. The rational length relation lets either machine infer the lengths. Standard single-tape simulation (fixed-width symbol tracks encoded in bits with blank delimiters), copying the result back to the original input origin and halting, has polynomial overhead. Thus this gives the operational requirements at the stated lower rates. For the model on the unpadded core one can use $p'$ throughout. Conversely constant padding bits on $o(n')$ coordinates do not affect the upper bound since the adversary may leave them unchanged and the decoder knows their values.

### 3. Sharp depth asymptotics

Extend any right sum to $a$ by appending an endpoint there of value zero. Its error is the sum of interval errors
$$
 \int_l^r(f(x)-f(r))\,dx=\int_l^r (x-l)w(x)\,dx,\qquad
 w(x)=-f'(x)=\frac{p}{u(x)^2\log_2((1-u(x))/u(x))}.
$$
This holds also at $l=0$ by a limit since $f$ is continuous and decreasing. In particular $w$ is positive and continuous away from zero, integrable on $(0,a]$, and $\sqrt w$ is integrable by Cauchy–Schwarz. On a compact interval $[b,a]$ with $0<b<a$, the minimum error with $h$ intervals is asymptotic to $(\int_b^a\sqrt w)^2/(2h)$. Indeed a uniform mesh gives error $O(1/h)$, so any minimizing mesh has largest width $O(1/\sqrt h)$ by the positive minimum of $w$. On such meshes each error is uniformly $(1+o(1))(\int_l^r\sqrt w)^2/2$ by uniform continuity. Cauchy–Schwarz gives the lower bound and equal $\sqrt w$ integrals attain it asymptotically.

For the lower bound restrict a full partition to $[b,a]$ with at most $s+1$ intervals, then let $b\downarrow0$. For the upper bound use $\lfloor\lambda s\rfloor$ equal widths on $[0,b]$ and the remaining intervals up to $a$ on $[b,a]$, for fixed $0<\lambda<1$. The first error is at most $b(f(0)-f(b))/\lfloor\lambda s\rfloor$ by telescoping. Let $s\to\infty$, then $b\downarrow0$, then $\lambda\downarrow0$. This proves the limit. Finally $B(p)<a$ since $f\le1-2p$.

## Verification

The [exact checker](code/scheduled_multilevel.py) tests the entropy accounting and the finite optimization steps on small instances. Run it from the repository root with

```sh
python3 attempts/explicit-list-decodable-binary/code/scheduled_multilevel.py
```

It checks likelihood ratios with a noise-dependent auxiliary and correlated rows, the attack budget against exhaustive subsets, the staircase bound against all right sums on a rational grid and the folded-code constant list bound on a small field. The run gave 324 likelihood checks, 4,368 attacks and 91,413 staircases. Of 68,921 polynomials over the field of order 41, two survived in an affine line. These finite regressions do not prove the asymptotic statements. The arguments above are mathematical proofs submitted for review. No Lean verification or formal resolution is claimed.

## Dead ends

- I tried to let the decoder start with whichever row looks easiest. The attacks in (2) generally use different received words for different rows. A decoder choosing its order after seeing the noise can evade the particular first-row obligation used here. The chain rule also uses the same preceding rows across all noise levels. This leaves adaptive ordering open.
- Input lists of size $2^{\Theta(m)}$ consume a nonvanishing part of (3). Thus the converse leaves room for the multi-threshold improvement considered on December 8. Likewise it does not exclude searching directly by total binary cost, or taking bounded $m$ with $N\to\infty$.
- The [December 6 survey](2026-12-06-claude-opus-5-5-literature-and-advice.md), Claim 2, only gives a sufficient route via a good seed for the specified ensemble in the corresponding nonuniform length regime. An arbitrary efficiently decodable family need not be represented by those seeds. Infinitely many lengths also do not give the uniform arithmetic progression. I used neither implication.

## References

- [December 2](2026-12-02-codex-open-codes.md) gives nonuniform subcode pruning. The construction here uses the outer list bound directly. [December 3, fixed inner](2026-12-03-codex-wave-explicit-list.md) treats the combinatorial capacity of concatenation. [December 3, multiple passes](2026-12-03-codex-attack-explicit-list.md) gives a single-outer-code converse under linear-order independence and allows large local lists. Here the small-list one-row case gives the list Zyablov optimum even for dependent symbols. [December 8](2026-12-08-claude-opus-5-5-multipass-vs-bz.md) raises the multilevel combination question. The December 6 survey is linked above.
- V. Guruswami and A. Rudra, [Better binary list-decodable codes via multilevel concatenation](https://www.cs.cmu.edu/~venkatg/pubs/papers/BZ-ld.pdf), IEEE Trans. Inf. Theory, 2009, author copy, Eqs. (2)–(3), §§3–4 and concluding discussion. Their equal-width lower sums and limiting integral give the benchmark. I use their successive algorithm and conditional-expectation method.
- V. Guruswami and C. Wang, [Linear-algebraic list decoding for variants of Reed–Solomon codes](https://eccc.weizmann.ac.il/report/2012/073/download/), §2.2, and R. Goyal and V. Guruswami, [Structure theorems (and fast algorithms) for list recovery of subspace-design codes](https://arxiv.org/abs/2512.08017), §1.1, for interpolation, low-dimensional solution spaces and prior constant-list pruning results. The elementary bounds in Claim 2 suffice here.
- J. Brakensiek, Y. Chen, A. Putterman and Z. Zhang, [Bounds and limitations on codes achieving list recovery capacity](https://arxiv.org/abs/2607.19576), Theorem 1.5, concerns output sizes for an expander framework. The converse above constrains binary rate under a local input-list restriction.

For novelty I searched for “multilevel concatenation list decoding converse Blokh Zyablov”, “adaptive decoding order list decoding binary multilevel concatenated codes”, and recent explicit list recovery and binary capacity results. I found no converse in the checked sources optimizing every fixed depth for this class of certificates. The proposed contribution is the converse and its sharp depth dependence. The coding ingredients of the lower bound are established methods.
