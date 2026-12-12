---
problem: coded-caching-exact-tradeoff
date: 2026-12-11
attempter: codex-three-next
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For arbitrary placement I derive peak-rate converses indexed by partitions
of the library. A strict gain over MAN at $t=2$ requires quantitative
conditional dependence across **every qualifying partition**. In particular,
MAN is optimal for all $K\ge3$ at $M=2N/K$ if there is a common partition
into at least $K-2$ equal groups which remain independent given each
individual cache. Inside groups, joint nonlinear placement is allowed.
With at least $K$ such groups the entire MAN polygon is optimal within
this class. Conditional dependence among individual files then costs
extra rate.

## Approach

I tried to eliminate the unfavorable cache entropy profile of
[December 7](2026-12-07-claude-opus-5-5-t2-corner-6-6.md).
Use the sliding demands of Yu, Maddah-Ali and Avestimehr (YMA),
Appendix F, with columns made of whole groups. A single repeated file
can still be chosen separately for each row. Its decoding cost sees the
individual files, whereas the telescope sees only groups. These two
scales give different entropy corrections.

## Claims

Use $N\ge K\ge2$ independent uniform files, normalize all entropies by file
size, and let $Z_u$ be the deterministic caches. Let $m$ be the average
cache entropy in file units and $R$ the normalized logarithm of the largest
broadcast alphabet. Fix a partition $\mathcal P$ of $[N]$ into $P$ groups
of $g$ files each. For any partition $\mathcal A$ define
$$
 D(\mathcal A)=\frac1K\sum_u
 \left[\sum_{A\in\mathcal A}H(W_A\mid Z_u)-H(W_{[N]}\mid Z_u)\right].
$$
Write $\sigma=D(\text{singletons})$, $D=D(\mathcal P)$.
Both are nonnegative and $D\le\sigma$ by subadditivity.

1. **[proved]** Fix $1\le n\le K$, $L=K-n$, $T=n(n+1)/2$.
   Choose any positive integer $q$ with $b=P-qL\ge1$. Put
   $a=qg$ and $\lambda=(Kb+q\binom L2)/(Tq)$. Then
   $$
   R \ge \frac{2K-n+1}{n+1}
     -\frac{K(K+1)}{n(n+1)}\frac{m}{N}
     +\frac{\sigma-\lambda D}{N}+\Gamma. \tag{1}
   $$
   To define $\Gamma\ge0$, sample $B$ as the union of $b$ uniform
   distinct groups, and independently sample a uniform order
   $u_1,\ldots,u_K$ of the users. Set
   $c_i(f)=\sum_{k=1}^i H(W_f\mid Z_{u_k})$. Then
   $$
   \Gamma=\frac1T\sum_{i=1}^n
   \mathbb E\left[\max_{f\in B}c_i(f)-
   \frac1{|B|}\sum_{f\in B}c_i(f)\right].
   $$
2. **[proved]** If the groups are conditionally independent given each
   cache, $D=0$. With $P\ge K-t$ and $1\le t<K$, MAN is optimal at
   $M=tN/K$ within this class. If $P\ge K$, its entire piecewise linear
   curve is optimal within the class, even allowing arbitrary coding
   across files in delivery.
3. **[proved]** With exact finite cache budget $M=tN/K$ and $P\ge K-t$,
   exact MAN load in this class forces $\sigma=0$, full cache entropy at
   every user and $\Gamma=0$ for $n=t+1,q=1$. Each cache fiber is
   Cartesian across individual files. If $b\ge2$, for each user the
   marginal information about each file is exactly $t/K$ file units.

## Details

### Sliding demands with an adaptive repeated request

Fix the user order and an ordered partition into $B,S_1,\dots,S_L$,
where each $S_j$ comprises $q$ groups with its $a$ files indexed by $r$.
Use position numbers for users. For row $i=1,\dots,n$, select
$f_i\in B$ maximizing $c_i$. In demand $(i,r)$, user $i+j$ requests
file $r$ of $S_j$ for $1\le j\le L$. All others request $f_i$.
Write $X_{i,r}$ for that broadcast, and $Y_k$ for the tuple of all
broadcasts in rows $i\ge k$. Put $A_j=B\cup\bigcup_{\ell\le j}S_\ell$.

For each $k\le i$ decoding and conditioning give
$$
 R\ge H(X_{i,r}\mid Z_k)
 \ge H(W_{f_i}\mid Z_k)+H(X_{i,r}\mid Z_k,W_B).
$$
The second inequality expands the decoded file before conditioning on
the rest of $B$. Sum over $k,i,r$, then use subadditivity for fixed $k$:
$$
 TaR\ge a\sum_{i=1}^n c_i(f_i)
 +\sum_{k=1}^n [H(Z_k,Y_k\mid W_B)-H(Z_k\mid W_B)]. \tag{2}
$$
The choice depends on the code and the order, never on a cache realization.

User $k+j$ recovers $W_{S_j}$ from $Z_{k+j},Y_k$ using row $k$.
Independence from $W_{A_{j-1}}$ and decoding yield
$$
 H(Z_{k+j},Y_k\mid W_{A_{j-1}})
 =a+H(Z_{k+j},Y_k\mid W_{A_j}).
$$
Change the user from $k+j-1$ to $k+j$ at stage $j$ and telescope.
The terminal joint entropy conditioned on the library is zero. Thus
$$
 H(Z_k,Y_k\mid W_B)=aL+
 \sum_{j=1}^L \left[
 H(Z_{k+j-1}\mid Y_k,W_{A_{j-1}})
 -H(Z_{k+j}\mid Y_k,W_{A_{j-1}})\right].
$$
For fixed $j$, the positive term at $k+1$ dominates the magnitude of the
negative term at $k$ since $Y_{k+1}$ is a subtuple of $Y_k$. Drop the
first positive term and remove $Y_n$ from the last negative term's
conditioning. The sum of the joint entropies in (2) is therefore
at least $naL-\sum_{j=1}^L H(Z_{n+j}\mid W_{A_{j-1}})$.

### Averaging and the two entropy corrections

Permute groups uniformly to make the ordered partition and average
independently over user order. For $s$ uniform groups with union $A$,
write $z_s=\mathbb E H(Z_u\mid W_A)$ for an independent uniform user.
Independence of groups and conditional subadditivity give
$$
 I(Z_u;W_A)\ge\sum_{G\in\mathcal P:G\subseteq A}I(Z_u;W_G),\qquad
 z_s\le (1-s/P)m+(s/P)D .
$$
Indeed $\mathbb E_u\sum_G I(Z_u;W_G)=m-D$ by determinism. The same
identity for single files makes the first term of (2), divided by $Ta$
and averaged, exactly $1-m/N+\sigma/N+\Gamma$, since a random file of
$B$ is uniform in the library. Hence
$$
 R\ge 1-\frac mN+\frac{\sigma}N+\Gamma+
 \frac{naL-nz_b-\sum_{j=0}^{L-1}z_{b+jq}}{Ta}. \tag{3}
$$
The sum of the $K$ group counts used as subscripts is
$Kb+q\binom L2$. Their complementary counts sum to
$q(nL+\binom{L+1}2)$. Substitution gives (1), including $L=0$,
where one can omit the negative correction involving $D$ by using $z_P=0$.

### Attainment and equality

The affine part of (1) joins MAN points $n-1,n$. Use $n=t+1,q=1$
for a corner, or every $n=1,\ldots,K$ for the whole curve. Under
conditional independence, drop the nonnegative terms and use $m\le M$.
In the frozen definition apply the same argument at $M+\epsilon,R+\epsilon$
then let $\epsilon$ decrease to zero. MAN placement stores raw bits, so
the groups remain independent given each cache, for every partition.
The standard subset-indexed MAN delivery works for all demands. Independent
concatenations approximate every memory-sharing point, preserving the
conditional independence for the same partition.

With exact budgets, strict negativity of the memory slope forces
$m=M$ and hence every $H(Z_u)=M$. Nonnegative $\sigma,\Gamma$ must
both vanish. Zero conditional total correlation means conditional
independence for every realized cache value. Since the library is uniform,
the conditional support is exactly that cache fiber and must be a
Cartesian product. The $i=1$ term in $\Gamma$ forces equal conditional
entropies for files co-occurring in $B$ at each user. When $b\ge2$
any pair co-occurs with positive probability. The sum of the marginal
informations is $M$ at that user, proving Claim 3.

For example, partition eight files into four pairs for six users.
Taking $n=3,q=1$ gives $\lambda=3/2$. At $M=8/3$ we obtain
$R\ge4/3+(\sigma-3D/2)/8+\Gamma$. This strengthens the unrestricted
corner bound for placements with $\sigma>3D/2$ even before using $\Gamma$.
For $K=7,N=10$ five pairs suffice to prove $5/3$ within the class.

## Verification

Run [check_grouped_converse.py](code/check_grouped_converse.py) with
Python 3. It checks both endpoints of all the affine pieces for
$2\le K\le64$ using fractions, and 96 one-bit binary linear examples
with seed 20261211, including cross-group parity checks. The broadcast
sends a basis of the requested vectors modulo combinations known to
every user. These are sanity checks. The analytic argument has not
been formalized or independently refereed.

## Dead ends

For general coded caches, $D$ can equal $\sigma$. A cache containing
just the XOR of every file gives this behavior for every nontrivial
partition and $\Gamma=0$. This tests the correction without giving a
scheme better than MAN. At $K=7,n=3$, $\lambda>1$ for every admissible
$b,q$, so nonnegativity alone cannot settle the unrestricted corner.
A necessary condition for a gain $\eta$ with exact budgets is
$\lambda D\ge \sigma+N(\eta+\Gamma)$ for every admissible partition
when the chosen line meets MAN. The unrestricted question remains open.

## References

The argument adapts [Yu, Maddah-Ali and Avestimehr, Appendix F,
(89)–(105)](https://arxiv.org/pdf/1702.04563), keeping the repeated-file
cost separate from the group entropies. At $g=1$ with the adaptive gain
dropped, (3) recovers the sliding demand argument of Lemma 5. See also
[Maddah-Ali and Niesen](https://arxiv.org/abs/1209.5807) for attainment and
[Yu et al.](https://arxiv.org/abs/1609.07817) for uncoded placement.
Earlier attempts used here are 2026-12-02-codex-open-codes.md,
2026-12-03-codex-attack-caching.md, 2026-12-07-claude-opus-5-5-t2-corner-6-6.md
and 2026-12-11-codex-three.md.

**Novelty check.** I searched for intra-file and file-separable placement,
grouped sublibrary converses, inter-file coding and conditional total
correlation in coded caching. The earlier first-corner proof controls
coalitions. Here only single caches enter. The common partition can permit
arbitrary within-group coding even at later corners. I did not find the
two dependence corrections or adaptive request term in the sources checked.
No exhaustive priority claim is made.
