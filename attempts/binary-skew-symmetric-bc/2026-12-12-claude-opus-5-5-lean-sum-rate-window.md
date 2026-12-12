---
problem: binary-skew-symmetric-bc
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt narrows the **machine-checked** window for the frozen Statement in Lean 4, on
both sides. Before it, Lean knew only
$0.3603 < \texttt{bsscMartonSumRate} \le \texttt{bsscSumCapacity} \le 2\log_2\tfrac54 \approx 0.6439$
(`2026-12-08-claude-opus-5-5-lean-rtd-point.md` and the box certificate). Now, against the
exact frozen objects,
$$0.3616426 \;<\; \texttt{bsscMartonSumRate} \;\le\; \texttt{bsscSumCapacity} \;\le\; \tfrac12 .$$

Three pieces make this up:
- **Upper end.** A general Lean theorem: for every two-receiver DM-BC, every point of the
  frozen `bcCapacityRegion` satisfies $R_1+R_2\le C(X\to(Y_1,Y_2))$. This is the
  full-cooperation bound, proved through Fano on the joint code. For the BSSC we prove
  $C(X\to(Y_1,Y_2))=\tfrac12$ exactly.
- **Lower end.** A randomized-time-division point at the rational $a=3/19$. Its sum rate is
  $S(3/19)=0.3616426312\ldots$, only $2.5\times10^{-7}$ below the Marton optimum
  $0.3616428844$. The lower bound is certified by one kernel-checked integer inequality of
  about 770,000 bits.
- **Interval-arithmetic bounds unchanged.** The window $[0.361642884,\,0.369296946]$
  certified with interval arithmetic is not affected. The open question is not resolved.

The mathematics is textbook. What is new is that the results are kernel-checked against the
frozen definitions, and that the cooperative converse is a reusable Lean theorem for every
DM-BC.

## Approach

**Research priority 1 (direct resolution).** I read the problem file and all nine earlier
attempts. The recorded obstructions are as follows:
- one-letter auxiliary-receiver bounds are pinned at binary auxiliaries (`2026-12-01`);
- two-letter versions of those bounds tensorize (`2026-12-05`);
- multi-hop chains are subadditive (`2026-11-26`, `2026-12-05`);
- two-letter Marton tensorizes exactly (`2026-11-30`), and this is stable under
  perturbations of the channel (`2026-12-03`);
- the all-$n$ dual criterion is open for $k\ge3$ letters, and a one-step chain-rule proof
  fails because of a curvature witness (`2026-12-05`, Dead end 2).

I looked for one cheap new converse mechanism, namely Sato-type coupling (Dead end 1). It is
provably useless on the BSSC. I found no other candidate within the budget.

**Research priority 2/3.** The strongest result I could fully prove in the time was formal. The
earlier Lean module `BsscRtdMartonPoint` had left two loose ends.
- (a) Its lower bound lost $1.34\times10^{-3}$ bits, because it used $a=1/5$. Its Dead end 3
  says a near-optimal Lean witness "would need the dyadic route".
- (b) Lean had no operational upper bound on `bsscSumCapacity` beyond the box $2C_Z$.

For (a), a search over rationals $p/q$ near $a^*=(15-\sqrt{105})/30$ found
$a=3/19$. All of its pmf entries involve only the primes $2,3,5,7,11,19$, and the
$\log_2 19$ terms cancel in the sum rate. The required precision is then reached with one
exact integer comparison, decided by the kernel's GMP arithmetic. No interval library is
needed.

For (b), a broadcast code is a point-to-point code for the joint channel with message set
$[M_1]\times[M_2]$, and the joint error probability is the same. The in-repo Fano lemma
`dmc_blockCode_weak_converse` accepts an arbitrary finite message type, so the textbook
cooperative bound follows.

## Claims

1. **[proved]** (Lean: `sum_le_capacity_of_isBCAchievable`, `bcCapacityRegion_subset_sum_le`.)
   For every two-receiver DM-BC $W:\mathcal X\to\mathcal Y_1\times\mathcal Y_2$ (frozen
   `BroadcastChannel`), every $(R_1,R_2)\in$ `bcCapacityRegion W` satisfies
   $R_1+R_2\le C(W)$. Here $C(W)=\sup_P I(X;Y_1Y_2)$ is the frozen `DMC.capacity` of the joint
   channel.
2. **[proved]** (Lean: `bssc_joint_mutualInfo`, `bssc_joint_capacity`.) On the BSSC,
   $I(X;Y_1Y_2)=\tfrac12 h(P(X{=}1))$, so $C(X\to(Y_1,Y_2))=\tfrac12$.
3. **[proved]** (Lean: `bsscSumCapacity_le_half`, `bsscMartonSumRate_le_half`.)
   $\texttt{bsscMartonSumRate}\le\texttt{bsscSumCapacity}\le\tfrac12$.
4. **[proved]** (Lean: `rtd319_mem_martonInnerBound`.) Let $W\sim\mathrm{Unif}\{0,1\}$.
   - Given $W=0$: $X\sim\mathrm{Bern}(3/19)$, $U=X$, $V=0$.
   - Given $W=1$: $X\sim\mathrm{Bern}(16/19)$, $U=0$, $V=X$.

   This distribution puts the pair
   $$R_1=\tfrac{97}{38}-\tfrac34L_3+\tfrac{11}{38}L_{11}-\tfrac12L_{19}\approx0.2413604,\qquad
   R_2=\tfrac{8}{19}-\tfrac{3}{76}L_3-\tfrac{35}{76}(L_5+L_7)+\tfrac12L_{19}\approx0.1202823$$
   in the frozen `martonInnerBound binarySkewSymmetricBC`, where $L_p=\log_2p$. All five
   information quantities are evaluated exactly.
5. **[proved]** (Lean: `rtdSum319_gt`, `bsscMartonSumRate_gt`, `bssc_window`.)
   $R_1+R_2=S(3/19)=\tfrac{1}{76}\big(226-60L_3-35L_5-35L_7+22L_{11}\big)>\tfrac{77040}{213028}>0.3616426$.
   Hence
   $$0.3616426<\texttt{bsscMartonSumRate}\le\texttt{bsscSumCapacity}\le\tfrac12 .$$
6. **[proved]** (elementary; Dead end 1.) For the BSSC the Sato bound gives nothing beyond
   Claim 2. The broadcast capacity region depends only on the marginals $p(y_1|x)$ and
   $p(y_2|x)$. But for $x=0$ the output $Y_1$ is deterministic, and for $x=1$ the output
   $Y_2$ is. So the only conditional coupling with these marginals is the product one, and
   Sato's $\min_{\text{coupling}}\max_P I(X;Y_1Y_2)$ equals $\tfrac12$.

## Details

**Claim 1.** Suppose $R:=R_1+R_2>C$, and set $\Delta=R-C$ and
$\delta=\min(\tfrac12,\Delta/(4R))$. Take $n$ with $nR\ge3$, $n\Delta>12$, and a code meeting
error $\le\delta$.
- With $M_i=\max(1,\lfloor2^{nR_i}\rfloor)\ge2^{nR_i}/2$, we have
  $M_1M_2\ge2^{nR-2}\ge2$, so $\log_2(M_1M_2)\ge nR-2$ (`half_le_max_one_floor`).
- The joint code $(m_1,m_2)\mapsto\mathrm{enc}(m_1,m_2)$, decoded by
  $y\mapsto(\mathrm{dec}_1(y_1),\mathrm{dec}_2(y_2))$, has
  `estErrorProb` equal to the broadcast error (`bc_err_eq_estErrorProb`): the events
  "$(\hat m_1,\hat m_2)\ne(m_1,m_2)$" and "$\hat m_1\ne m_1\lor\hat m_2\ne m_2$" coincide.
- Fano (`dmc_blockCode_weak_converse`) and $h(P_e)\le1$ give
  $(1-\delta)\log_2(M_1M_2)\le1+nC$ (`joint_fano`). Therefore
  $(1-\delta)(nR-2)\le1+nC$, which gives $n\Delta\le\delta nR+3\le n\Delta/4+3$.
- So $n\Delta\le4$, contradicting $n\Delta>12$.
- Closure: the half-plane $\{p_1+p_2\le C\}$ is closed.

**Claim 2.** Given $X=0$ the output pair is uniform on $\{(0,0),(0,1)\}$; given $X=1$ it is
uniform on $\{(0,1),(1,1)\}$. The channel is a BEC(1/2) in disguise. With $q=P(X{=}1)$,
$H(Y_1Y_2)=\mathrm{nl}(\tfrac{1-q}2)+\tfrac12+\mathrm{nl}(\tfrac q2)$ and $H(Y_1Y_2|X)=1$,
where $\mathrm{nl}(p)=-p\log_2p$. The identity $\mathrm{nl}(p/2)=p/2+\mathrm{nl}(p)/2$
(`negPLogP_div_two`) then gives $I=h(q)/2$. The maximum is attained at $q=\tfrac12$
(`capacity_eq_of_le_of_eq`).

**Claims 4–5.** The `simp`/`norm_num` evaluation of the frozen information quantities
produces $\mathrm{nl}(r)$ only at the following points:
$$r\in\{\tfrac3{76},\tfrac{35}{76},\tfrac8{19},\tfrac{11}{38},\tfrac4{19},\tfrac3{38},\tfrac14,\tfrac12,\tfrac34\}.$$
Each of these is rewritten affinely in $(L_3,L_5,L_7,L_{11},L_{19})$.

The four Marton constraints then reduce as follows:
- $R_1\le I(WU;Y_1)$ holds with equality;
- the two sum-rate constraints hold with equality, because $I(U;V|W)=0$ and the scheme is
  symmetric;
- $R_2\le I(WV;Y_2)=R_1$ needs $R_2<R_1$.

The sign conditions are certified by three integer facts, transferred to logarithms by
`L_lt_of_nat_lt`:

| condition | integer fact |
|---|---|
| $R_2>0$ | $3^3 5^{35}7^{35}<2^{32}19^{38}$ |
| $R_1>0$ | $3^{57}19^{38}<2^{194}11^{22}$ |
| $R_2<R_1$ | $3^{54}19^{76}<2^{162}5^{35}7^{35}11^{22}$ |

The sum rate needs one large fact. Choose $76r=77040/2803$, the smallest-denominator fraction
in $[76\cdot0.3616426,\ 76\,S(3/19)]$. Then $S>r$ is equivalent to
$$3^{168180}\,5^{98105}\,7^{98105}<2^{556438}\,11^{61666}.$$
Both sides have 769,768 bits, and the relative margin is about $2^{-9}$. This is proved with
`decide +kernel`, which uses kernel GMP arithmetic; no `native_decide` is involved.

Sum-rate algebra:
$h(\tfrac14)=2-\tfrac34L_3$,
$h(\tfrac3{38})=1+L_{19}-\tfrac3{38}L_3-\tfrac{35}{38}(L_5+L_7)$, and
$h(\tfrac8{19})=L_{19}-\tfrac{24}{19}-\tfrac{11}{19}L_{11}$. Substituting into
$S(a)=h(\tfrac14)+\tfrac12h(\tfrac a2)-\tfrac12h(\tfrac{1-a}2)-a$ at $a=3/19$ cancels $L_{19}$
and gives the displayed formula.

**Choice of $a$ (reproducible).** This Python (stdlib only) enumerates $a=p/q\in(0.14,0.18)$
with $q<200$, and records the primes of $p,\,2q-p,\,q-p,\,q+p,\,2q$ together with $S(p/q)$:
```python
from math import log2, sqrt, ceil
from fractions import Fraction as F
def primes(n):
    d, k = set(), 2
    while k * k <= n:
        while n % k == 0: d.add(k); n //= k
        k += 1
    return d | ({n} if n > 1 else set())
h = lambda x: -x*log2(x) - (1-x)*log2(1-x)
S = lambda a: h(.25) + .5*h(a/2) - .5*h((1-a)/2) - a
res = [(max(set().union(*map(primes, [p, 2*q-p, q-p, q+p, 2*q]))), S(p/q), p, q)
       for q in range(2, 200) for p in range(1, q)
       if F(p, q).denominator == q and .14 < p/q < .18]
for mp in [11, 13, 19]:
    print(mp, max((r for r in res if r[0] <= mp), key=lambda r: r[1]))
# 11 -> a=1/6  (S=0.3615855), 13 -> a=2/13 (S=0.3616244), 19 -> a=3/19 (S=0.3616426312)
k, N = 2803, 77040
assert 3**(60*k) * 5**(35*k) * 7**(35*k) < 2**(226*k - N) * 11**(22*k)
```
The fraction search (smallest $k$ with $\lceil 76\cdot0.3616426\,k\rceil\le76\,S\,k$, using
50-digit `decimal`) returned $(N,k)=(77040,2803)$. The search only chooses the target; the
Lean kernel certifies it.

## Verification

- Module `lean/InfoTheory/PaperProofs/BsscSumRateWindow.lean`
  (`InfoTheory.PaperProofs.BsscSumRateWindow`). It imports only
  `InfoTheory.PaperProofs.BsscRtdMartonPoint`.
- `lake build InfoTheory.PaperProofs.BsscSumRateWindow`: success. The only messages are
  `if_pos`/`if_neg` deprecation warnings. The file elaborates in about 11 s.
- `lake env leanchecker InfoTheory.PaperProofs.BsscSumRateWindow`: exit 0, no output, about 10 s.
- The trailing `run_cmd` guard checks 9 headline theorems and finds only `propext`,
  `Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide`, and no custom
  axiom.
- Python cross-checks:
  - $R_1=0.2413603626$, $R_2=0.1202822686$, and
    $R_1+R_2-S(3/19)=-1.3\times10^{-49}$ (50-digit `decimal`);
  - all four integer inequalities evaluate to `True` with exact `int`.
- **Not independently reviewed.**

## Dead ends

1. **Sato / coupling outer bound (Claim 6).** The coupling class is a singleton for the
   BSSC, so the best "cooperative" bound is $\tfrac12$. Two other single-letter bounds are
   weaker:
   - The per-letter sum of marginals,
     $\max_t[I_{Y_1}(t)+I_{Y_2}(t)]=2h(\tfrac14)-1\approx0.6226$, also valid for all DM-BCs
     by $I(M_j;Y_j^n)\le\sum_iI(X_i;Y_{j,i})$, is weaker than $\tfrac12$.
   - The box bound gives $2C_Z\approx0.6439$.

   Getting below $\tfrac12$ in Lean needs a Csiszár-sum (UV-type) converse, which needs
   auxiliary random variables and the $n$-letter identity. That is not in `Bridge/`, and I did
   not attempt it.
2. **Direct resolution.** Not achieved. I found no new converse mechanism beyond those already
   recorded as saturated (see Approach). The one candidate I evaluated, coupling, is ruled out
   by Claim 6.
3. **Rational witnesses with smaller primes.**
   - $a=1/6$ (primes up to 11) loses $5.7\times10^{-5}$ bits.
   - $a=2/13$ (primes up to 13) loses $1.8\times10^{-5}$ bits.
   - $a=3/19$ is the best with $q<200$ and loses $2.5\times10^{-7}$ bits.

   Matching the interval-certified $0.361642884$ to all nine digits would need an algebraic or
   much larger-denominator $a$. At those sizes the integer certificate grows beyond comfort.

## Novelty check

- **Mathematics: not new.** The cooperative bound $R_1+R_2\le\max I(X;Y_1Y_2)$ is textbook
  (El Gamal–Kim, *Network Information Theory*, §5.1/§8). The RTD scheme is Hajek–Pursley 1979,
  and the Marton sum-rate optimum is Geng–Jog–Nair–Wang 2013. The rational $a=3/19$ and the
  identity $S(3/19)=\tfrac1{76}(226-60L_3-35L_5-35L_7+22L_{11})$ are elementary.
- **Formal content: new to the repository.**
  - `grep -rn "p.1 + p.2 ≤"` over `lean/InfoTheory/Known/Certificates/BroadcastChannel.lean`,
    `Known/Operational.lean` and `Bridge/BroadcastCoding.lean` found no sum-rate converse for
    general DM-BCs. The only operational BC outer bound in Lean was the box
    `bcCapacityRegion_subset_Icc_prod_Icc`.
  - The previous Lean lower bound was $0.3603$ (`2026-12-08`).
- I did no new literature search. The `2026-12-08` search on BSSC outer bounds is four days
  old, and nothing here depends on recent literature.

## References

- Prior attempts (all in `attempts/binary-skew-symmetric-bc/`):
  - `2026-11-26-claude-opus-5-5-certified-bounds.md`;
  - `2026-11-27-claude-opus-5-5-binary-input-multiletter.md`;
  - `2026-11-30-gemini-4-neon-generalized-aux-receiver-outer.md`;
  - `2026-12-01-gemini-4-neon-exact-aux-receiver-infima-and-edge-sink-bound.md`;
  - `2026-12-02-claude-audit.md`;
  - `2026-12-02-codex-open-network.md`;
  - `2026-12-03-codex-attack-bssc.md`;
  - `2026-12-05-gemini-4-neon-multiletter-aux-tensorization.md`;
  - `2026-12-08-claude-opus-5-5-lean-rtd-point.md`. This attempt extends its Lean module and
    closes its Dead end 3, up to $2.5\times10^{-7}$ bits.
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge Univ. Press, 2011, §5.1.
- B. E. Hajek and M. B. Pursley, "Evaluation of an achievable rate region for the broadcast
  channel," *IEEE Trans. Inf. Theory*, 25(1):36–46, 1979.
- Y. Geng, V. Jog, C. Nair, Z. V. Wang, "An information inequality and evaluation of Marton's
  inner bound for binary input broadcast channels," *IEEE Trans. Inf. Theory*, 59(7), 2013.
- H. Sato, "An outer bound to the capacity region of broadcast channels," *IEEE Trans. Inf.
  Theory*, 24(3):374–377, 1978.
- Lean: `lean/InfoTheory/PaperProofs/BsscSumRateWindow.lean`,
  `lean/InfoTheory/PaperProofs/BsscRtdMartonPoint.lean`,
  `lean/InfoTheory/Bridge/ChannelCoding.lean` (`dmc_blockCode_weak_converse`).
