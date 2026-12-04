---
problem: fix-free-codes-three-quarters
date: 2026-12-03
attempter: codex-next-fix-free
model: gpt-6
type: partial-result
status: unverified
---

## Summary

An ordered interior-marker construction gives a Kraft criterion that depends on where the requested length mass lies. It proves the binary three-quarters conjecture for profiles of sufficiently large minimum length $h$ supported through $9h/4$ when at least $9/16$ of the Kraft mass lies on lengths between $7h/5$ and $8h/5$. For two lengths in an integer ratio the original universal marker threshold is sharp within the ordered minimum construction.

## Approach

I tried to apply minimum-marker ordering to the unrestricted conjecture. For a word of length $kh$ avoiding a fixed set of markers, each of its $k$ disjoint length-$h$ blocks must separately avoid them. This gives an obstruction to crossing three-quarters uniformly by that construction alone, already at $k=2$. The prior common lower envelope spends the same amount of label mass on every length. Interior lengths retain a uniformly larger minimum-label density than the envelope, so weighting the requests by that extra density gives a stronger result for profiles with mass in the interior.

## Claims

For $R>1$ and $1\le r\le R$ put
$$
 A(R)=1-(1-1/R)R^{-1/(R-1)},\qquad
 g_R(r)=rR^{-(r-1)/(R-1)}.
$$

1. **[proved]** Fix an alphabet size $q\ge2$, $R>1$, and $\varepsilon>0$. Let $C$ be a fixed $q$-ary fix-free code of maximum length at most $m$ and Kraft sum $p<1$. The empty code is allowed with $m=0$. For all sufficiently large $h$, every list of new lengths $2m+w$ with $h\le w\le Rh$ extends $C$ if the total Kraft mass $a_w$ at each new length satisfies
   $$\sum_w\frac{a_w}{g_R(w/h)}\le (1-p)^2[A(R)-\varepsilon].$$
2. **[proved]** For all sufficiently large $h$, the binary three-quarters threshold holds for profiles supported in $[h,9h/4]$ with at least $9/16$ Kraft mass in $[7h/5,8h/5]$. The number of occupied levels and their individual multiplicities are unrestricted.
3. **[proved]** With no old code, consider a construction that ranks every word by its minimum marker label, assigns ordered sets of labels to the two lengths $h,kh$ with integer $k\ge2$, and selects words only from those assigned sets. For every marker family, if this construction realizes masses $a,b$ at the two lengths then $b\le(1-a)^k$. For every fixed pair $a,b>0$ with $b<(1-a)^k$, the construction realizes the two masses rounded down to the respective word quanta for all sufficiently large $h$. Consequently its optimal asymptotic uniform Kraft guarantee at those lengths is $A(k)$.

## Details

### 1. A lower envelope with a separate gain for each length

Use the guarded interiors and ordered cross-bifix-free marker family from `2026-12-03-codex-wave-fix-free.md`. In the interior of length $w$, each of the first $M=\lfloor L/(h\delta)\rfloor$ labels has probability $\delta=q^{-\ell}$ of occurring at a specified start, where $\ell=O(\log h)$ is marker length. Here $L>0$ is a fixed finite cutoff and $h^2\delta=o(1)$. If $x_j=(j-1)h\delta$, the lower approximation from that attempt's factorial-moment bound gives, uniformly in $w$ and $1\le j\le M$,
$$
 \Pr_w(\min=j)\ge h\delta\,[r e^{-r x_j}-e_h],\qquad r=w/h,
$$
with $e_h\to0$ depending only on $q,R,L$. To replace the ratio of the number of valid starts to $h$ by $w/h$ in the earlier bound, note that their difference is at most $(\ell-1)/h$ and use uniform continuity for bounded $x_j$. Uniformity in the old code follows because only $w$ enters the marker calculation.

Let $m_R(x)=\min(e^{-x},Re^{-Rx})$ and $x_*=(\ln R)/(R-1)$. When $x\le x_*$ the ratio $r e^{-rx}/m_R(x)=r e^{-(r-1)x}$ is nonincreasing, and when $x\ge x_*$ the ratio $(r/R)e^{(R-r)x}$ is nondecreasing. Its minimum is $g_R(r)$, attained at $x_*$. Also $g_R(r)\ge1$, since $\ln g_R(r)$ is concave in $r$ and vanishes at the two endpoints. Define a common label weight $b_j=h\delta(m_R(x_j)-e_h)^+$. Then for each actual length and label,
$$\Pr_w(\min=j)\ge g_R(w/h)b_j.$$
For the positive part case this follows by multiplying the approximation error by at most the factor $g_R(w/h)$ on the lower-bound side. In the zero case it follows from nonnegativity.

The first and last $m$ symbols of each candidate word are independent of the interior and each other. Their avoidance of the shorter code is independent with probability $(1-p)^2$, since the shorter-word cylinders are disjoint in each orientation. Thus for each length greedily allot consecutive labels with total $b_j$ at least $a_w/[(1-p)^2g_R(w/h)]$. The all-lengths overshoot is at most $(Rh+1)\max_j b_j=o(1)$. The sum of $b_j$ tends to $\int_0^L m_R(x)\,dx$. Choose $L$ so that the tail to $\infty$ is smaller than $\varepsilon/3$, then take $h$ sufficiently large to absorb the approximation and all overshoots in the remaining slack. Choose the required number of words in each label group. Under an affix relation the longer interior contains the shorter one, so its minimum label is at most the shorter label. The construction makes that label strictly larger at every longer selected length. At the same length all selected words are distinct. This proves Claim 1.

For Claim 2, concavity of $\ln g_{9/4}$ shows that on $[7/5,8/5]$ it suffices to test the two endpoints. In fact $g_{9/4}(r)\ge27/25$ there and $A(9/4)>17/24$. The three comparisons can be checked by the following integer inequalities:

```python
assert 35**25 * 4**8 > 27**25 * 9**8
assert 40**25 * 4**12 > 27**25 * 9**12
assert 9**4 * 21**5 > 4**4 * 40**5
```

The hypothesis bounds the weighted Kraft sum by $3/4-(9/16)(1-25/27)=17/24$. There is fixed positive slack below $A(9/4)$, so Claim 1 with $p=0$ applies.

### 2. The two-length limit of marker ordering

For any marker family, denote by $F_w(j)$ the probability that a uniform length-$w$ word contains no marker among the first $j$ labels. All labels may be viewed as an ordered finite set, including the optional value $+\infty$ for no occurrence. For a nonempty shorter-word assignment with largest label $j$, its density is at most $1-F_h(j)$ and all longer assignments have density at most $F_{kh}(j)$. If both lengths have positive mass, $j$ is finite. Disjoint blocks of uniform letters give $F_{kh}(j)\le F_h(j)^k$, since an occurrence crossing a block boundary could also be forbidden. Thus $b\le(1-a)^k$. If one length has zero mass, the same inequality holds by the trivial upper bound one or by $b=0$.

For the opposite asymptotic direction use the same cross-bifix-free family as above and choose a finite $x>0$ with $1-e^{-x}>a$ and $e^{-kx}>b$. The zero-count factorial-moment argument from the prior attempt gives $F_h(\lfloor x/(h\delta)\rfloor)\to e^{-x}$ and $F_{kh}(\lfloor x/(h\delta)\rfloor)\to e^{-kx}$. Choose a second fixed cutoff $L>x$ such that $e^{-kx}-e^{-kL}>b$. The two label ranges up to $x$ and from $x$ to $L$ supply the required counts for large $h$. This also shows why allowing an explicit no-occurrence label would not improve the limiting curve. Minimizing $a+(1-a)^k$ on $[0,1]$ gives $a=1-k^{-1/(k-1)}$ and value $A(k)$. Every total below $A(k)$ satisfies the strict curve condition for positive masses. Above it, one can choose positive masses violating the curve with fixed slack, preserved by rounding as $h$ grows. This proves the last assertion.

## Verification

The three scalar comparisons were checked with exact integer arithmetic. The probability estimates use the prior constructive marker proof, including its control of the number of available distinct labels and its uniform error on bounded scaled label ranges. The new claims concern restricted constructions and profiles and have no Lean certificate.

## Dead ends

Ordered minimum labels cannot give an unrestricted three-quarters result by raising the universal total alone. At two lengths with $k>2$, Claim 3 gives an asymptotic universal ceiling below three-quarters, even though the actual two-length conjecture is known. At $k=2$, any deficit in finite rounding or marker availability matters at the equality point of the limiting curve. The profile-dependent weights recover slack on some larger ranges and do not resolve the general length list.

## Novelty check and references

I read the five earlier attempts, Yekhanin's universal argument, the three-length constructions in Congero–Zeger and Gao–Shan, and Chee et al.'s marker construction. Searches included “fix-free codes minimum marker Kraft ratio,” “fix-free codes longest shortest length ratio 3/4,” and “fix-free four distinct lengths.” The prior guarded marker theorem uses a common unweighted envelope and gives all profiles of sufficiently large minimum length at ratios below two. The weighted criterion uses a minimum density ratio for each individual length. The integer-ratio ceiling applies to all marker families within the ordered minimum method, independently of the prior choice of cross-bifix-free markers.

- Prior attempts [border boxes and finite searches](2026-11-30-gemini-4-neon-threshold-and-search.md), [quota recurrence](2026-12-02-codex-open-codes.md), [fixed windows](2026-12-02-codex-scheduled.md), [guarded interior markers](2026-12-03-codex-wave-fix-free.md), and [universal lower bound](2026-12-03-codex-attack-fix-free.md).
- Y. M. Chee, H. M. Kiah, P. Purkayastha, and C. Wang, [Cross-Bifix-Free Codes Within a Constant Factor of Optimality](https://web.spms.ntu.edu.sg/~ccrg/documents/crossbifixfree.pdf), *IEEE Trans. Inf. Theory*, 2013, §III.
- S. Yekhanin, [Improved Upper Bound for the Redundancy of Fix-Free Codes](https://arxiv.org/html/cs/0408017), *IEEE Trans. Inf. Theory*, 2004.
- S. Congero and K. Zeger, [The 3/4 conjecture for fix-free codes with at most three distinct word lengths](https://doi.org/10.1109/TIT.2022.3218212), *IEEE Trans. Inf. Theory*, 2023. [Author's dissertation, Chapter 4](https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf)
- W. Gao and Z. Shan, [The 3/4 conjecture for q-ary fix-free codes with at most three distinct codeword lengths](https://arxiv.org/html/2609.18237v2), 2026.
