---
problem: fix-free-codes-three-quarters
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The exact three-quarters Kraft threshold holds for four distinct lengths over any fixed alphabet when the shortest length is sufficiently large and the last two Kraft contributions are bounded below by positive constants. The lengths can have arbitrary gaps, and the first three contributions can sum to exactly one half. When the two longest proper end blocks overlap, using their shared letter to bias the penultimate layer's seeds gives enough extra availability to cover the finite-length error in the earlier independent-seed construction.

## Approach

I tried to realize the full conjecture by choosing layer densities in the random shortest-first construction of [the December 4 attempt](2026-12-04-codex-scheduled.md). Its availability estimate leaves no guaranteed slack at a preceding Kraft sum of one half. I modify the two penultimate-layer seeds seen by a longest word so that their marginal probabilities are unchanged and their covariance is positive. This raises the probability that both seeds are zero, which is the joint event needed whenever both penultimate candidates are eligible. The construction refers only to two specified positions within each penultimate word.

## Claims

Use an alphabet of size $q\ge2$. Let $\ell_1<\cdots<\ell_s$ be the occupied lengths, with $s\ge2$ and $h=\ell_1$. Write $a_j$ for the requested Kraft contribution at length $\ell_j$, $K=\sum_j a_j$, and
$$
 e=2^{s+1}\sqrt{s}\,q^{-h/2},\qquad c_s=\frac{1}{72\cdot4^{2^{s-1}}}.
$$
Assume either $s\le4$ or the following signed-gap condition. For each $j\ge2$, the gap $\ell_j-\ell_{j-1}$ is outside the set of signed sums of preceding consecutive gaps, with coefficients in $\{-1,0,1\}$.

1. **[proved]** If $K\le3/4$, $se\le1/1280$, $a_s\ge(s-1)e$, and $c_s a_{s-1}^2\ge se$, then the profile admits a fix-free code. The last inequality can be omitted when $\ell_s\ge2\ell_{s-1}$. For $q=2$ one can replace $72$ by $64$ in $c_s$.
2. **[proved]** In particular, fix $q\ge2$ and $\eta>0$. For all sufficiently large minimum lengths, every four-length profile with $K\le3/4$ and both final Kraft contributions at least $\eta$ is realizable, uniformly in the length gaps and the first two multiplicities. In binary, $h\ge80$ suffices if $a_3\ge1/32$ and $a_4\ge2^{-32}$. One example on the boundary has masses $(1/8,1/8,1/4,1/4)$ and arbitrary lengths with $h\ge68$. This includes the lengths $(h,2h,4h-1,4h)$, where the two penultimate blocks overlap in $4h-2$ positions.

## Details

### 1. Independent interval construction and the shorter layers

For each word of an occupied length, use an independent uniform random number in $[0,1]$. In increasing order of length, accept the word if its number is less than the seed probability for that word and no accepted shorter word is a prefix or suffix. Temporarily consider an ideal calculation for a uniform root word. Recursively pass to all proper prefix and suffix intervals at occupied lengths. In the ideal calculation attach independent random numbers to distinct intervals, even if their contents coincide. Write $A_j$ for the probability that a root at length $\ell_j$ has no accepted proper affix. When the seed probability at that layer is constant $t_j$, its ideal accepted density is $d_j=t_j A_j$.

I use the independent-seed bound (4) of the [December 4 attempt](2026-12-04-codex-scheduled.md). Under either length hypothesis above, if the preceding ideal Kraft mass $p_j=\sum_{i<j}d_i$ is at most $7/8$, then
$$
 A_j\ge \frac34-p_j+\frac15(p_j-1/2)^2. \tag{1}
$$
The signed-gap case has $A_j=(1-p_j)^2$ because the two dependency sets are disjoint. The four-layer case uses the covariance bound in that attempt, which allows negative covariance of size at most $(49/64)(p_j-1/2)^2$.

Set $d_i=a_i+e$ for $i<s$. Their sum $p$ is at most $3/4$ by the assumption on $a_s$. Choose $t_i=d_i/A_i$ sequentially, initially treating all seeds as independent. Inequality (1) gives $A_i\ge d_i$ at each step. The last layer will use its available words directly, without a seed. If $\ell_s\ge2\ell_{s-1}$, any actual code meeting the first $s-1$ demands extends because the two end blocks are disjoint and, after trimming, the last available density is exactly $(1-\sum_{i<s}a_i)^2\ge3/4-\sum_{i<s}a_i$.

### 2. Increasing availability at a half-Kraft split

For the remaining case let $L=\ell_s$, $m=\ell_{s-1}$ and $b=L-m<m$. In the penultimate layer only, change the seed probability for $x=x_0\cdots x_{m-1}$ to
$$
 t_{s-1}+\delta\,[u(x_0)+u(x_b)],\qquad
 \delta=a_{s-1}/4,
$$
where $u(x)=1_{x\in B}-|B|/q$ and $B$ is any set of $\lfloor q/2\rfloor$ letters. I use the modification only if $|p-1/2|<1/16$. For $i<s$, $d_i\le9/16-p_i$ and (1) gives $t_i\le(9/16-p_i)/(3/4-p_i)\le3/4$. Also $t_{s-1}\ge d_{s-1}\ge a_{s-1}$. Since $|u(x)+u(y)|\le4/3$ and $a_{s-1}\le9/16$, the modified probability belongs to $[0,1]$.

In the ideal calculation, the shorter nodes use constant seed probabilities and their random numbers are independent of the uniform root letters. Therefore the ideal penultimate accepted density is unchanged, since its one penultimate seed still has mean $t_{s-1}$ independently of all shorter seeds. For a length-$L$ root, the penultimate prefix uses letter positions $(0,b)$ and the penultimate suffix uses $(b,2b)$, numbered from zero. These three positions exist and are distinct. Averaged over these letters, each seed has the same marginal as before, and the covariance of the two seed indicators is
$$
 \delta^2\operatorname{Var}(u(X))\ge a_{s-1}^2/72
$$
for a uniform letter $X$. The binary value is $a_{s-1}^2/64$.

Fix the shorter interval seeds. If a shorter affix of the root is accepted, the root is unavailable under either rule. Otherwise, if neither or just one of its penultimate candidates is eligible, the probability of availability is unchanged. When both are eligible, availability requires both seeds to be zero, whose probability increases by precisely the covariance. Write $E$ for the event that the root avoids all accepted shorter affixes and both its penultimate candidates avoid all accepted shorter affixes. The probability of root availability therefore increases by exactly $\delta^2\operatorname{Var}(u(X))\Pr(E)$.

All shorter seeds being zero is sufficient for $E$. The root has at most $2^{s-i}$ distinct occurrences at length $\ell_i$ because each start position is a subset sum of the intervening gaps. Using at most $2^{s-1}$ occurrences at each layer and (1),
$$
 \Pr(E)\ \ge\ \left(\prod_{i<s-1}(1-t_i)\right)^{2^{s-1}}
 \ \ge\ \left(\frac{3/4-p_{s-1}}{3/4}\right)^{2^{s-1}}
 \ \ge\ 4^{-2^{s-1}}.
$$
Here the middle bound telescopes using $1-t_i\ge(3/4-p_i-d_i)/(3/4-p_i)$, and $p_{s-1}\le p<9/16$. Thus the gain is at least $c_s a_{s-1}^2$. If $|p-1/2|\ge1/16$, leave all seeds unchanged and use the square term in (1), which is at least $1/1280$. Either way the ideal final availability satisfies
$$
 A_s\ge 3/4-p+se\ge a_s+e. \tag{2}
$$

### 3. Returning to actual word counts

Let $D_j$ for $j<s$ be the actual densities accepted by the random word construction and $D_s$ the actual available density. Write $d_s=A_s$. Both numbers refer to the construction before trimming. The following extends the collision comparison of the December 4 attempt to word-dependent probabilities. First sample a root word uniformly. For each distinct node content, use the independent ideal random number at its first occurrence as that word's random number. If the same content occurs again, the actual model reuses the first number while the ideal model uses a fresh one. Conditional on the root letters, this samples independent uniform numbers indexed by distinct words and uses the very same probability at a node in both models. The two acceptances agree whenever there is no content collision. The same coupling works for two independent uniform root words drawn at the same layer, sharing the actual word-indexed numbers across both roots. In the ideal model the two root decisions are independent, including the root letters used in the modified seed probabilities.

Within a uniform word, equal length-$k$ substrings at distinct positions agree with probability $q^{-k}$. For a shift shorter than $k$, equality is periodicity of their union and leaves exactly as many free letters as the shift. For disjoint positions or different independent root words it follows from independence. There are at most $N=2^s-1$ nodes per root, including the root itself. The union bound yields
$$
 |\mathbb E D_j-d_j|\le\binom N2 q^{-h},\qquad
 |\mathbb E D_j^2-d_j^2|\le\binom{2N}{2}q^{-h}.
$$
These also apply to availability at the final layer. Expanding the squared deviation gives $\mathbb E(D_j-d_j)^2\le3N^2q^{-h}$. By Markov's inequality and a union bound, all $|D_j-d_j|<e$ hold with positive probability, since $3sN^2 q^{-h}/e^2<3/4$. Thus each shorter layer can be trimmed to the exact requested count. Trimming only increases final availability. In the disjoint case use the exact end-block count from Section 1, and otherwise use (2) and the deviation estimate. The selected words of each length can be assigned to the corresponding positions in the finite list of the Lean statement, which is left unchanged.

For fixed $s,q$, the error $e$ tends to zero uniformly in the gaps. For $s=4,q=2$ one has $e=64\cdot2^{-h/2}$ and $c_s=2^{-22}$. The explicit conditions in Claim 2 follow by comparing powers of two. No rounding of the requested Kraft masses is used.

## Verification

The result is an analytical existence proof. The companion script checks the exact covariance identity with independent rational seed probabilities and direct enumeration of the shared letters and shorter seeds over small gap patterns. It compares the unmodified availability with the independent enumerator from the December 4 attempt and verifies the stated binary constants. It also reuses the individual interval events checked by the previous attempt. The proof is unrefereed.

```sh
python3 attempts/fix-free-codes-three-quarters/code/verify_penultimate_bias.py
```

## Dead ends

Untilted independent seeds do not give a positive margin at $p=1/2$. For example, if the final two sides have disjoint interval dependencies, their ideal availability is exactly $1/4$ at that split. This can occur even when the underlying blocks overlap. The change above uses a shared letter in that case. Its gain is proportional to $a_{s-1}^2$, which still leaves profiles with very small penultimate mass outside the guarantee. The proof also reserves enough final demand to inflate the earlier layers, and it needs (1) for the unmodified law. The arbitrary-length conjecture and the unrestricted four-length case remain open here.

## References and novelty check

The [December 4 attempt](2026-12-04-codex-scheduled.md) gave a vanishing Kraft deficit for four lengths and an exact threshold with initial masses bounded away from one half. The new claim includes equality at the half-Kraft split, with all four lengths arbitrary and the specified lower bounds on the last two contributions. The [guarded interiors](2026-12-03-codex-wave-fix-free.md) and [weighted markers](2026-12-03-codex-next-fix-free.md) address regimes based on the length ratio and distribution of the masses. I checked the earlier logs and searched for “fix-free four distinct lengths,” “fix-free Kraft random seed correlation,” and “fix-free codes three-quarters overlap extension.” I found no use of correlated penultimate seeds for an exact four-length Kraft threshold.

- R. Ahlswede, B. Balkenhol, and L. Khachatrian, *Some Properties of Fix-Free Codes*, 1996. [Proceedings text](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/118.pdf)
- S. Yekhanin, *Improved Upper Bound for the Redundancy of Fix-Free Codes*, 2004, Section II. [Author copy](https://arxiv.org/html/cs/0408017)
- C. Deppe and H. Schnettler, *On the 3/4-Conjecture for Fix-Free Codes*, 2005, Section 3. Their $\pi$-system method attains the exact threshold for special initial mass distributions by balancing de Bruijn shadows. [Published text](https://dmtcs.episciences.org/articles/3431)
- S. Congero and K. Zeger, *The 3/4 Conjecture for Fix-Free Codes With at Most Three Distinct Codeword Lengths*, 2023. Its Chapter 4 reprint provides a three-length random construction via expected shadow overlaps. [Journal article](https://doi.org/10.1109/TIT.2022.3218212) and [reprint](https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf#page=196)
- W. Gao and Z. Shan, *The 3/4 Conjecture for q-Ary Fix-Free Codes With at Most Three Distinct Codeword Lengths*, 2026, Proposition 2 and Section VII. Its exact nonoverlap count handles $L\ge2m$. [Author preprint](https://arxiv.org/html/2609.18237v2)
