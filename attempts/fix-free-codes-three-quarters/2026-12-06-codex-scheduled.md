---
problem: fix-free-codes-three-quarters
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The exact three-quarters Kraft threshold holds for an arbitrary fixed fix-free code of maximum length at most $m$ followed by two layers at lengths $k,L$ satisfying $k\ge6m$ and $k+m\le L\le 2k-2m$. All multiplicities are allowed, including one word on either added layer. The proof counts the words whose two length-$k$ ends coincide and, when that count falls short, samples a prescribed number of words using a letter in the overlap. Iterating the result gives profiles with arbitrarily many occupied lengths.

## Approach

I tried to reach the full Kraft threshold by adding two layers at a time to a previously chosen code. The [December 5 attempt](2026-12-05-codex-scheduled.md) obtains extra overlap with correlated seeds but loses mass when converting the seed densities to exact integer counts. I instead choose a subset of the exact size. The difference between sampling with and without replacement is controlled by periodic words, and a partition based on a shared letter deals with some lengths where the periodic count is too small.

## Claims

Let $q\ge2$, and let $C$ be any finite fix-free code over a $q$-letter alphabet, all of whose lengths are at most $m\ge1$. Write $p=K(C)$. The desired added lengths are $k<L$ with requested nonnegative counts $r,s$. Write $d=L-k$, $b=k-d$, and assume $p+r q^{-k}+s q^{-L}\le3/4$.

1. **[proved]** The code $C$ extends to these exact counts if $k\ge2m$ and $L\ge2k$. It also extends if $d\ge m$, $b\ge2m$, and the remainder $v=k\bmod d$ satisfies $v\ge2m$ or $v=0$ with $d\ge2m$. In the latter case the chosen length-$k$ words leave at least $q^L(1-p-rq^{-k})^2$ compatible words at length $L$.
2. **[proved]** The code $C$ extends to the exact counts whenever $k\ge6m$ and $k+m\le L\le2k-2m$. If $p\ge1/2$, the weaker conditions $k\ge2m$ and $L\ge k+m$ suffice.
3. **[proved]** The binary three-quarters conjecture holds for any profile obtained by appending finitely many pairs of occupied lengths to a profile with one to three distinct lengths, provided each pair meets Claim 1 or the length conditions of Claim 2 with $m$ equal to the preceding maximum. For example, all binary profiles on $(h,h+3,10(h+3)+1,11(h+3)+1)$ with $h\ge4$ and Kraft sum at most $3/4$ are realizable.

## Details

### Counting both shadows after fixing the short code

Use zero-based coordinates and half-open intervals. Call a length-$m$ block left-allowed if it has no word of $C$ as a prefix. Define right-allowed by suffix avoidance. Each allowed set has density $u=1-p$, since the forbidden cylinders are disjoint at each end. For $k\ge2m$, let $U$ be the $N=u^2q^k$ compatible length-$k$ words. For any $D\subseteq U$ of size $r$, put $a=rq^{-k}$ and write $J(D)$ for the probability that a uniform length-$L$ word $W$ has both its length-$k$ ends in $D$. When $d\ge m$, the fraction of words compatible with both $C$ and $D$ is
$$
 u^2-2ua+J(D)
 =\frac34-p-a+(p+a-1/2)^2+J(D)-a^2. \tag{1}
$$
Indeed, avoiding $C$ has probability $u^2$. If the length-$k$ prefix is in $D$, it already avoids the left shadow of $C$ and the last $m$ letters are still independent. This accounts for the subtraction $ua$, and reversing the word gives the other $ua$. The overlap being added back is precisely $J(D)$.

The requested $a$ is at most $3/4-p\le u^2$, so $D$ fits at the first added length. If $L\ge2k$, the ends are independent and $J(D)=a^2$ for every $D$. If $p\ge1/2$, it suffices that $J(D)\ge0$, because $(p+a-1/2)^2\ge a^2$. In the rest of the proof, it suffices to find a $D$ with $J(D)\ge a^2$ or to bound any deficit by the square in (1). A lower bound on the compatible fraction gives an integer count at least $s$ by the Kraft hypothesis. Taking any $s$ compatible words completes the code.

### 1. Uniform subsets and periodic words

Congero–Zeger's Theorem 4.3.1 counts coincident ends in the two-length problem, where every length-$k$ word is eligible. Their Lemma 4.5.3 and the subsequent overlap calculations count periodic words in specified bit patterns. Here the admissible set comes from an arbitrary given code $C$.

Let $E$ be the event that both length-$k$ ends are in $U$. If $d\ge m$ and $b\ge2m$, the four guard intervals
$$
 [0,m),\quad [d,d+m),\quad [k-m,k),\quad [L-m,L)
$$
are disjoint. They apply left, left, right and right respectively, and thus $\Pr(E)=u^4$. The coincidence of the two length-$k$ ends is the event that $W$ is periodic of period $d$, with probability $q^{-k}$. Conditional on this event, the period block of length $d$ is uniform. Membership of the common end in $U$ uses the two cyclic intervals $[0,m)$ and $[v-m,v)$ modulo $d$. These are disjoint if $v\ge2m$, or if $v=0$ and $d\ge2m$. Under either condition the joint probability of $E$ and coincident ends is $q^{-k}u^2=u^4/N$.

Now choose an $r$-element subset $D$ of $U$ uniformly. Put $\alpha=r/N$. On a coincident pair the probability of both ends in $D$ is $\alpha$. On distinct ends of $E$ it is $r(r-1)/(N(N-1))$. Thus for $N>1$,
$$
 \mathbb E J(D)
 =u^4\left[\frac{1}{N}\alpha+
   \left(1-\frac{1}{N}\right)\frac{r(r-1)}{N(N-1)}\right]
 =u^4\alpha^2=a^2. \tag{2}
$$
For $N=1$ the only sizes are zero and one, and the same conclusion follows directly. This proves Claim 1. It also gives an exact criterion for this sampling argument. For $0<r<N$ and disjoint guard intervals, the expectation is at least $a^2$ precisely when the probability of $E$ and coincident ends is at least $u^4/N$.

### 2. Exact-size sampling using a shared letter

Assume $d\ge m$ and that there is a position $t\in[m,b-m)$ outside both $[d,d+m)$ and $[b-d-m,b-d)$. The three positions $t,t+d,t+2d$ are distinct and avoid all four guards. For the first position the only possible additional guard is $[d,d+m)$, and for the third it is $[k-m,k)$, excluded by the second forbidden interval for $t$. The middle position lies between the two inner guards. In particular the letters at these positions are independent uniform letters conditional on $E$.

Fix one alphabet letter, and let $B\subseteq U$ consist of words that have that letter at both positions $t,t+d$. The two positions lie outside the guards of a length-$k$ word. Thus $N_B=|B|=N/q^2$. Conditional on $E$, each end of $W$ is in $B$ with probability $q^{-2}$ and both ends are in $B$ with probability $q^{-3}$. The excess over the product is $\delta=q^{-3}-q^{-4}=(q-1)q^{-4}$, because in the joint event the letter at $t+d$ is shared.

Suppose first $2\le r\le N/2$. Select $r_B=\min(r,N_B)$ words uniformly from $B$ and select the remaining $r-r_B$ uniformly from $U\setminus B$, independently. Put $c_1=r_B/N_B$ and $c_0=(r-r_B)/(N-N_B)$. Conditional on $E$, the probability of selection of either individual endpoint, averaged over the random subset and $W$, is $q^{-2}c_1+(1-q^{-2})c_0=\alpha$.

If $r\le N_B$, the conditional expected fraction with both ends selected is at least $q^{-3}r(r-1)/(N_B(N_B-1))$. For coincident ends the inclusion probability can only increase. This lower bound is at least $(r/N)^2$ by $q(1-1/r)\ge1$. If $r>N_B$, one has $c_1=1$ and $c_0\le1/2$. With independent selection at each of the two ends, allowing separate draws even at identical words, the joint inclusion probability conditional on $E$ would be $\alpha^2+\delta(1-c_0)^2$. For exact-size sampling the only possible loss is on two distinct ends in $U\setminus B$, where the probability falls by $c_0(1-c_0)/(N-N_B-1)$. The expected conditional joint probability is therefore at least
$$
 \alpha^2+\frac{\delta}{4}-\frac{1}{4(N-N_B-1)}.
$$
This is at least $\alpha^2$ when $N-N_B-1\ge1/\delta$.

If $N/2<r\le N-2$, perform the preceding sampling for $N-r$ and take the complement in $U$. The averaged marginal probabilities conditional on $E$ for the sampled subset are both $(N-r)/N$. Inclusion-exclusion then gives conditional expected overlap at least $(r/N)^2$ for the complement. Consequently whenever $2\le r\le N-2$ and the size inequality holds, some $D$ satisfies $J(D)\ge u^4(r/N)^2=a^2$.

The cardinalities $0,N$ give the required overlap directly. For $r=1$ with $p<1/2$, integrality of $p q^m$ gives $1/2-p\ge 1/(2q^m)$. If $q^{k-m}\ge4$, then $1/2-p\ge2a$ and (1) works even with $J(D)=0$. For $r=N-1$, exclude one uniformly sampled word from $U$. Conditional on $E$, the averaged marginal exclusion probabilities are both $1/N$. Inclusion-exclusion gives $\mathbb E J(D)\ge u^4(1-2/N)=a^2-q^{-2k}$. Here $p+a=3/4+(p-1/2)^2-q^{-k}$, so $(p+a-1/2)^2\ge q^{-2k}$ as long as $q^k\ge8$. This handles the last cardinality.

To prove Claim 2 for $p<1/2$, the asserted length conditions give $d\ge m$ and $b\ge2m$. If $b\ge4m+1$, the interval $[m,b-m)$ contains more than $2m$ integers and the two forbidden intervals for $t$ contain at most $2m$. If $2m\le b\le4m$, then $d\ge2m$. For $b<d$ the remainder $v=b$ is at least $2m$. For $b=d$ or $b=2d$ we have $v=0$. These cases satisfy Claim 1. Otherwise $d<b<2d$ (since $b\le4m\le2d$), and $t=\max(m,b-d)$ works. It belongs to $[m,b-m)$, is strictly less than $d$, and is at least $b-d$.

For the shared-letter argument, $k\ge6m$ ensures $q^{k-m}\ge4$ and $q^k\ge8$. If $k\ge7$, then
$$
 N-N_B-1>\frac{(1-q^{-2})q^7}{4}-1\ge q^4\ge\frac{1}{\delta}.
$$
The middle inequality uses $q\ge2$. The only smaller case is $m=1$, $k=6$. If $q\ge3$ the same inequality with exponent 6 holds by $q^2\ge9$. If $q=2$, the condition $p<1/2$ forces $p=0$, so $N-N_B-1=47\ge1/\delta$. This proves Claim 2.


### 3. Repeated extensions

Apply Congero–Zeger's binary theorem to the first at most three distinct lengths. Each appended pair preserves the existing words, and the Kraft sum of every prefix of the occupied levels is at most $3/4$, so Claims 1 and 2 apply repeatedly. In the stated example put $m=h+3$, $k=10m+1$ and $d=m$. Then $b=9m+1$ and $v=1$, so it is the shared-letter argument that gives the general extension for those lengths. For a boundary example, take masses $(3/16,1/4,1/16,1/4)$. The penultimate Kraft sum is exactly $1/2$, and the second length's multiplicity exceeds the $2^{h-2}$ cutoff of Kukorelly–Zeger. More generally the extension permits a single word at either new length. In the binary case the exact counts give the required ordered list by assigning the selected words to the matching length positions. The frozen statement remains open.

## Verification

The claims are analytical and unrefereed. The companion script enumerates short words independently to check the guard probabilities, the periodic count, and the shared-letter probabilities. It exhausts 272 subsets, checks 92,429 sampling comparisons in rational arithmetic, and checks 107,790 length regimes. These tests replay components of the argument.

```sh
python3 attempts/fix-free-codes-three-quarters/code/verify_exact_pair_extension.py
```

## Dead ends

Uniform fixed-size sampling can have a deficit when the periodic guards intersect. For the binary code $C=\{01\}$ and $(m,k,L)=(2,7,9)$, the four ordinary guards are disjoint. On a period-two word the first and last guards of the common end read the period block in opposite orders. The common end avoids $C$ on both sides with probability $1/2$, below the independent value $9/16$. Equation (2) then has a negative correction for every $0<r<N$. This shows a failure of the uniform averaging argument even at a half-Kraft split, for example $r=32$ in this instance. It gives no obstruction to other choices of $D$. When $d<m$, even the one-sided losses in (1) can depend on the chosen words. When $0<b<2m$, the inner guards in $E$ can overlap. The arguments here leave these ranges unresolved.

## References and novelty check

I searched for “fix-free four distinct codeword lengths,” “fix-free periodic words loop de Bruijn overlap expected random subsets,” and “fix-free three quarters overlapping extension.” Congero–Zeger count periodic words and use exact-size random selections in the published binary two- and three-length proofs, including divisibility-dependent overlap counts in the proofs of Lemma 4.5.3 and Lemma 4.6.1. Deppe–Schnettler use de Bruijn subgraphs to build selected initial profiles. Gao–Shan's exact nonoverlap count applies when $L\ge2k$. The result above gives an exact extension of any given short code, with arbitrary multiplicities and overlapping ends in the specified range. The exact-size calculations replace the minimum-length and minimum-mass conditions from the December 4–5 random seed proofs in this length regime. I found no previous statement of this extension criterion in the sources checked.

- S. Congero and K. Zeger, [The 3/4 Conjecture for Fix-Free Codes With at Most Three Distinct Codeword Lengths](https://doi.org/10.1109/TIT.2022.3218212), *IEEE Trans. Inf. Theory*, 2023. [Journal reprint in the author's dissertation](https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf?t=s7ggek#page=130), Chapter 4.
- Z. Kukorelly and K. Zeger, [Sufficient Conditions for Existence of Binary Fix-Free Codes](https://doi.org/10.1109/TIT.2005.855581), *IEEE Trans. Inf. Theory*, 2005.
- C. Deppe and H. Schnettler, [On the 3/4-Conjecture for Fix-Free Codes](https://dmtcs.episciences.org/en/articles/3431), 2005, Sections 2–4.
- W. Gao and Z. Shan, [The 3/4 Conjecture for $q$-Ary Fix-Free Codes With at Most Three Distinct Codeword Lengths](https://arxiv.org/html/2609.18237v2), 2026 preprint, Proposition 2 and Section VII.
- S. Yekhanin, [Improved Upper Bound for the Redundancy of Fix-Free Codes](https://arxiv.org/pdf/cs/0408017), *IEEE Trans. Inf. Theory*, 2004, Section II.
- Earlier approaches in this directory include [border partitions and finite searches](2026-11-30-gemini-4-neon-threshold-and-search.md), [quota recurrence](2026-12-02-codex-open-codes.md), [fixed windows](2026-12-02-codex-scheduled.md), [universal threshold](2026-12-03-codex-attack-fix-free.md), [weighted marker criterion](2026-12-03-codex-next-fix-free.md), [guarded interior markers](2026-12-03-codex-wave-fix-free.md), [independent interval seeds](2026-12-04-codex-scheduled.md), [three-box threshold](2026-12-05-gemini-4-neon-three-box-bifix-threshold.md), [biased seeds](2026-12-05-codex-scheduled.md), and [independent verification through length nine](2026-12-06-claude-opus-5-5-independent-L9-verification.md).
