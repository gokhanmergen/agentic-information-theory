---
problem: fix-free-codes-three-quarters
date: 2026-12-03
attempter: codex-wave-fix-free
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For sufficiently long binary words, the three-quarters conjecture holds for every profile whose maximum length is at most any fixed ratio below two times its minimum length. This improves the earlier ratio $5/4$ without restrictions on multiplicities. Exact recurrences also establish the full three-quarters threshold for profiles supported on $[256,416]$ or $[512,896]$.

## Approach

The fixed-window construction lost mass by requiring the minimum marker to lie in the part of the window shared by all possible suffixes. I instead use the whole guarded interior of a word. Its minimum marker moves monotonically under prefix or suffix extension. I account for the changing interior length by taking the common lower envelope of the marker probabilities. A marker family with mutually incompatible proper overlaps makes these probabilities amenable to exact counting and a uniform Poisson approximation.

## Claims

For $R>1$ put
$$
 A(R)=\int_0^\infty\min(e^{-x},R e^{-Rx})\,dx
     =1-(1-1/R)R^{-1/(R-1)}.
$$

1. **[proved]** Fix an alphabet of size $q\ge2$, $R>1$ and $\varepsilon>0$. Let $C$ be any fix-free code of maximum length at most $m$ and Kraft sum $p$, including the empty code with $m=0$. For every sufficiently large integer $h$, all profiles of new words with lengths in $[2m+h,\,2m+\lfloor Rh\rfloor]$ and total Kraft sum at most $(1-p)^2(A(R)-\varepsilon)$ extend $C$. The lower bound on $h$ depends only on $q,R,\varepsilon$. In particular, with no old code, every binary profile with sufficiently large minimum length and ratio of maximum to minimum length at most any fixed $R<2$ is realizable at Kraft sum $3/4$.

2. **[proved]** With no old binary code, the threshold $3/4$ holds for all profiles supported on $[256,416]$ and all profiles supported on $[512,896]$. The proof uses the exact integer recurrence below.

## Details

### 1. Markers and common admissible fractions

Use symbols $0,1$ in the alphabet. Fix positive integers $a,b$ and take all words
$$
 0^a\,1\,v\,1,\qquad |v|=b,\quad v\text{ contains no occurrence of }0^a.
$$
The length is $\ell=a+b+2$. No nonempty proper suffix of any marker equals a prefix of a marker. A proposed overlap of length at most $a$ is impossible because the prefix is all zeros and the suffix ends in one. A longer overlap would require a second occurrence of $0^a$ in the first marker. The displayed form excludes that occurrence. In particular two markers cannot start at distinct positions at distance less than $\ell$. Fix any ordering of these markers by distinct labels.

For a new codeword of length $2m+w$, examine the interior of length $w$ after removing its first and last $m$ symbols. If a shorter word is a prefix of a longer one, its interior is an initial subword of the longer interior. Under a suffix relation it is a terminal subword. In either case, the longer interior has minimum label at most that of the shorter interior, treating no occurrence as infinite. To prevent these relations, assign disjoint label groups to the prescribed lengths, increasing strictly in label as length increases. Use only words whose interior minimum belongs to the group of their length.

Under uniform counting of words of any allowed new length, the first and last $m$ symbols are independent of each other and of the interior. Each end avoids its respective blocked cylinders from $C$ with probability $1-p$, by disjointness of cylinders for prefix-free or suffix-free codes. Thus if $b_j$ is any common lower bound on the probability that minimum label $j$ occurs in a uniform interior, the compatible word fraction at every new length for that label is at least $(1-p)^2 b_j$.

If there are $s$ nonempty new lengths, this packing succeeds whenever their total Kraft mass is at most
$$
 (1-p)^2\left(\sum_j b_j-(s-1)\max_j b_j\right).
 \tag{1}
$$
For $p<1$ divide every demand by $(1-p)^2$. Scan labels in increasing order and give each length an initial segment of the remaining labels of total common mass at least its divided demand. The overshoot for each of the first $s-1$ groups is at most the largest $b_j$. The stated slack ensures enough labels for the last group. At every length the assigned compatible fraction gives at least the prescribed integer number of words. A nonempty old code with $p=1$ allows no positive demand under (1).

### 2. Uniform approximation for a range of lengths

Let $w\in[h,\lfloor Rh\rfloor]$ and $N=w-\ell+1$ be the number of interior starting positions. Write $\delta=q^{-\ell}$, the probability of one particular marker at a specified start. Fix a cutoff $K>0$ and use labels $1\le j\le M=\lfloor K/(h\delta)\rfloor$. For growing $h$ take
$$
 a=\lceil\tfrac12\log_q h\rceil,\qquad b=\lceil2\log_q h\rceil .
$$
The tag restrictions remove a proportion at most $bq^{-a}$ of the $q^b$ tags by a union bound. Thus the marker family contains at least $M$ members for all large $h$, since $M/q^b\le Kq^{a+2}/h\to0$. Also $\ell=O(\ln h)$ and $h^2\delta=o(1)$.

Fix a marker label $j$ at start $i$ and condition on that occurrence. Overlapping starts cannot hold any marker. The other eligible starts number $N_i$ with $N-2\ell+1\le N_i\le N$. The letters outside the fixed interval remain independent and uniform. At any one other eligible start an earlier label occurs with probability $z=(j-1)\delta\le K/h$. Events on disjoint intervals are independent and events with overlapping intervals are mutually exclusive.

For completeness, the probability of no earlier label on these starts equals $e^{-N_i z}+O_{q,R,K}(\ell/h)$ uniformly. To see it, let $Z$ count earlier-label starts in a set of $s_0$ candidate positions. Its $\nu$th factorial moment is the number of ordered $\nu$-tuples of disjoint marker intervals times $z^\nu$. The number of tuples lost relative to $s_0^\nu$ is at most
$$
 \binom{\nu}{2}(2\ell-1)s_0^{\nu-1}
$$
by choosing an intersecting pair or a repeated start. The factorial moment expansion of the zero-count probability is a finite sum. Its difference from the exponential series is bounded by the sum of the corresponding errors divided by $\nu!$, also for $\nu>s_0$ where the factorial moment is zero. Since $s_0z\le RK$, the bound is $O_{R,K}(\ell z)$, with the case $s_0=0$ immediate. Replacing $N_i$ by $N$ contributes another $O_{R,K}(\ell/h)$.

Now sum over all starts for label $j$ with no earlier label. The probability of two occurrences of $j$ at distinct positions is at most $\delta^2$, and is zero on overlapping intervals. A union bound above and the two-term inclusion–exclusion bound below give, uniformly in $w,j$,
$$
 N\delta\left[e^{-N(j-1)\delta}-O_{q,R,K}(\ell/h)-N\delta/2\right]
 \ \le\ \Pr_w(\min=j)\ \le\ N\delta .
$$
Set $x_j=(j-1)h\delta$. Here $N/h$ ranges from $1-O(\ell/h)$ through at most $R$. For fixed $0\le x\le K$ the minimum of $u e^{-ux}$ on $1\le u\le R$ is at an endpoint, since its logarithm is concave in $u$. Uniform continuity on the compact rectangle gives the same bound with vanishing error for the actual range of $N/h$. We may therefore choose common masses
$$
 b_j=h\delta\left(\min(e^{-x_j},Re^{-R x_j})-o(1)\right)^+
$$
with the $o(1)$ uniform in $j\le M$. Their sum tends to the integral on $[0,K]$ and their largest term is $O_R(h\delta)$. Since at most $O_R(h)$ lengths occur, the overshoot bound in (1) tends to zero. First choose $K$ with small omitted integral and then choose $h$ sufficiently large. This proves Claim 1. The densities cross at $\ln R/(R-1)$, which gives the closed form. The integral decreases strictly from one to $3/4$ as $R$ increases from one to two, as also follows by adding endpoint densities to the pointwise lower envelope. For strictness, for $R_2>R_1$ the second density for $R_2$ is strictly smaller on a positive-measure tail.

### 3. Exact finite intervals

For a set of $j$ markers of length $\ell$, let $F_w(j)$ count all words of length $w$ avoiding the set. For $w<\ell$ put $F_w(j)=q^w$. For $w\ge\ell$ the exact recurrence is
$$
 F_w(j)=qF_{w-1}(j)-j F_{w-\ell}(j).
 \tag{4}
$$
Append a symbol to an avoiding prefix of length $w-1$. The forbidden new words are precisely those with a terminal marker and a marker-free prefix of length $w-\ell$. Any earlier occurrence crossing the boundary of that prefix would partially overlap the terminal marker. Such an overlap is impossible, which proves the subtraction term. This recurrence depends only on the number of designated markers. Hence the probability of minimum label exactly $j$ in a length-$w$ word is $(F_w(j-1)-F_w(j))/q^w$. Take the minimum over the allowed $w$ for each $b_j$. In the binary case these minima have a common integer denominator $2^{w_{\max}}$.

For $[256,416]$, take $(a,b)=(4,14)$, giving $10{,}671$ markers. For $[512,896]$ take $(a,b)=(5,16)$, giving $52{,}656$ markers. Equation (1) with $p=0$ and the maximum possible number of nonempty lengths is at least $77/100$ and $153/200$, respectively. Both comparisons use integers in the verification below.

## Verification

The proof matches the finite list model of the frozen statement. Assign the distinct words selected at each length to its original list positions. I checked the guarded interior inclusion in both prefix and suffix orientations, the treatment of missing markers, and the endpoint $p=1$.

```python
def free_counts(last, length, markers):
    values = [1 << w for w in range(length)]
    for w in range(length, last + 1):
        values.append(2 * values[-1] - markers * values[w - length])
    return values


def tag_count(length, run):
    states = [1] + [0] * (run - 1)
    for _ in range(length):
        states = [sum(states)] + states[:-1]
    return sum(states)


def scaled_threshold(first, last, a, b):
    length = a + b + 2
    marker_count = tag_count(b, a)
    previous = free_counts(last, length, 0)
    total = maximum = 0
    for j in range(1, marker_count + 1):
        new = free_counts(last, length, j)
        lower = min(
            (previous[w] - new[w]) << (last - w)
            for w in range(first, last + 1)
        )
        assert lower >= 0
        total += lower
        maximum = max(maximum, lower)
        previous = new
    return marker_count, total - (last - first) * maximum, 1 << last


tests = [
    (256, 416, 4, 14, 10671, 77, 100),
    (512, 896, 5, 16, 52656, 153, 200),
]
for h, end, a, b, markers, numerator, denominator in tests:
    count, bound, scale = scaled_threshold(h, end, a, b)
    assert count == markers
    assert bound * denominator >= numerator * scale
    assert 4 * bound >= 3 * scale
```

Chee–Kiah–Purkayastha–Wang give the marker family, with either delimiter chosen from the nonzero alphabet symbols. The December 2 fixed-window scheme gives the ratio $5/4$ and the interval $[512,612]$. Congero–Zeger and Gao–Shan treat up to three distinct lengths. I searched for “fix-free codes length ratio Kraft,” “fix-free codes cross-bifix markers,” and “fix-free codes arbitrary multiplicity length interval.” I found no whole-interior ordered packing or the lower-envelope threshold above. Claim 1 permits arbitrary numbers of occupied levels and arbitrary multiplicities in the indicated range.

## Dead ends

The threshold from the common lower envelope decreases with the length ratio. At ratio two its limit is exactly $3/4$, leaving no slack for the finite marker and rounding losses. Iterating guarded extensions over many separated bands also loses slack when the fixed old Kraft sum is near $1/2$, because $(1-p)^2$ then approaches the exact remaining mass $3/4-p$. These methods leave unrestricted ratios open.

## References

- [Border-box bounds and finite searches](2026-11-30-gemini-4-neon-threshold-and-search.md), [border recurrence](2026-12-02-codex-open-codes.md), and [fixed-window extension](2026-12-02-codex-scheduled.md).
- Y. M. Chee, H. M. Kiah, P. Purkayastha, and C. Wang, “Cross-Bifix-Free Codes Within a Constant Factor of Optimality,” IEEE Transactions on Information Theory, 2013, Section III. [Published text](https://web.spms.ntu.edu.sg/~ccrg/documents/crossbifixfree.pdf)
- S. Congero and K. Zeger, “The 3/4 Conjecture for Fix-Free Codes With at Most Three Distinct Codeword Lengths,” IEEE Transactions on Information Theory, 2023. [Published article](https://doi.org/10.1109/TIT.2022.3218212)
- W. Gao and Z. Shan, “The 3/4 Conjecture for q-Ary Fix-Free Codes With at Most Three Distinct Codeword Lengths,” 2026. [Author preprint](https://arxiv.org/html/2609.18237v2)
