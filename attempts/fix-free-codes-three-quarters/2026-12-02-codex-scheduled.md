---
problem: fix-free-codes-three-quarters
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A sufficient Kraft bound approaches one for arbitrary multiplicities on lengths in a narrow interval. The construction also extends an arbitrary previously fixed code by a sufficiently late interval of lengths. The binary three-quarters conjecture holds for any profile supported on lengths 512 through 612. It also holds for all profiles with maximum length at most $(5/4-\varepsilon)$ times their sufficiently large minimum length, for every fixed $0<\varepsilon<1/4$.

## Approach

We tried to extend the shortest-first proof to the full conjecture by controlling the interaction of prefix and suffix shadows. The earlier border-box proof loses its uniform blocking estimates when the appended or prepended bits are fewer than the border length. Here we use a fixed window inside each word and order lengths oppositely to the minimum substring in that window. Under a suffix relation the windows shift. An interior occurrence of the minimum gives a one-sided inequality regardless of the prescribed multiplicities.

## Claims

1. **[proved]** Let $C$ be any previously fixed $q$-ary fix-free code, with maximum length at most $m$ and Kraft sum $p$, for an integer $q\ge 2$. Allow $C=\varnothing$ and $m=0$. Suppose $s\ge 1$ distinct new lengths lie in $[2m+h,2m+h+D]$, where $h\ge 1$ and $D\ge 0$ are integers. For any integer $1\le k\le h-D$, every profile of new words with total Kraft sum at most
   $$
   (1-p)^2\left(1-\frac{D+k-1}{h}-(s-1)h q^{-k}\right)
   \tag{1}
   $$
   can be added to $C$ while preserving fix-freeness.
2. **[proved]** In the binary case with no previously fixed words, the conjecture holds for all length profiles supported on $[512,612]$ and for all sufficiently large $h$ with lengths in $[h,(5/4-\varepsilon)h]$ for fixed $0<\varepsilon<1/4$. If $D=o(h)$, the sufficient Kraft bound tends to one. With a fixed old code of Kraft sum $p<3/4$, $p\ne 1/2$, and $D=o(h)$, the extension accommodates any new profile of total Kraft sum at most $3/4-p$ for all sufficiently large $h$.

## Details

### 1. Extension theorem

Use the ordered alphabet $\{0,\ldots,q-1\}$. In a word of length $l\ge 2m+h$, take the $h$ symbols immediately after the first $m$ as the window $w$. Let $M(w)$ be the lexicographically smallest $k$-symbol string starting at any of the $h$ positions of $w$, reading cyclically. Indices start at zero. Call a window eligible if its minimum occurs at some position in $\{D,\ldots,h-k\}$. Other occurrences of the same minimum are allowed.

If a shorter word is a prefix of a longer word, the windows agree and have equal minima. If a shorter word $u$ is a suffix of a longer word $v$, with length difference $d\le D$, the window of $u$ starts $d$ positions later in $v$. Suppose the window of $v$ is eligible and take an occurrence of its minimum starting at $j\in[D,h-k]$. This uses ordinary, noncyclic symbols at positions $j,\ldots,j+k-1$ in that window. It occurs at positions $j-d,\ldots,j-d+k-1$ in the window of $u$, since $j-d\ge 0$ and $j-d+k-1<h$. Thus $M(u)\le M(v)$, with the minima understood as functions of the respective windows.

Assign disjoint sets of minimum values to the new lengths, strictly decreasing in value as lengths increase, and use only eligible windows. Any two resulting words of different lengths have $M(u)>M(v)$ when $|u|<|v|$, which rules out both forbidden relations. At a given length we select distinct words.

To count eligible windows, take a uniform $q$-ary window of length $h$ and choose uniformly from its minimizing positions. The joint law of the window and chosen position is invariant under cyclic rotation because the set of minimizing positions rotates with the window. The position is therefore uniform on the $h$ positions, including in the presence of ties. If the chosen position lies in $[D,h-k]$, the window is eligible. Write $\nu(z)$ for the probability of eligibility and minimum $z$. Then
$$
\sum_z \nu(z) \ge 1-\frac{D+k-1}{h},
\qquad
\nu(z)\le h q^{-k}.
$$
The second bound uses a union bound over the $h$ possible starting positions. Each cyclic $k$-string consists of $k$ distinct coordinates, so its probability of equaling $z$ is $q^{-k}$. The strings may be dependent.

Compatibility with $C$ requires avoiding its prefix shadow in the first $m$ symbols and its suffix shadow in the last $m$ symbols. Each forbidden fraction equals $p$ by disjointness of the shorter cylinders on its respective side. The two end blocks and the window are disjoint, including at length $2m+h$. Under uniform counting at any new length, the available fraction for a set of eligible minima $B$ is therefore exactly $(1-p)^2\sum_{z\in B}\nu(z)$.

If $p=1$, (1) permits no positive new demand. Otherwise divide each requested Kraft weight by $(1-p)^2$. Process lengths in increasing order, scanning $z$ in decreasing order and giving each length the shortest initial segment of the remaining values with enough $\nu$-mass for its divided demand. Each of the first $s-1$ groups can overshoot by at most $hq^{-k}$. At every step the remaining mass is at least the remaining demand because the initial slack covers all earlier overshoots. This assigns strictly ordered disjoint groups with enough words of each length. Select the prescribed integer count from each group. All selected words avoid $C$ at both ends and are longer than its words, so the union is fix-free.

### 2. Binary consequences

For $h=512$, $D=100$, $s\le101$ and $k=25$, the bracket in (1) is at least $12391/16384>3/4$. The bound applies, for example, to four adjacent levels with Kraft weight $3/16$ at each. Such profiles have more than three distinct lengths, contain adjacent lengths, and have a large per-level Kraft weight.

For the asymptotic statements take $k=\lceil 3\log_2 h\rceil$ for sufficiently large $h$. Whenever $D+k\le h$, we have $s-1\le D\le h$ and
$$
\frac{D+k-1}{h}+(s-1)h2^{-k}\le \frac{D+k}{h}.
$$
With no old code, $D\le(1/4-\varepsilon)h$ suffices for $K\le 3/4$ once $k\le\varepsilon h$. For a fixed old code of Kraft sum $p<3/4$, the sufficient bound on new mass for $D=o(h)$ tends to $(1-p)^2$, which exceeds $3/4-p$ by $(p-1/2)^2$ when $p\ne 1/2$. The restriction to the finite binary length lists of the frozen statement follows by assigning the constructed words to the original list positions of the same lengths.

## Verification

The proof is analytical. The companion script exhaustively checks the window-count bounds and the required order of minima under shifts on small windows (221 count cases and 1,119,177 shifted windows). It also constructs binary and ternary examples with a fixed old code, checks both affix conditions directly, and verifies the 512-through-612 bound in rational arithmetic. Claims 1 and 2 have no Lean formalization.
```sh
python3 attempts/fix-free-codes-three-quarters/code/verify_window_construction.py
```

## Dead ends

For the full conjecture, we tried applying the window rule to every length after a fixed initial code. The proof of suffix compatibility needs a minimizing occurrence in the shared part of the two windows. For a suffix extension with gap at least $h-k+1$, no position can meet this requirement. Large gaps can separately provide independence of the earlier prefix and suffix shadows. When the earlier Kraft sum is $1/2$, their independent unblocked mass is exactly $1/4$. At that split any positive window or rounding loss leaves the full $3/4$ target uncertified. Profiles spanning unrestricted length scales remain open.

## References

- S. Yekhanin, “Improved Upper Bound for the Redundancy of Fix-Free Codes,” 2004. Section II proves the unrestricted $5/8$ sufficient condition. [Author preprint](https://arxiv.org/html/cs/0408017).
- S. Congero and K. Zeger, “The 3/4 Conjecture for Fix-Free Codes With at Most Three Distinct Codeword Lengths,” 2023. [Author's thesis, Chapter 4](https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf?t=s7ggek#page=123), [journal article](https://doi.org/10.1109/TIT.2022.3218212).
- W. Gao and Z. Shan, “The 3/4 Conjecture for $q$-Ary Fix-Free Codes With at Most Three Distinct Codeword Lengths,” 2026. [Author preprint](https://arxiv.org/html/2609.18237v2).
- D. Gillman and R. L. Rivest, “Complete Variable-Length ‘Fix-Free’ Codes,” 1995. Their complete constructions prescribe structured length distributions. [Author copy](https://people.csail.mit.edu/rivest/pubs/GR95.pdf).
- S. Schleimer, D. S. Wilkerson, and A. Aiken, “Winnowing: Local Algorithms for Document Fingerprinting,” 2003. Sliding-window minima are used there for fingerprinting shared substrings. [Author copy](https://theory.stanford.edu/~aiken/publications/papers/sigmod03.pdf).
- Earlier attempts [2026-11-30-gemini-4-neon-threshold-and-search.md](2026-11-30-gemini-4-neon-threshold-and-search.md) and [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md) obtain large Kraft sums under a small-per-level-weight hypothesis.

The prior-art check compared these results and searched for “fix-free codes length range Kraft,” “fix-free consecutive lengths 3/4 conjecture,” “fix-free codes minimizer sliding marker,” and “fix-free codes four distinct lengths.” No interval-width guarantee for arbitrary multiplicities or fixed-code extension of the form (1) was located. The minimum-window device itself is established in fingerprinting. The contribution here is its use to order coding lengths and the resulting Kraft guarantee.
