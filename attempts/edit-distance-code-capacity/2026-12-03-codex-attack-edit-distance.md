---
problem: edit-distance-code-capacity
date: 2026-12-03
attempter: codex-attack-edit-distance
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The zero-rate threshold for binary adversarial unique-deletion codes is at most
$\tfrac12-2\cdot 10^{-36}/65$. This increases the explicit gap in Theorem 8.5 of
the Guruswami–He–Li author version by a factor of $360/13$. The estimate still
leaves the question of positive rate above $\sqrt2-1$ open.

## Approach

I first tried to preserve the two separate span costs in the
Bukh–Guruswami–Håstad concatenation to improve its deletion threshold. The
obstruction below led me to the converse. The converse uses the same
classification and shifted-match lemmas as Guruswami–He–Li (GHL), measures the
majority-symbol gain on an imbalanced interval in units of its number of ones,
and applies the resulting estimate to every sufficiently large dyadic summand
of a codeword's number of ones.

Write $M(N,t)$ for the largest cardinality of a binary length-$N$ code
correcting $t$ adversarial deletions, with distinct codewords required to have
longest common subsequence length strictly less than $N-t$. Put
$\varepsilon=10^{-6}$, $\gamma=10^{-15}$,
$\eta=2\varepsilon^6/65$, and $\delta_0=1/2-\eta$.

## Claims

1. **[proved]** There are absolute $B,K>0$ such that, for all sufficiently
   large $N$, any $\mathcal C\subseteq\{0,1\}^N$ with size greater than
   $2^{K(\log N)^B}$ contains distinct $s,t$ with
   $\operatorname{LCS}(s,t)\ge (1/2+\eta)N$. In particular
   $M(N,\lfloor\delta_0 N\rfloor)\le 2^{O((\log N)^B)}$ and the positive-rate
   threshold $\delta^*$ is at most $\delta_0$.
2. **[proved]** For each fixed $\delta\in[0,\delta_0]$, the asymptotic rate in
   the question satisfies $R_{\rm del}(\delta)\le 1-\delta/\delta_0$.

## Details

### 1. Dyadic blocks and the zero-rate threshold

**Imbalanced intervals.** Use GHL's Definition 8.1 and the substring
convention in Section 3. Two words of the same length beginning with one, each
with $L=2^n$ ones and agreeing on statistics, have the same maximizing
collection of disjoint imbalanced intervals with recorded endpoints.
On an interval $I$ in this collection, put $a=|I|$ and let $z$ be the
common number of zeros in the two corresponding substrings. Their common
length and number of ones follow from the recorded endpoints and $I$.
Their constant-symbol common subsequence has length
$$
\max(a,z)=\frac{a+z}{2}+\frac{|a-z|}{2}
\ \ge\ \frac{a+z}{2}+\frac{\varepsilon}{2}|I|.
$$
The complementary gaps also have the same length and number of ones
in the two words, so each contributes at least half its length.
Concatenating gives
$$
\operatorname{LCS}(s,t)\ \ge\ \frac{|s|}{2}
     +\frac{\varepsilon}{2}\sum_{I\in\mathcal I}|I|
\tag{1}
$$
for any witness collection $\mathcal I$ of pairwise disjoint imbalanced
intervals of size at least $H=2^{n-200\gamma^{-3}\log n}$, by maximality of the
recorded collection. This is the partition in GHL Lemma 8.3 with the exact
majority-symbol count. It applies to the modified reversal
$\operatorname{rev}$ of GHL Section 3, which fixes the first one and
reverses the remaining bits. GHL Lemmas 3.1 and 3.3 give the correspondence
between reversed blocks and preservation of LCS.

**Strengthening GHL Lemma 8.4.** Suppose $s,t$ have the same length, each
starts with one, each has $L=2^n$ ones, and the statistics agree in both
orientations as in that lemma. If $|L-|s|/2|\ge\eta |s|$, matching the
majority symbol suffices. Otherwise $L>(1/2-\eta)|s|$. Set
$\alpha=31/250$. In this balanced case, (1) suffices if
$\sum_{I\in\mathcal I}|I|\ge\alpha\varepsilon^5 L$, since
$$
\frac{\alpha}{2}(1/2-\eta)>\frac2{65}.
\tag{2}
$$

Check each of the four strings $s,t,\operatorname{rev}(s),\operatorname{rev}(t)$
for at least $\gamma^2 L$ indices $i$ with $b_w(i)\ge H$ in GHL notation.
If this occurs, discard the final $\lceil H\rceil$ indices from the candidate
starts. Greedily select the leftmost uncovered candidate $i$ and its
interval $[i,\min(i+b_w(i)-1,L)]$ until all remaining candidates are
covered. The intervals are disjoint, have length at least $H$, and are
imbalanced by GHL Lemma 3.5 for sufficiently large $n$. The total length is
at least $\gamma^2 L-\lceil H\rceil$, which exceeds
$\alpha\varepsilon^5 L$ for sufficiently large $n$ since
$\gamma^2=\varepsilon^5$ and $H=o(L)$. Use (1) in the corresponding
orientation, exchanging the two strings if required.

With this branch handled, use the same scale selection as in GHL Lemma 8.4,
keeping the original scale cutoff involving $\varepsilon^6/150$. By
GHL Lemma 5.6 and the four applications in Lemma 8.4, there is a scale
$m^*$, with
$$
n-150\gamma^{-3}\log n \ \le\ m^*\
\le\ n-10-\log\big((\varepsilon^6/150)^{-1}\big),
$$
where in each of the four strings at most $3\gamma Q$ of the $Q=2^{n-m^*}$
blocks fail the $6\gamma$-Blue-flag balance test. Both orientations
have matching types in the corresponding blocks by their statistics.
The scale is in the range recorded in Definition 8.1. Let $Z_1,Z_2,Z_3$
and $\overline Z_1,\overline Z_2,\overline Z_3$ be the forward and reverse
type classes of Lemma 8.4, with reverse class indices attached to the
original blocks.

If either Imbalanced class has at least $\alpha Q$ members, choose a
witness inside each of those blocks using Definition 4.3. Each
witness has at least $\varepsilon^5 2^{m^*}\ge H$ ones for large $n$,
and the witnesses are disjoint within the chosen orientation. Their
total size is at least $\alpha\varepsilon^5 L$, so (1) and (2) apply.
If either Green class has more than $Q/10$ members, GHL Lemma 6.2 in
that orientation gives a gain $\varepsilon^5/5000>\eta$ times $|s|$.
The selected scale satisfies that lemma's upper cutoff.

In the remaining case each orientation has at most
$(\alpha+1/10)Q$ blocks outside its Blue-Yellow class. For the
$Q/2$ adjacent pairs $(2i-1,2i)$, require forward Blue-Yellow type on
block $2i-1$ and reverse Blue-Yellow type on $2i$. Also require the
four balance tests from GHL Lemma 8.4, Case 3, two in each orientation.
The type conditions eliminate at most $2(\alpha+1/10)Q$ pairs by the
union bound, and the balance tests eliminate at most $12\gamma Q$.
The number of remaining pairs is therefore at least
$$
(1/2-2(\alpha+1/10)-12\gamma)Q
 = (13/250-12\gamma)Q > Q/20.
$$
For each retained pair, the two forward blocks have the same
Blue-Yellow type and both pass the balance test, and the same holds
for the two modified reverse blocks. The scale also satisfies the
cutoff of GHL Lemma 7.3. That lemma gives a gain
$10^{-4}\varepsilon>\eta$ times $|s|$. This completes the
dyadic LCS estimate $(1/2+\eta)|s|$.

**An arbitrary number of ones.** Fix $b_0$ large enough that the dyadic
estimate applies whenever $n\ge b_0$, and let $D=2^{b_0}$. Classify
length-$N$ words by their first bit, and complement all words in
the first-bit-zero class before computing the rest of their
classification data. The complement preserves LCS within that class.
Classify further by the common number $L$ of ones after this
normalization. In each normalized word cut consecutive blocks with
numbers of ones given by the powers of two at least $D$ in the binary
expansion of $L$, in descending order. A block begins at its first
one and ends immediately before the first one of the next part, or
at the end of the word if it consumes all remaining ones. If any
ones remain, place them in a final suffix. The suffix has fewer than
$D$ ones and is empty when the remainder is zero.

Record the length and the forward and modified reverse GHL statistics
of every block. Also record the suffix literally if shorter than
$3D$, and record a single marker otherwise. The bound from GHL
Lemma 8.2, uniformly over block lengths at most $N$, gives
$2^{O((\log N)^A)}$ choices per block for some absolute $A$.
There are at most $1+\log_2 N$ blocks, at most $2(N+1)$ initial
classes, and only constantly many suffix labels, so the total
number of classes is $2^{O((\log N)^B)}$ for some absolute $B$.

Two distinct words with the same classification have an LCS of
length at least $(1/2+\eta)$ times the block length in every block.
Their suffixes have the same length, since all block lengths and $N$
agree. A short suffix is identical in the two words. A long suffix
has at least two-thirds zeros, since it has length at least $3D$
and fewer than $D$ ones. In either case the suffix also has a common
subsequence of length at least $(1/2+\eta)$ times its length.
Concatenating proves the LCS bound. The integer $N-\operatorname{LCS}(s,t)$
is at most $\delta_0N$ and hence at most $\lfloor\delta_0N\rfloor$.
This excludes such a pair in a code correcting $\lfloor\delta_0N\rfloor$
deletions. The quasi-polynomial cardinality bound gives zero
asymptotic rate at $\delta_0$, and monotonicity gives zero at larger
deletion fractions in $[0,1]$.

### 2. Rate bound by shortening

For $0<\delta\le\delta_0$ let $t=\lfloor\delta N\rfloor$ and
$m=\min(N,\lfloor t/\delta_0\rfloor)$. Among a code of size $M(N,t)$,
there is a class of at least $M(N,t)/2^{N-m}$ words with the same
length-$(N-m)$ suffix. The length-$m$ prefixes in this class form a
code correcting $t$ deletions when $m\ge t$, which holds for all
sufficiently large $N$. In fact a common subsequence of length
at least $m-t$ for two prefixes could be followed by the common
suffix, contradicting correction in the original code. As
$\lfloor\delta_0m\rfloor\le t$, these prefixes also correct
$\lfloor\delta_0m\rfloor$ deletions. Thus Claim 1 gives
$$
\log_2 M(N,t)\le N-m+O((\log m)^B).
$$
Divide by $N$ and use $m/N\to\delta/\delta_0$. For $\delta=0$ use
$M(N,0)\le 2^N$.

## Verification

The estimates use GHL Lemmas 3.1, 3.3, 3.5, 4.4, 5.6, 6.2, 7.3, and 8.2.
The changed case thresholds, the integer rounding at the endpoint, and the
dependence of the number of classes on $N$ are explicit above. The claims
are mathematical proofs using the cited results. They have no Lean
formalization and the frozen existential statement remains open.

For novelty, I compared GHL Sections 8 and 9 in arXiv v2, BGH Lemma 8
and Remark 2, the recent work of Con–Doron–Ribeiro, Kiah–Wei–Zeng,
and Yang, and searched for “zero-rate threshold adversarial bit
deletions improved upper bound,” “binary deletion codes zero-rate
dyadic blocks,” and “binary adversarial deletion correctable fraction
2026.” GHL Theorem 8.5 uses the gap $\varepsilon^6/900$, although
their introduction highlights only $10^{-40}$. Their proof applies
the dyadic gain to one prefix and uses the half-length baseline on
the rest. The majority count, the reallocation of the case
thresholds, and the dyadic packing above strengthen that particular
converse. The later cited works give improvements in rate or list
size at other parameter values. I found no published version of
this explicit constant improvement.

## Dead ends

Following the varying-dirt-ratio test in
`2026-12-03-codex-scheduled.md`, I tried weighting the two spans
separately. At the BGH parameter $c=\sqrt2-1$, the asymptotic span
vectors in the two local witnesses of BGH Remark 2, written in
faster-word then slower-word order, are $(\sqrt2,2)$ and
$(1+\sqrt2,1)$. Give these coordinates nonnegative weights
$\lambda$ and $2-\lambda$. The weighted cost of the first witness
is at most $2+\sqrt2$ when $\lambda\ge1$, and the weighted cost of
the second is at most $2+\sqrt2$ when $\lambda\le1$. Thus a weighted
local lower bound at the original parameter cannot improve the
threshold using those two spans. Away from that parameter one can
favor one witness by changing weights, but the role of the faster
word can switch across inner-block pairs. A local bound whose
weights depend on the pair no longer sums to a fixed budget for
each transmitted word. The attempt did not yield an amortized
inequality accounting for those switches.

## References

- `2026-12-02-codex-open-codes.md` and `2026-12-03-codex-scheduled.md`.
- B. Bukh, V. Guruswami, and J. Håstad, “An improved bound on the fraction
  of correctable deletions,” *IEEE Trans. Inf. Theory*, 63(1), 93–103,
  2017. [Author version, Lemma 8 and Remark 2](https://arxiv.org/abs/1507.01719v2).
- V. Guruswami, X. He, and R. Li, “The zero-rate threshold for adversarial
  bit-deletions is less than 1/2,” *IEEE Trans. Inf. Theory*, 69(4),
  2218–2239, 2023. [Latest author version read](https://arxiv.org/pdf/2106.05250v2),
  [journal record](https://doi.org/10.1109/TIT.2022.3223023).
- R. Con, D. Doron, and J. Ribeiro, “The insertion list-decoding capacity
  and an improved bound on the deletion list-decoding capacity,”
  [arXiv:2607.03989v2, November 2026, Section 1.2](https://arxiv.org/html/2607.03989v2).
- H. M. Kiah, H. Wei, and R. Zeng, “Exponentially larger deletion-correcting
  codes and constant-list-decodable insertion-deletion codes,”
  [arXiv:2609.21395v2](https://arxiv.org/abs/2609.21395v2).
- Y. Yang, “Improved Johnson-type bounds for insertion-deletion codes,”
  [arXiv:2605.25090v3](https://arxiv.org/abs/2605.25090v3).
