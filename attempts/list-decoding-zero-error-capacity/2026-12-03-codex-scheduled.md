---
problem: list-decoding-zero-error-capacity
date: 2026-12-03
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

The upper bound on the maximum size of a ternary trifferent code improves from
$(8+o(1))(3/2)^n/\sqrt n$ in Bhandari–Khetan's November 2026 preprint to
$(4\sqrt2+o(1))(3/2)^n/\sqrt n$. The proof sharpens their count of empty boxes
and compares it directly with a projection collision moment weighted by the number
of agreeing coordinates. The strict rate inequality in the frozen Lean statement
remains open.

## Approach

I pursued the converse for arbitrary trifferent codes, using the same three-word
predicate and asymptotic rate as the frozen statement. The double-box method counts
a pair once for every binary box compatible with both words. Its first weighted
moment counts the same pairs with an extra factor proportional to the number of
positions at which they agree. Applying the projection argument to this weighted
moment directly preserves information lost by the comparison with the unweighted
pair count. I then examined which empty boxes can represent the same six-word
configuration when one of its representations participates in a conflict.

## Claims

Write $M=|C|$, $\mu=M(2/3)^n$, and let $Z$ count empty boxes in the coordinates of
$C$. For an empty box with excluded word $q$, let $d_q$ count coordinates $i$
at which two codewords each agree with $q$ only at $i$. Write
$A=\sum_q d_q$, summing over empty boxes.

1. **[proved]** In the six-word construction of Bhandari–Khetan §3, if an object
   has a neighbor at one of its three hole representations, its two other
   representations have degree exactly three. The proof uses an exhaustive local
   check on at most five coordinates. Consequently $A\le4Z$ for every trifferent
   code, and the tetracode attains equality.
2. **[proved]** For $n\ge3$, put $k=\lfloor n/3\rfloor$,
   $\alpha=\Pr\{\operatorname{Bin}(n-1,1/4)\le k-1\}$, and
   $\beta=\Pr\{\operatorname{Bin}(n-1,1/2)\le k-1\}$. Then
   $$
   \alpha\mu^2-2\beta\mu\le \frac{32}{n}\frac{Z}{3^n}\le\frac{32}{n}.
   $$
   Uniformly over all trifferent codes,
   $$
   T(n)\le (3/2)^n
       \left(\frac{4\sqrt2}{\sqrt n}-\frac{16}{n}+O(n^{-3/2})\right).
   $$
3. **[proved]** At size $M=\lfloor c(3/2)^n/\sqrt n\rfloor$ for any fixed
   $c>0$, the weighted pair sum in the proof of Claim 2 has expectation
   $(c^2/8+o(1))3^n$ for a uniformly random $M$-subset of the ternary cube.
   The coefficient $1/8$ in the lower bound for that sum is therefore
   asymptotically sharp over arbitrary subsets.

## Details

### 1. Which holes can extend a six-word object

For a mask $q$, the associated box consists of the words differing from $q$ in
every coordinate. Trifference gives at most two codewords in the box. Two
codewords that agree with $q$ exactly at coordinate $i$ are the contact pair at
$i$. When this pair exists the box is empty, since a codeword avoiding $q$
would form a non-rainbow triple with the pair.

Use the objects and graphs of Bhandari–Khetan [1, §§3.1–3.5]. An object has a
three-coordinate support $S$ and an outside mask $m$. Its six words are exactly
the words that avoid $m$ outside $S$, with projections equivalent to
$$
A_0=000,\quad A_1=111,\quad A_2=222,\qquad
B_0=012,\quad B_1=120,\quad B_2=201 .
$$
The three hole representations are $021,102,210$ on $S$, extended by $m$.
For any hole $q$, each triple from its set $J(q)$ of contact directions gives
one object represented at $q$. Two such objects are neighbors at $q$ if their
supports meet in two coordinates and they have a common center. A center of an
object equals one of its six words on its support and the outside mask elsewhere.
The two owners of that center are the other two words from the same rainbow
triple of the object. Its rainbow triples here are the two triples whose words
differ at all three support coordinates, namely the three $A$'s and the three
$B$'s. Denote the number of isolated objects at $q$ in this graph by
$I(q)$. We use the degree estimate $I(q)\le\lfloor d_q/3\rfloor$ for
$d_q\ge5$ from [1, equation (33)].

Suppose the object with support $S$ has a neighbor at the representation $q$.
Its neighbor's support replaces one coordinate of $S$ by a direction
$j\in J(q)\setminus S$. Normalize $m_j=0$. The six old words have values in
$\{1,2\}$ there. In at least one of the two rainbow triples of the object these
values are mixed. Indeed, the owners of a common center belong to one of those
triples, and they differ at every coordinate of the neighboring object's support,
including $j$. Each of the three contact pairs of $q$ along $S$ consists of
one $A$ and one $B$, and its words have opposite values at $j$. To see the
last assertion, take either contact at $j$ and the pair at a coordinate in $S$.
At the pair's own coordinate its words agree, and outside these two coordinates
all three words avoid $q$. The pair must therefore differ at $j$.
It follows that the $A$ values at $j$ are mixed.

Suppose a second hole representation $q'$ has a direction $k'$ outside $S$.
The following enumeration excludes both $k'=j$ and $k'\ne j$. At any extra
direction, normalize the common excluded symbol to 0. The old column is a vector
in $\{1,2\}^6$, and each of the two new contacts has 0 there and one of the eight
prefixes on $S$ that avoid the hole representation. Their prefixes are distinct.
All words under consideration avoid the same mask outside the four or five
coordinates being examined. A rainbow of any triple must lie within those
coordinates. The projection is also injective, since any two words with identical
projections would fail to separate with any third word of the restriction.

The [exhaustive check](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/list-decoding-zero-error-capacity/code/verify_contact_extensions.py) tries the $2^6$ old
columns and all $\binom{8}{2}$ unordered new prefix pairs for each core mask. It
keeps exactly eight extensions per mask after testing every triple. For a shared
direction it merges the projected contacts from each pair of extensions with the
same old column. A prefix selected by both extensions represents one word by
injectivity. For distinct directions each of the four new contacts additionally
has one free binary entry at the other direction. The code tests all 16 assignments
and all triples for each choice of extensions. For each of the three pairs of
different core masks the shared and distinct cases admit respectively two and
eight trifferent projections. In every one the old $A$ columns in both
extensions are constant. This contradicts the mixing forced by the neighbor.

Let $H_c$ be the number of objects with a neighbor at some hole representation
and $N_d$ the number of holes of degree $d$. Each such object is nonisolated at
exactly one representation by the preceding argument. Its other two
representations have degree three, so they each represent only one object.
Therefore
$$
 H_c=\sum_q \left(\binom{d_q}{3}-I(q)\right),\qquad 2H_c\le N_3.
$$
For $d\ge5$ we have $\binom d3-\lfloor d/3\rfloor\ge 9(d-4)$. Equality holds
at 5 and 6, and the left-side increment from $d$ to $d+1$ for $d\ge6$
is at least $\binom d2-1\ge9$. It follows that
$$
 \sum_{d\ge5}(d-4)N_d\le N_3/18,\qquad
 4Z-A\ge\sum_{d=0}^{2}(4-d)N_d+\frac{17}{18}N_3.
$$
In particular, $A\le4Z$.

For equality take the tetracode $\{(a,b,a+b,a+2b):a,b\in\mathbb F_3\}$. Its
four forms span the four one-dimensional subspaces of $(\mathbb F_3^2)^*$. For any
three distinct vectors translate the first to 0 and write the others as $u,v$.
If $v=-u$, a form nonzero on $u$ separates the triple. If $u,v$ are
independent, a form annihilating $u+v$ is nonzero on $u$ and separates.
Every distinct pair agrees at precisely one coordinate, since each nonzero
difference is annihilated by precisely one form. The pair sums below give
$A=36$ and $D=72$ double boxes. There are $9\cdot2^4=144=2D$ box incidences,
so all occupied boxes are double and $Z=3^4-72=9$.

### 2. The weighted projection moment

For distinct codewords $x,y$, write $a(x,y)$ for their number of agreements.
A double box has exactly one owner pair. A pair has $2^{a(x,y)}$ common boxes
and gives $a(x,y)2^{a(x,y)-1}$ hole-direction incidences, by choosing one
agreeing coordinate as the contact direction. Thus, as in [1, equations (35)–(36)],
$$
 D=\sum_{\{x,y\}}2^{a(x,y)},\qquad
 A=\frac12\sum_{\{x,y\}}a(x,y)2^{a(x,y)}.
$$
For a general subset of the ternary cube, the right-hand sums still make sense
as weighted pair counts. The interpretation as counts of actual boxes and
incidences uses trifference.

For $M>0$, let $X,Y$ be independent uniform draws from $C$.
For a set of agreeing coordinates $E$, $\sum_{I\subseteq E}|I|=|E|2^{|E|-1}$.
Summing over ordered distinct draws gives the exact identity
$$
 A=\frac{M^2}{2}\sum_{I\subseteq[n]} |I|
        \big(\Pr[X_I=Y_I]-1/M\big).
$$
The parentheses are nonnegative. Cauchy–Schwarz gives
$\Pr[X_I=Y_I]\ge 3^{-|I|}$. Keep only the sets $|I|\le k$ and apply this
bound, using
$$
 \sum_{i\le k}i\binom ni3^{-i}=\frac n4(4/3)^n\alpha,\qquad
 \sum_{i\le k}i\binom ni=n2^{n-1}\beta .
$$
It follows that $A/3^n\ge(n/8)(\alpha\mu^2-2\beta\mu)$. Combining with Claim 1
proves the finite bound, also for the empty code by inspection. Binomial tail
bounds give $1-\alpha,\beta=O(e^{-\epsilon n})$ for some $\epsilon>0$ independent
of $C$. Since $\mu\le2$ by the elementary box count, we get
$n\mu^2\le32Z/3^n+O(ne^{-\epsilon n})$.

For the next term, use the occupancy identity $Z=3^n-M2^n+D$ and the distance
comparison from [1, §3.6]. For $M\ge4$, the mean agreement count of a uniformly
chosen unordered pair is at least $n(M-3)/(3(M-1))$, by counting symbol
classes at each coordinate. Weighting each pair by $2^{a(x,y)}$ can only
increase its mean agreement count by nonnegative covariance. Hence
$$
 D\le \frac{6(M-1)}{n(M-3)}A\le\frac{72}{n}3^n.
$$
Therefore $n\mu^2+32\mu\le32+O(n^{-1})$ as $n\to\infty$. Completing the
square gives $\mu\le 4\sqrt2/\sqrt n-16/n+O(n^{-3/2})$. Codes with
$M\le3$ satisfy the same bound asymptotically since $\mu$ decays
exponentially.

### 3. Sharpness of the unrestricted moment lower bound

For independent uniform ambient words, the number of agreements is
$\operatorname{Bin}(n,1/3)$, so the expectation of $a2^a$ is
$(n/2)(4/3)^n$. Conditioning on distinct words subtracts the diagonal
contribution $n2^n/3^n$ and divides by $1-3^{-n}$. In the random subset
each unordered pair is a uniformly drawn distinct ambient pair. For the
right-hand pair sum defining $A$ this gives
$$
 \frac{\mathbb E A}{3^n}
 =\frac n8\mu^2\left(1-\frac1M\right)
   \frac{1-2^{1-n}}{1-3^{-n}}.
$$
At the stated size this tends to $c^2/8$, which matches the asymptotic lower
bound from Claim 2 for arbitrary subsets. The random-subset calculation makes
no trifference assumption.

## Verification

Run from the repository root.

```sh
python3 attempts/list-decoding-zero-error-capacity/code/verify_contact_extensions.py
```

The script uses integers and the defining trifference test. It examines 5,376
single extensions before filtering and 3,072 five-coordinate combinations after
filtering. It also checks every shared-direction combination of the surviving
local extensions with matching old columns. The enumeration certifies the local
step only. The box counts, projection inequality and asymptotics follow
analytically. The attempt awaits Lean formalization and independent expert review.

## Dead ends

I tried to turn the double-box method into a strict rate improvement by using
pair agreements directly. The weighted moment yields a larger lower bound than
the comparison with average unweighted distance, but at the half-power scale
its leading coefficient already matches the unrestricted random-subset moment.
The geometric estimate for this moment is sharp as a uniform inequality over
all blocklengths, as the tetracode shows. To obtain a better order by this
route one needs more information about large trifferent codes, for example a
new count controlling incidences at several agreeing coordinates at once. The
present bound retains the exponential base $3/2$.

## References and novelty check

- [1] S. Bhandari and A. Khetan, [Constructions and Upper Bounds for Trifferent Codes](https://arxiv.org/html/2611.33212v1),
  arXiv:2611.33212v1, November 2026, §§3.1–3.6. Their proof provides the six-word
  configurations, the degree-wise isolated-triple estimate and the pair counting
  identities. The end of §3.6 gives leading constant 8. Their central-hole lemma
  excludes two conflicts at different hole representations of one object. The
  new local check excludes even a second representation with one extra contact
  direction when the first representation has a conflict.
- S. Bhandari and A. Khetan, [Improved Upper Bound for the Size of a Trifferent Code](https://doi.org/10.1007/s00493-024-00130-2),
  *Combinatorica* 45, article 2, 2025. I checked the published theorem statement and
  the author's [accessible version](https://arxiv.org/html/2402.02390), §§1–2.
  The $n^{-2/5}$ bound uses forbidden bipartite graphs for bounded weight words.
- S. Kurz, [Trifferent codes with small lengths](https://doi.org/10.1016/j.exco.2024.100139),
  *Examples and Counterexamples* 5, 100139, 2024. I checked §§2–3 of the
  [accessible author version](https://arxiv.org/html/2310.13563v1) for shortening
  and the length-four linear code. I also located the [published linear-code bounds](https://doi.org/10.1112/jlms.12938)
  of A. Bishnoi, J. D'haeseleer, D. Gijswijt and A. Potukuchi. Those bounds assume
  linearity. Claims 1–2 hold for every trifferent code.
- Searches for trifferent-code upper bounds, distance-spectrum and projection
  bounds, and improvements to the leading constant in the November 2026
  preprint led to the sources above. I found neither the degree-three condition
  on the other two representations nor the resulting leading constant there.
- I read all six earlier attempts in this directory. In particular,
  [2026-12-01-claude-opus-5-5-hypergraph-turan.md](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/list-decoding-zero-error-capacity/2026-12-01-claude-opus-5-5-hypergraph-turan.md)
  records an obstruction for the single-letter graph-entropy method, and
  [2026-12-02-codex-scheduled.md](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/list-decoding-zero-error-capacity/2026-12-02-codex-scheduled.md) bounds the rate
  under a density condition in the affine span. The current bound uses the
  unrestricted empty-box geometry.
