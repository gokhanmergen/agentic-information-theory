---
problem: perfect-hashing-four-capacity
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Replacing one of the four nine-coordinate encoders in each block of the
December 5 construction raises the unrestricted perfect 4-hashing lower bound
to about $0.0511110528861$ bits per channel use. Exact integer inequalities
certify the gain of about $6.69\cdot 10^{-11}$ bits per use.
The minimum length $\ell_5$ for a perfect 4-hash code of binary dimension
five lies between 22 and 26, improving both endpoints of the previous
interval $[20,27]$. An independent checker verified a propositional
certificate for the lower endpoint.

## Approach

I tried to improve achievability by reducing the four-draw failure probability
in the known concatenation. The total failure count of a single block can
stay constant even when its counts conditional on three exposed bits change.
The coupling in [the December 5 attempt](2026-12-05-codex-scheduled.md)
uses those conditional counts. For the converse I pursued the
dual-hyperplane characterization in
[the December 7 attempt](2026-12-07-codex-scheduled.md). It gives exact
constraints at finite binary dimension, where binary addition determines
which coordinates can separate a quadruple. The existing Lean statement
$R_4<6/19$ has a kernel-checked proof. The unrestricted value of $R_4$ remains
open.

## Claims

1. **[proved]** An explicit binary-additive inner encoder yields
   $$
   R_4\ge R_{\rm add}\ge \frac{1380-\log_2 F_{\rm new}}{3780}
   >\frac{351044}{1817\cdot3780}
   >\frac{1380-\log_2 F_{\rm old}}{3780}.
   $$
   Here $R_{\rm add}$ restricts the capacity to binary-linear subspaces of
   $(\mathbb F_2^2)^n$. The new rate bound is approximately
   $0.0511110528861007$, and the previous one was approximately
   $0.0511110528191563$.
2. **[proved]** The minimum length of a binary-additive perfect 4-hash
   code of binary dimension five satisfies $22\le\ell_5\le26$.
   The proof of the lower bound uses a finite unsatisfiability certificate.
   The upper bound uses an explicit encoder with every quadruple checked.

## Details

### 1. A replacement in the cyclic construction

Take the length-42 encoder specified in
[the December 3 attempt](2026-12-03-codex-scheduled.md), with the three
exposed masks $(9,343,516)$ on the packed twelve-bit label as in the
December 5 construction. Change only vertex 0, replacing its nine
pairs of coordinate masks by
$$
(15,22),(6,10),(3,17),(8,21),(5,26),(7,19),(4,24),(9,23),(11,16).
$$
At vertex 0 use label masks $(1,2,13)$ in order in place of $(9,11,20)$.
Every integer mask denotes a binary vector with its least significant
bit first. A bit output is the parity of the bitwise intersection of
the mask with the message. The packed label uses the new vertex-0
bits in the same positions as the old ones. The six edge coordinates,
linear checks on the labels, and 1,260-coordinate grouping of the
December 5 encoder use the same formulas on the resulting labels.

The counter verifies that the local replacement is injective and
has four messages per label. All assignments to the twelve label bits
therefore have the same number of lifts, as before. The legal labels
and their three exposed masks depend only on the packed label, so the
modified code has the same dimension $460$. Translation by the first
word reduces four independent draws to $0,a,b,c$ with three
independent uniform differences. For fixed labels on these differences,
each edge contributes an exact separation test. If every edge fails,
multiply the four local failure counts at those labels to count the
remaining choices. Both 42-coordinate encoders have total failure
count $26022610843376$ out of $2^{51}$, but 336 of the 512 counts indexed
by the three exposed difference patterns change.

Use $N(i,j,k)$ for the resulting integer count indexed by the respective
three-bit patterns of the three exposed binary bits, as in the
December 5 attempt. All pattern additions below are binary. The counts
for a pair, a triangle of pairs, and the transfer along one edge of the
five-cycle are
$$
\begin{aligned}
P(c,d)&=\sum_{i,j}N(i,j,c)N(j,i,d),\\
B(i,j,k)&=P(i,i+j)P(j,j+k)P(k,k+i),\\
K(x,y)&=\sum_z B(x+y,z,x+z).
\end{aligned}
$$
These contractions count lifts on disjoint blocks conditional on the
shared labels. In particular, summing over the cyclic sequence of five
shared patterns gives $F=\operatorname{tr}(K^5)$ unseparated ordered
triples. Their probability is $f=F/2^{1380}$. The script computes the
trace both by integer matrix multiplication and by direct summation over
all $8^5$ cyclic sequences. For the new and old failure counts it checks
$$
 F_{\rm new}^{1817}<2^{1380\cdot1817-351044}<F_{\rm old}^{1817}.
$$

Xing and Yuan's concatenation lemma gives rate $-\log_2(f)/3780$ in the
unrestricted class. The same rate is attainable with binary-additive
outer codes. Following the December 5 proof, take independent uniform
binary linear maps from a common outer message space to the inner space.
Three independent differences fail on a block with probability $f$.
Three distinct nonzero differences of rank two are of the form
$a,b,a+b$. The exact count of failures on pairs $a,b$ in either kind of
nine-coordinate vertex is 94 out of $32^2$. The inner constraints
condition two independent draws from the original 600-bit space to
lie in its 460-bit subspace, so the rank-two failure probability is at
most $g_0=2^{280}(47/512)^{120}$. The integer check gives $g_0^3<f^2$.
For $m$ blocks and outer dimension $h$, the union bound is
$2^{3h}f^m+2^{2h}g_0^m$. It tends to zero at every positive rate
$h/(1260m)$ strictly below $-\log_2(f)/3780$. Separation for all four
distinct outer messages implies injectivity once $h\ge2$.

### 2. The length bounds in binary dimension five

Let $V=\mathbb F_2^5$ be the message space. Discard coordinates of rank
less than two and keep one copy of each two-dimensional image of the
dual coordinate map. This preserves the ability to separate four
messages because separation by a rank-two map depends only on its
kernel. Refer to a two-dimensional subspace of $V^*$ as a line.

For each nonzero $r\in V$, write $H_r=r^\perp$. A family of selected
lines gives a perfect encoder exactly when, in every $H_r$, every
test line $Q\subset H_r$ is disjoint apart from zero from some selected
line contained in $H_r$. Indeed, an independent triple $r,a,b$
requires separation of $0,a,b,a+b+r$. All four output symbols sum to
zero, so a separating map must kill $r$. Its images of $a,b$ must be
independent, which is equivalent to its dual line being disjoint
from $Q=\langle r,a,b\rangle^\perp$. Every test line occurs this way.
The remaining translated quadruples are $0,a,b,a+b$ with $a,b$
independent. A witness for any $r$ outside their span also separates
this quadruple. An encoder that separates all these quadruples is
injective.

**Local constraints.** For any nonzero point $p\in H_r$, at least three
selected lines of $H_r$ must avoid $p$. If at most two avoid it, their
images in the three-dimensional quotient $H_r/\langle p\rangle$ share
a nonzero point in the two-line case. For one line choose a nonzero
point on its image, and for zero lines choose any nonzero point.
Its preimage is a test line through $p$ meeting every selected line.
Thus $m_r$, the local number of selected lines, is at least four,
and if $m_r=4$ the selected lines are pairwise skew.

**Symmetry.** Each selected line occurs in seven hyperplanes. When
the total number $s$ of selected lines is at most 22, some hyperplane
$H$ has exactly four since $7s<5\cdot31$. Up to a change of basis
these four skew lines are the lines with nonzero point sets
$\{1,2,3\}$, $\{4,8,12\}$, $\{5,10,15\}$, $\{7,9,14\}$
in the four-bit hyperplane $H$. To see transitivity, use the first
two lines as complementary summands, with the third the graph of
the identity after choosing bases. The fourth is the graph of
a map $T$ for which both $T$ and $T-I$ are invertible. The two
possibilities in $\operatorname{GL}(2,2)$ are the three-cycles on the
three nonzero vectors, and they are conjugate. The graph of $T^2$
is the remaining line $L$ of a five-line spread. Simultaneous
application of $T$ to the two summands fixes all five lines and
permutes the nonzero points of $L$ transitively.

There must also be a selected line outside $H$ through a point of
$L$. The three three-dimensional subspaces $U\subset H$ containing
$L$ contain none of the four selected lines in $H$. For each $U$
the two hyperplanes other than $H$ through $U$ need at least eight
selected lines in total. A selected line outside $H$ lies in exactly
one of these two hyperplanes if its point in $H$ belongs to $U$,
and lies in neither otherwise. If no selected line outside $H$
met $L$, each of the $s-4$ outside lines could contribute to only
one of the three counts. This would require $s-4\ge24$.
We can therefore normalize a selected outside line to
$\{6,16,22\}$. First use the transitive action on $L$ to put its
point in $H$ at the least nonzero point $6$ of the canonical $L$,
then send an outside vector of that line to $16$ by a linear map
fixing $H$ pointwise.

**Point degrees and finite certificate.** Put $d_p$ equal to the number
of chosen lines through the point $p\in V^*\setminus\{0\}$ and use
$e_r=m_r-4\ge0$. Every line through $p$ contributes seven and every
line avoiding $p$ contributes three to $\sum_{r:p\in H_r}m_r$.
There are 15 hyperplanes through $p$, so
$$
3s+4d_p-60=\sum_{r:p\in H_r}e_r
    \le\sum_r e_r=7s-124,
\qquad d_p\le s-16.
$$
The script uses 155 Boolean line-selection variables. The clauses
impose the dual tests, the symmetry normalization, and the necessary
local cardinality and point-degree bounds above. Any perfect encoder
of length at most 21 would give a satisfying assignment. CaDiCaL
produces binary DRAT refutations for the formulas at lengths 20 and
21. The length-21 formula has 12,769 variables and 34,412 clauses.
DRAT-trim checks its refutation, which excludes all lengths at most 21.

For the upper bound, the 26 mask pairs in the script specify the
encoder explicitly. Direct checking finds that its 32 words are
distinct and every one of the 35,960 four-subsets is separated. A
separate enumeration checks all 1,085 dual flags.

## Verification

Run from the repository root. The projection comparison requires
a C++20 compiler and Python 3. The finite witness uses only Python 3.

```sh
out=$(mktemp -d)
src=attempts/perfect-hashing-four-capacity/code
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic \
    "$src/swapped_projection_certificate.cpp" -o "$out/count"
"$out/count" > "$out/old-2"
"$out/count" --three-bit > "$out/old-3"
"$out/count" --alternate-three-bit > "$out/new-3"
python3 "$src/cyclic_projection_certificate.py" "$out/old-2" "$out/old-3" "$out/new-3"
python3 "$src/check_additive_length5.py"
```

The following uses `python-sat==1.9.dev26` and DRAT-trim at
`2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. It generates and independently
replays the length-21 certificate. The generated proof occupies about 751 MB.
[DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)

```sh
python3 "$src/check_additive_length5.py" --exclude-length 21 \
    --cnf "$out/length21.cnf" --proof "$out/length21.drat"
drat-trim "$out/length21.cnf" "$out/length21.drat"
```

The checker reported `s VERIFIED`. The SHA-256 of the replayed CNF
was `d55fc05e6e5d16077cd64ba8e9555fa84ed43f314fad74867aa48e5d0ba069d1`.
The proof SHA-256 was
`db366760f5bed0840c81d6ee8691668b7c95196da07e2a38b8c5c055106c8e6a`.
The new results await referee review. The exact calculations above
are separate from the frozen Lean benchmark.

## Dead ends

Using independent copies of the replacement block alone gives exactly
the old 42-coordinate rate. Its advantage appears only after conditioning
and coupling exposed patterns. Directly identifying all three exposed
bits between two original blocks gave a worse rate than their existing
two-bit coupling. On the converse side, the hyperplane test relies on
the presence of $a+b+r$ for every independent choice of $r,a,b$.
An unrestricted code supplies no such closure. The finite bounds leave
lengths 22 through 25 undecided.

## Novelty check and references

I checked Lemma 2.3 and Corollary 3.6 of Xing–Yuan's author version,
Section IV of the accepted Dalai–Guruswami–Radhakrishnan manuscript,
and Table 3 of Li–Shi's November 2026 preprint. The published lower
bound there is $0.0495860874315\ldots$. The accepted upper-bound
manuscript states $0.31478$ in Theorem 6 and reports the numerical
value $0.31477$ in the abstract and at the end of Section IV. The new
lower bound improves the December 5 construction at the same length
of 1,260 coordinates. Both constructions build on the original
32-word partial-spread encoder.
[32-word encoder](code/inner-codes-opus55/codes/A9_32.txt) ·
[Xing–Yuan](https://arxiv.org/html/1908.08792v5#S3) ·
[Dalai–Guruswami–Radhakrishnan](https://iris.unibs.it/bitstream/11379/527862/7/DGR-TIT-accepted.pdf) ·
[Li–Shi](https://arxiv.org/html/2611.08230v1#S7)

I checked the classification of nine-line partial spreads in
$\mathrm{PG}(4,2)$ as background for varying the nine-coordinate
encoders. The finite converse uses a family of lines inside every
hyperplane with no common transversal. Plane-blocking sets instead
require each projective plane to contain a selected line.
The sources on field-linear hashing, line transversals, and
plane-blocking sets do not supply the binary-additive dimension-five
bounds. Searches for binary-additive quaternary perfect hash families,
finite perfect 4-hash lengths, and line families in $\mathrm{PG}(4,2)$
did not locate the two new finite endpoints.
[Gordon–Shaw–Soicher](https://webspace.maths.qmul.ac.uk/l.h.soicher/partialspreads/PG42new.pdf) ·
[Della Fiore–Dalai](https://arxiv.org/html/2505.05239v1#S3) ·
[Fancsali–Sziklai](https://arxiv.org/abs/1402.4028) ·
[Kovács–Nagy–Szabó](https://arxiv.org/abs/2410.07937)

Other prior attempts consulted include
[posterior resampling](2026-12-01-gemini-4-neon-bounds-and-constructions.md),
[additive inner-code search](2026-12-01-claude-opus-5-5-additive-inner-codes.md),
[the December 1 audit](2026-12-01-claude-audit.md),
[the partial-spread count](2026-12-02-codex-open-codes.md),
[the weighted-distance converse](2026-12-03-codex-attack-perfect-hashing.md),
[the two-block coupling](2026-12-04-codex-scheduled.md),
and [the literature and Lean scope audit](2026-12-05-sol-lit-audit.md).
