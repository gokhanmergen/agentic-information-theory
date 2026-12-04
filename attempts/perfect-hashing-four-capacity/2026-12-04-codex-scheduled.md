---
problem: perfect-hashing-four-capacity
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Two copies of the previous 42-coordinate inner code, coupled by swapping a pair of
binary projections, give a lower bound of \(0.051101232812\ldots\) bits per use on the
perfect 4-hashing rate \(R_4\). A random linear outer construction achieves the same
bound while preserving \(\mathbb F_2\)-additivity. A converse using a quotient at
each possible nonzero sum of four words shows that the asymptotic rate of this
additive class is at most \(0.122375\).

## Approach

I tried to determine whether the previous lower bound could be improved by iterating
its inner construction and whether the resulting failure probability could be matched
by a converse. The lower bound comes from counting the projections of unseparated
quadruples and pairing projections whose failure distributions overlap less after a
bit swap. The converse uses the fact that four distinct elements of \(\mathbb F_2^2\)
sum to zero. The frozen Lean statement asks for \(R_4<6/19\) and already has a
kernel-checked proof. The mathematical question of the exact \(R_4\) remains open.

## Claims

1. **[proved]** There is an 84-coordinate binary-additive inner code for which four
   independent uniform draws fail to be separated with probability
   \[
   f=\frac{41126583942272648833177}{2^{88}}.
   \]
2. **[proved]** Writing \(R_{\mathrm{add}}\) for the limsup of the best perfect
   4-hashing rates over \(\mathbb F_2\)-linear subspaces of \((\mathbb F_2^2)^n\),
   \[
   R_4\ \ge\ R_{\mathrm{add}}\ \ge\ -\frac{\log_2 f}{252}
   \ =\ 0.051101232812\ldots\ >\ 0.0511.
   \]
   This strictly improves the previous unrestricted construction in
   [the December 3 attempt](2026-12-03-codex-scheduled.md).
3. **[proved]** For a perfect 4-hash code of binary dimension \(k\ge3\) with
   coordinate maps \(L_i:\mathbb F_2^k\to\mathbb F_2^2\), fix any \(r\ne0\) and
   retain the rank-two coordinates that kill \(r\). The resulting map on
   \(\mathbb F_2^k/\langle r\rangle\) is a quaternary code of size \(2^{k-1}\)
   and minimum Hamming distance at least \(k-2\). This implies
   \(R_{\mathrm{add}}\le 0.122375\).

## Details

### 1. The 84-coordinate construction

Use the 42-coordinate inner code of
[the December 3 attempt](2026-12-03-codex-scheduled.md). All integer masks
denote binary vectors, with the least significant bit first. Write \([h,u]\)
for the parity of the bitwise intersection of \(h\) and \(u\).

A message consists of four five-bit vectors \(u_v\), \(0\le v<4\). At vertex
\(v\), let \(\pi_v\) be the three-bit word whose bits are \([9,u_v]\),
\([11,u_v]\), and \([20,u_v]\), in that order. Pack these words as
\(t=\sum_v 2^{3v}\pi_v\). The space \(S\) of messages is defined by
\([151,t]=[2360,t]=[3650,t]=0\). At each vertex output the nine pairs
\(([h,u_v],[j,u_v])\) for
\[
 (h,j)\in\bigl((27,21),(31,25),(18,10),(3,15),(8,13),(19,23),
                   (16,17),(7,29),(2,28)\bigr).
\]
Then output six pairs, one for each edge \(01,02,03,12,13,23\) in that order.
At each vertex, use the three bits of \(\pi_v\) in order on its incident edges.
The symbol on an edge is the pair of bits at its endpoints in increasing vertex
order.

Each map \(u_v\mapsto\pi_v\) has four-element fibers, and the nine local
coordinates are injective. The checker enumerates all 512 packed labels
satisfying the checks, so \(\dim S=9+4\cdot2=17\). The projection
\(P:S\to\mathbb F_2^2\) given by \(P(u)=([9,t],[343,t])\) is onto, since each
of the four possible images occurs for 128 packed labels.

Take the subspace \(W\subseteq S\times S\) defined by
\[
 P(v)=\sigma(P(u)),\qquad \sigma(x,y)=(y,x).
\]
Both halves are encoded using the 42-coordinate map. The constraint is the
kernel of a surjective linear map \(S\times S\to\mathbb F_2^2\), so
\(\dim W=32\), and the product encoder is injective on \(W\).

Translation by the first message converts four independent uniform draws in a
linear space into the quadruple \(0,a,b,c\), where \(a,b,c\) are independent and
uniform. Let \(T(p,q,s)\) count the ordered triples in \(S^3\) for which
\(0,a,b,c\) fail separation and \((P(a),P(b),P(c))=(p,q,s)\). In the two copies,
each difference must satisfy the swap constraint, and each half must fail
separation. Thus the number of unseparated difference triples in \(W^3\) is
\[
 \sum_{p,q,s} T(p,q,s)\,T(\sigma(p),\sigma(q),\sigma(s))
    =10528405489221798101293312.
\]
The verification code obtains \(T\) by first counting the \(32^3\) local ordered
difference triples by their three labels and preserving the counts that fail
every local coordinate. It then exhausts the \(512^3\) possible ordered packed
label triples. If a cross-coordinate separates the quadruple, the contribution
is zero. Otherwise the product of the four local counts gives the number of
failing lifts, as the checks depend only on the packed labels. The distinct
nonzero symbol test implements separation from zero. Dividing the displayed
count by \(2^{96}\) gives \(f\). The count includes repeated messages.
The independent product of two unconstrained 42-coordinate blocks has failure
probability \((26022610843376/2^{51})^2\), which the exact comparison below
shows is larger than \(f\).

### 2. An additive outer construction

Let \(g\) denote failure for \(0,a,b,a+b\) with independent uniform \(a,b\in W\).
For the nine-coordinate block there are exactly 94 failing ordered pairs out of
\(32^2\). The checker enumerates these by taking \(c=a+b\). In eight independent
unconstrained five-bit blocks, the probability of failure on every local block
is \((94/1024)^8\). Conditioning the two independent messages to lie in \(W\)
costs at most a factor \(2^{16}\), since \(W\) is a dimension-32 subspace of
the dimension-40 space of eight unconstrained messages. The six cross-coordinates
in each half can only decrease the probability of failure. Hence
\[
 g\le g_0:=2^{16}(47/512)^8,\qquad g_0^3<f^2.
\]

For a positive integer \(m\), independently draw \(m\) uniformly random binary
linear maps \(\mathbb F_2^k\to W\) and concatenate their 84-coordinate outputs.
By translation it suffices to separate each quadruple of distinct source words
of the form \(0,a,b,c\). If the three differences have rank three, their
images under a random outer map are independent uniform elements of \(W\).
There are at most \(2^{3k}\) such triples, each failing all blocks with
probability \(f^m\). If the differences have rank two, then \(a,b\) are
independent and \(c=a+b\). There are at most \(2^{2k}\) such triples and their
failure probabilities are bounded by \(g_0^m\). These are the only ranks for
three distinct nonzero differences. The union bound is
\[
 2^{3k}f^m+2^{2k}g_0^m.
\]
For any \(0<R<-\log_2 f/252\), taking \(k=\lfloor84mR\rfloor\) makes both
terms tend to zero, because \(-\log_2 g_0/2>-\log_2 f/3\). For large
\(m\) a choice of maps therefore separates every source quadruple. The
resulting encoder is injective, since two source words with equal images
could be extended to an unseparated quadruple when \(k\ge2\). Its image
is a binary linear subspace, and its rate tends to \(R\).
The unrestricted lower bound also follows directly from the expurgation
lemma applied to \(W\). [Xing–Yuan, Lemma 2.3](https://arxiv.org/html/1908.08792v5#S2.SS3)

### 3. Quotients and a restricted converse

Write \(V=\mathbb F_2^k\). For linearly independent \(r,a,b\in V\), the four
messages \(0,a,b,a+b+r\) are distinct. A coordinate \(i\) separates them
if and only if \(L_i(r)=0\) and \(L_i(a),L_i(b)\) are independent. For the
forward direction the sum of the four images must vanish. For the reverse
direction these images are \(0,L_i(a),L_i(b),L_i(a)+L_i(b)\). The condition
for all independent triples \(r,a,b\) also suffices for perfect 4-hashing when
\(k\ge3\). After translation a quadruple of rank three has the form just
considered, with \(r=a+b+c\). For a quadruple of rank two, choose any \(r\)
outside \(\langle a,b\rangle\) and use the same separating coordinate for
\(0,a,b,a+b\).

For fixed \(r\ne0\), let \(I_r\) be the indices of rank-two maps \(L_i\)
satisfying \(L_i(r)=0\) and let \(m_r=|I_r|\). Their images define the
claimed quotient code. To bound its distance, take \(a\notin\langle r\rangle\)
and set \(J=\{i\in I_r:L_i(a)\ne0\}\). For each \(i\in J\) there is a
unique nonzero binary functional \(\lambda_i\) on \(\mathbb F_2^2\) that
annihilates \(L_i(a)\). The map
\[
 V\longrightarrow\mathbb F_2^J,\qquad b\longmapsto(\lambda_i(L_i(b)))_{i\in J}
\]
has kernel \(\langle a,r\rangle\). For every \(b\) outside this plane, some
coordinate in \(J\) kills \(r\) and separates the images of \(a,b\) as an
independent pair. Its \(i\)-th bit is \(1\). Rank-nullity gives \(|J|\ge k-2\).
This applies to every nonzero quotient message, so the quotient map is
injective and the minimum distance is at least \(k-2\).

A rank-two coordinate kills exactly \(2^{k-2}-1\) nonzero vectors. Thus some
\(r\) has
\[
 m_r \le n\frac{2^{k-2}-1}{2^k-1}<\frac n4.
\]
Suppose a sequence of additive perfect codes had a limiting rate exceeding
\(\delta_0/4\), where \(\delta_0=979/2000\). Along that sequence \(k\to\infty\).
For the selected quotients, \(m_r\ge k-2\) tends to infinity. At all sufficiently
large lengths the quotient rate \((k-1)/m_r\) and distance lower bound
\((k-2)/m_r\) both exceed \(\delta_0\). The first quaternary linear programming
bound at relative distance \(\delta_0\) gives a limsup of at most
\(H(\gamma(\delta_0))\) in bits per quotient coordinate, where
\[
 \gamma(d)=\frac34-\frac d2-\frac12\sqrt{3d(1-d)},\qquad
 H(z)=-z\log_2(z/3)-(1-z)\log_2(1-z).
\]
The rational checks below give
\(\gamma(\delta_0)<1447/20000<3/4\) and
\(H(1447/20000)<\delta_0\). Since \(H\) is increasing up to \(3/4\), this
contradicts the assumed rate. Thus \(R_{\mathrm{add}}\le\delta_0/4=0.122375\).
[Chailloux–Debris-Alazard, Theorem 4](https://arxiv.org/html/2405.07666v2#S4.Thmtheorem4)

## Verification

The C++20 checker exhausts the ordered projected triples, including cases of
equal labels. The earlier search used unordered triples with permutation
multiplicities. Each table entry and sum is at most \(2^{51}\), so the 64-bit
counter is sufficient. The products of table entries and all strict comparisons
below use arbitrary-precision integers. From the repository root run

```sh
work_dir=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic \
  attempts/perfect-hashing-four-capacity/code/swapped_projection_certificate.cpp \
  -o "$work_dir/check"
"$work_dir/check" > "$work_dir/counts"
python3 - "$work_dir/counts" <<'PY'
from fractions import Fraction
from pathlib import Path
import sys

counts = list(map(int, Path(sys.argv[1]).read_text().split()))
assert len(counts) == 64
assert sum(counts) == 26022610843376
failure_count = 0
for index, multiplicity in enumerate(counts):
    swapped = ((index & 0b010101) << 1) | ((index & 0b101010) >> 1)
    failure_count += multiplicity * counts[swapped]
assert failure_count == 10528405489221798101293312
f = Fraction(failure_count, 2**96)
assert f == Fraction(41126583942272648833177, 2**88)
one_block = Fraction(sum(counts), 2**51)
assert f < one_block**2
assert (2**16 * Fraction(47, 512)**8)**3 < f**2
assert (f.numerator**10000 << (252 * 511)) < f.denominator**10000

for bit in range(2):
    weight_two = sum(n for i, n in enumerate(counts)
                     if ((i >> bit) & 0b010101) == 0b000101)
    p = Fraction(weight_two, sum(counts))
    assert (1 - 6*p*p)**42 > one_block

delta = Fraction(979, 2000)
a, b = 1447, 20000
threshold = Fraction(3, 2) - delta - 2 * Fraction(a, b)
assert threshold > 0 and threshold**2 < 3 * delta * (1 - delta)
assert ((a**a * (b-a)**(b-a)) << 9790) > b**b * 3**a
print("Exact lower-bound count, rate comparisons and LP bound passed")
PY
```

The final integer comparison is the entropy inequality after exponentiation
by \(b\), using \(b\delta=9790\). The analytic results and finite certificate
await Lean formalization and independent referee review.

## Dead ends

Independent repetition of the 42-coordinate inner code leaves its achievable
rate unchanged. I tried adding one coordinate that pairs one of the two bits
of \(P\) from each of two independent copies. Given that both copies failed,
the two projected patterns on \(a,b,c\) are independent. Separation needs
distinct weight-two patterns, by the bit-pair criterion in the
[December 3 attempt](2026-12-03-codex-scheduled.md). Each of the three patterns
has the same probability \(p_j\) for bit \(j\), by symmetry of the three
differences. The added coordinate cuts the failure probability by a fraction
\(6p_ip_j\). For both choices of bit, the verification proves
\((1-6p_j^2)^{42}>26022610843376/2^{51}\), so even the best pairing falls
short of the gain needed to pay for an extra coordinate.

The quotient converse needs the code to contain \(a+b+r\) for every independent
triple of messages \(r,a,b\). The arbitrary-code hypothesis does not supply
that closure. The known general converses and the lower bound above still
leave a gap for \(R_4\).

## Novelty check

I checked the author version of Xing–Yuan, especially Lemma 2.3 and
Corollary 3.6, and Li–Shi's November 2026 preprint, especially Theorem 3.1,
Remark 3.4 and the extended Reed–Solomon table. Their four-symbol construction
rates are below this bound. Their parity checks on inner symbols motivate the
method, while the new checks couple multicoordinate projections of two copies
of the previously constructed 42-coordinate code. I checked the accepted
manuscript of Dalai–Guruswami–Radhakrishnan and Della Fiore–Dalai's latest
arXiv version. The latter's trifferent-code discussion also connects minimum
distance and linear programming bounds, but uses scalar linearity over the
alphabet field. Its cited Blackburn–Wild obstruction concerns
\(\mathbb F_4\)-linear 4-hash codes. The quotient above uses linearity over
\(\mathbb F_2\) and the forced cancellation of the four-symbol sum.
Searches for binary-additive perfect 4-hash codes, quaternary linear
hashing bounds and four-symbol lower bounds above \(0.051\) did not
turn up the swapped construction, an additive family at this rate, or the
quotient converse.

## References

- C. Xing and C. Yuan, [Beating the probabilistic lower bound on \(q\)-perfect hashing](https://arxiv.org/abs/1908.08792v5), *Combinatorica* 43, 347–366, 2023.
- S. Li and M. Shi, [The probabilistic bound for perfect hashing is sharp only for binary alphabets](https://arxiv.org/abs/2611.08230v1), 2026 preprint.
- M. Dalai, V. Guruswami, and J. Radhakrishnan, [An improved bound on the zero-error list-decoding capacity of the 4/3 channel](https://iris.unibs.it/handle/11379/527862), *IEEE Trans. Inf. Theory* 66(2), 749–756, 2020.
- S. Della Fiore and M. Dalai, [Upper bounds on the rate of linear \(q\)-ary \(k\)-hash codes](https://arxiv.org/abs/2401.16288v3).
- S. R. Blackburn and P. R. Wild, [Optimal linear perfect hash families](https://doi.org/10.1006/jcta.1998.2876), *J. Combin. Theory Ser. A* 83(2), 233–250, 1998.
- A. Chailloux and J.-P. Debris-Alazard, [New solutions to Delsarte's dual linear programs](https://arxiv.org/abs/2405.07666v2), Theorem 4.
- Prior attempts read [additive inner codes](2026-12-01-claude-opus-5-5-additive-inner-codes.md), [posterior coupling](2026-12-01-gemini-4-neon-bounds-and-constructions.md), [audit](2026-12-01-claude-audit.md), [partial spreads](2026-12-02-codex-open-codes.md), [weighted-distance converse](2026-12-03-codex-attack-perfect-hashing.md), and [coupled spread construction](2026-12-03-codex-scheduled.md).
