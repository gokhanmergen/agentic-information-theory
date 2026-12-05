---
problem: perfect-hashing-four-capacity
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

A binary-additive construction raises the lower bound on the unrestricted perfect
4-hashing rate from $0.051101232812\ldots$ to $0.051111052819\ldots$ bits
per coordinate. In the opposite direction, a counting argument in the dual
message space lowers the upper bound for binary-additive codes from
$0.122375$ to $0.12077$. The exact unrestricted rate remains open.

## Approach

The exact-capacity question calls for matching an achievability construction
with a converse for arbitrary codes. I tried using the sum of four messages
both to construct the code and to find a short quotient code inside any
candidate extremizer. The sum is available as a message for an additive code.
For an arbitrary code it can lie outside the code, which obstructs the converse.
On the construction side, passing three binary projections between small blocks
allows an exact comparison of different constraints on the four-message sum.

## Claims

1. **[proved]** A binary-linear inner encoder of dimension 460 and length 1,260
   has four-draw failure probability $f=2^{-1380}\operatorname{tr}(K^5)$,
   where the integer matrix $K$ is specified below. It yields
   $$
       R_4\ge R_{\rm add}\ge -\frac{\log_2 f}{3780}
       >\frac{175039}{3424680}>0.0511110527 .
   $$
   Here $R_{\rm add}$ restricts the limsup to binary-linear subspaces of
   $(\mathbb F_2^2)^n$.
2. **[proved]** Let $n$ rank-two binary maps from a $k$-dimensional
   message space to $\mathbb F_2^2$ have jointly trivial kernel, with $k\ge2$.
   Write $D$ for the largest minimum number of nonzero coordinate
   functionals needed to sum to a dual vector. Some nonzero message vanishes
   on at most $(n-D)/4$ coordinates, and
   $$
        2^k\le\sum_{j=0}^D {n\choose j}3^j .
   $$
3. **[proved]** For binary-additive perfect 4-hashing, $R_{\rm add}\le0.12077$.

## Details

### 1. A finite construction and its exact failure probability

Use the 42-coordinate encoder on a 17-dimensional binary space $S$ specified
in the [December 3 construction](2026-12-03-codex-scheduled.md). Its message
contains four five-bit words, with three parity checks on their packed 12-bit
label $t$. Each vertex emits nine quaternary symbols, and six further symbols
come from the edges. Write $[h,t]$ for the bitwise dot product over
$\mathbb F_2$. Retain the three bits
$$
           (A,B,C)=([9,t],[343,t],[516,t]).
$$
They are independent. The finite checker counts 64 of the 512 allowed packed
labels at each of their eight values. Each packed label has the same number of
lifts to $S$.

Translate a quadruple by its first word. For independent uniform draws this
leaves $0,a,b,c$ with three independent uniform differences. A *pattern*
is the three-bit value of a single binary functional on $(a,b,c)$. For
patterns $i,j,k\in\mathbb F_2^3$, let $N(i,j,k)$ count ordered difference
triples that fail all 42 coordinates and have these patterns at $A,B,C$,
respectively. It includes triples with repeated entries. The local counter
exhausts the nine-coordinate vertex triples, then the $512^3$ packed label
triples, weighting each by its failing lifts if its six edge symbols also fail.
The counts sum to $26022610843376$.

Build up the encoder using the following linear maps. The free bits in each
description refer to a single message. In the count, the same formulas act on
three-bit patterns by componentwise addition.

- In a pair of 42-coordinate blocks, prescribe their three labels as
  $(i,j,c)$ and $(j,i,d)$. Take $i,j$ free in the pair and expose
  $c,d$ for later constraints. The pair has dimension $2\cdot14+4=32$.
  For fixed exposed patterns its failing lift count is
  $$
    P(c,d)=\sum_{i,j}N(i,j,c)N(j,i,d).
  $$
- In a triangle of three such pairs, prescribe the exposed bits as
  $(i,i+j),(j,j+k),(k,k+i)$. Each choice of $i,j,k$ has $2^{90}$
  message lifts since each pair has 30 internal free bits. The triangle has
  dimension 93 and conditional failing lift count
  $$
     B(i,j,k)=P(i,i+j)P(j,j+k)P(k,k+i).
  $$
- Arrange five triangles around a cycle. Give triangle $t$ labels
  $(x_t+x_{t+1},z_t,x_t+z_t)$, with $t$ modulo five. The five
  $x_t$'s and five $z_t$'s are independent bits. The three labels recover
  $z_t,x_t,x_{t+1}$ by linear inversion. The triangle labels are recoverable
  from the exposed bits, and each original encoder is injective. This gives
  $5\cdot90+10=460$ message bits at length $5\cdot3\cdot2\cdot42=1260$.
  For fixed neighboring patterns the count is
  $$
     K(x,y)=\sum_z B(x+y,z,x+z).
  $$

The conditional products are valid because the internal choices belong to
disjoint blocks once their labels are fixed. Summing the product of the five
matrix entries over the shared $x_t$ patterns gives the trace in Claim 1.
The checker proves $2^{175039}f^{906}<1$ by integer arithmetic.

For completeness, let $g$ be the probability of failure of a random affine
plane configuration $0,a,b,a+b$ for independent uniform $a,b$ in the
inner message space. The nine-coordinate encoder on five-bit words fails on
94 of its $32^2$ ordered pairs, as checked by the local counter. Before
imposing any checks there are 120 such independent vertex encoders. The final
message subspace has codimension $600-460=140$. Conditioning both differences
to lie there increases an event probability by at most $2^{280}$. Failure
on all coordinates requires failure on every vertex, giving
$$
       g\le g_0=2^{280}(47/512)^{120},\qquad g_0^3<f^2.
$$
The last comparison is exact. For $m$ outer blocks take independent uniform
linear maps from $\mathbb F_2^h$ to the 460-bit space. Three linearly
independent differences have failure probability $f^m$. Three distinct
nonzero differences of rank two form $a,b,a+b$ and fail with probability
at most $g_0^m$. The union bound is $2^{3h}f^m+2^{2h}g_0^m$. With
$h=\lfloor1260mR\rfloor$ it tends to zero for every positive
$R<-\log_2(f)/3780$. Separating every quadruple also gives injectivity for
$h\ge2$. This proves the rate bound for additive codes and hence for all
codes. It uses the rank split of the [December 4 attempt](2026-12-04-codex-scheduled.md).

### 2. A nonzero message with few zero coordinates

Let $L_i:V\to\mathbb F_2^2$ be the coordinate maps and let
$E_i=\operatorname{im} L_i^*\subset V^*$. Each $E_i$ is a plane
with three nonzero elements. Their union spans $V^*$ by the joint kernel
hypothesis. Choose a vector whose shortest expression as a sum from these
nonzero elements has maximum length $D$, and write the summands as
$h_1,\ldots,h_D$.

These summands are independent, since a dependency could be removed. No sum
of two or more of them belongs to any $E_i\setminus\{0\}$, since it could
be replaced by one term. In particular a shortest expression uses at most one
summand from each coordinate plane. Counting possible supports and choices of
one of three functionals on each support coordinate gives the ball bound in
Claim 2, including for repeated planes.

On the nonempty affine slice $h_j(r)=1$ for every $j$, average
$$
   4\,\#\{i:L_i(r)=0\}
      =n+\sum_{i=1}^n\sum_{h\in E_i\setminus\{0\}}(-1)^{h(r)}.
$$
Every character outside the span of the $h_j$'s has average zero. Inside
that span the only functionals in the sum are the chosen $h_j$'s, whose
characters are all $-1$. Each occurs at least once, including multiplicity
if several planes contain it. Some $r$ on the slice therefore has at most
$(n-D)/4$ zero coordinates. Since $D\ge1$, that $r$ is nonzero.

### 3. The additive converse

In a perfect additive code of dimension $k\ge3$, discard the coordinates
of rank less than two. Each separating coordinate survives, so the punctured
encoder remains perfect and injective. Its rate can only increase. Write
$n$ for the resulting length.

Fix a nonzero $r$ and keep only the $m_r$ coordinates killing $r$.
These induce a quaternary code on $V/\langle r\rangle$ of binary dimension
$k-1$ and distance at least $k-2$, by Claim 3 of the December 4 attempt.
Here is the argument. For $a\notin\langle r\rangle$ and
$b\notin\langle a,r\rangle$, the messages $0,a,b,a+b+r$ must be
separated. The sum of four distinct quaternary symbols is zero in
$\mathbb F_2^2$, forcing $L_i(r)=0$ there. Furthermore
$L_i(a),L_i(b)$ are independent. On each retained coordinate with
$L_i(a)\ne0$, the binary functional $b\mapsto\det(L_i(a),L_i(b))$
vanishes on $\langle a,r\rangle$. The common kernel of these functionals
is exactly that plane by separation, so there are at least $k-2$ of them.
This bounds the weight of every nonzero quotient message.

Put $H(u)=-u\log_2(u/3)-(1-u)\log_2(1-u)$, the quaternary ball entropy
in bits. Use $x=0.01301$, $d=0.48943$ and $R_0=0.12077$. If a
sequence of codes had limiting rate strictly above $R_0$, it would have
$D>xn$ eventually. Indeed the ball up to $\lfloor xn\rfloor$ has size
at most $2^{nH(x)}$, by expanding $(1+3t)^n$ at
$t=x/(3(1-x))<1$, and $H(x)<R_0$.
Claim 2 gives a choice with $m_r\le(1-x)n/4$.
As $4R_0/(1-x)>d$, both the quotient rate $(k-1)/m_r$ and its relative
distance lower bound $(k-2)/m_r$ eventually exceed $d$.
Its lengths tend to infinity since $m_r\ge k-2$.

The first quaternary linear programming bound at fixed distance $d$
upper bounds the limiting rate in bits by
$$
 H(\gamma(d)),\qquad
 \gamma(d)=\tfrac34-\tfrac d2-\tfrac12\sqrt{3d(1-d)}.
$$
Here $\gamma(d)<0.07237$ and $H(0.07237)<d$, as verified by squaring a
positive rational and exponentiating the entropy inequality. Since $H$ is
increasing up to $3/4$, this contradicts the quotient rate. This argument
also applies to subsequences attaining the limsup.
[Chailloux and Debris-Alazard, Theorem 4](https://arxiv.org/html/2405.07666v2#S4.Thmtheorem4)

## Verification

Run from the repository root with Python 3.10 or newer and a C++20 compiler.

```sh
work_dir=$(mktemp -d)
src=attempts/perfect-hashing-four-capacity/code
c++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic \
    "$src/swapped_projection_certificate.cpp" -o "$work_dir/count"
"$work_dir/count" > "$work_dir/old"
"$work_dir/count" --three-bit > "$work_dir/new"
python3 "$src/cyclic_projection_certificate.py" "$work_dir/old" "$work_dir/new"
```

The 512 new counts marginalize to all 64 previous counts. Matrix multiplication
and direct enumeration of the $8^5$ cycle patterns agree. The decimal rate
in the output is for display. The claimed lower bound, the affine-plane
comparison and the three upper-bound inequalities use integers or rationals.
A separate finite check exhausts 7,161 spanning multisets of coordinate planes
in dimensions three and four at the lengths specified in the script. The
arguments above cover all dimensions. The results await independent review
and Lean formalization. The frozen Lean statement $R_4<6/19$ already has
a kernel-checked proof.

## Dead ends

Giving each triangle an independent set of labels yields
$0.051110014438\ldots$ by the same outer construction. Repeating that block
independently raises its failure probability to the corresponding power and
preserves its rate. The five-cycle couples those labels while keeping an
eight-state count. In the other direction, averaging uniformly over $r$
only yields a quotient of length roughly $n/4$. Selecting an affine slice
in the dual argument saves a positive fraction of $n$. An arbitrary
four-hash code need not contain $a+b+r$, so that quotient proof supplies
no unrestricted upper bound.

## Novelty check and references

Xing and Yuan's Corollary 3.6 gives $0.049586\ldots$ by concatenating
an extended Reed–Solomon inner code. Li and Shi's Table 3 recovers their
four-symbol count. I checked both author versions and searched for perfect
4-hashing with cyclic inner codes, transfer matrices and binary-additive
quaternary rate bounds. I found no earlier instance of these cyclic parity
constraints or a higher four-symbol lower bound. The improvement here is over
the repository's stronger December 4 construction.
[Xing and Yuan, *Combinatorica* (2023)](https://arxiv.org/html/1908.08792v5#S3) ·
[Li and Shi, November 2026 preprint, §7](https://arxiv.org/html/2611.08230v1#S7)

Crowston, Gutin, Jones, Kim and Ruzsa use a shortest dual-vector expression
to find generators with no nontrivial subset sum in their generator set.
Their Remark 2 supplies this ingredient. Claim 2 counts choices within
coordinate planes and applies the character identity for quaternary zeros.
The application to the four-hash quotient strengthens the earlier additive
converse. Della Fiore and Dalai consider linearity over the alphabet field.
[Crowston et al., Remark 2](https://arxiv.org/pdf/1002.0286#page=6) ·
[Della Fiore and Dalai, §III](https://arxiv.org/html/2505.05239v1#S3)

Prior attempts consulted include the
[additive inner codes](2026-12-01-claude-opus-5-5-additive-inner-codes.md),
[posterior coupling](2026-12-01-gemini-4-neon-bounds-and-constructions.md),
[proof audit](2026-12-01-claude-audit.md),
[partial spreads](2026-12-02-codex-open-codes.md),
[weighted-distance converse](2026-12-03-codex-attack-perfect-hashing.md),
[42-coordinate construction](2026-12-03-codex-scheduled.md) and
[84-coordinate construction and quotient converse](2026-12-04-codex-scheduled.md).
