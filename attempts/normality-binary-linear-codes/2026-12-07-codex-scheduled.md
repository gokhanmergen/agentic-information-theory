---
problem: normality-binary-linear-codes
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For each fixed width of the rectangular Gale–Berlekamp code, I give an explicit threshold beyond which the coordinate norm and twice the covering radius have the same increment over a full batch of column patterns. For even widths at least four, the centered coordinate norm has least eventual period equal to the number of patterns. The signed-cut reduction and an exact integer check prove every coordinate of the cut code of $K_{7,r}$ acceptable for every positive $r$ except $r=26$, which the check leaves open.

## Approach

For general binary linear codes, I tried to turn a pair of pinned covering witnesses into one ordinary received word whose distance from the code would exceed the covering radius. In sign coordinates this asks whether an integral shift balancing the two pinned maxima can be encoded by the available generator columns. There need not be an available column with the required effect. In complete bipartite cut codes, fixing the row signs and optimizing the column signs expresses the problem as a convolution. A batch of every column pattern adds a constant to all row objectives. Inverting the convolution gives an explicit bound on how negative a count can be in a relaxed optimization. At width seven, parity and Walsh congruences rule out pinned witnesses even though a mean comparison alone leaves some candidates.

## Claims

1. **[proved]** Write $R_{d,r}$ and $N_{d,r}$ for the covering radius and common coordinate norm of the cut code of $K_{d,r}$, with $d\ge2$. Put $q=2^{d-1}$ and $\mu=\mathbb E|S_d|$ for a sum $S_d$ of $d$ independent uniform signs. The threshold $T_d$ in Section 2 is explicit and finite. For $r\ge T_d$,
   $$
   2R_{d,r+q}=2R_{d,r}+q(d-\mu),\qquad
   N_{d,r+q}=N_{d,r}+q(d-\mu).
   $$
   Thus the normality question at each fixed width reduces to finitely many values of $r$.
2. **[proved]** For even $d\ge4$, $N_{d,r}\le r(d-\mu)$, with equality exactly when $q$ divides $r$. Consequently $q$ is the least eventual period of $N_{d,r}-r(d-\mu)$.
3. **[proved]** Every coordinate of the cut code of $K_{7,r}$ is acceptable for all positive $r\ne26$. The proof uses Bowlin's published covering-radius formula and an exact finite integer computation for the remaining constraints.

## Details

### 1. Two optimizations

In a binary cut code, a codeword has sign $s_i t_j$ on edge $ij$ for row and column vertex signs $s_i,t_j\in\{\pm1\}$. Against a received signing $\sigma$, the Hamming distance is half the number of edges minus half the energy $\sum_{ij}\sigma_{ij}s_it_j$. The edge coordinates are equivalent by automorphisms. Fix the distinguished edge at the first row and first column. Use column sign changes to normalize the top entry of every column to $+1$, and row sign changes to normalize the whole distinguished column to $+1$. These operations translate the received word by a codeword, which preserves both the distance to the code and the sum of the two pinned distances. The unpinned optimization needs only the top-entry normalization. Simultaneous reversal of every vertex sign allows the top row sign to be fixed at $+1$.

Let $G=\mathbb F_2^{d-1}$. For $x\in G$ define $B(x)=d-2\operatorname{wt}(x)$ and $K(x)=|B(x)|$. Then $\sum_x K(x)=q\mu$. A column with normalized pattern $a$ contributes $K(x+a)$ to the optimized energy. Let $n_a$ be the multiplicity of $a$ among the columns under optimization, and put $H_n(x)=\sum_a K(x+a)n_a$. The minimal unpinned peak is
$$
 U_r=\min_{n\in\mathbb Z_{\ge0}^{G},\,\sum n_a=r}\max_x H_n(x),
 \qquad 2R_{d,r}=dr-U_r.
$$
For the norm, let $n$ describe the remaining $r-1$ columns after excluding the distinguished one. The two pinned optima are $M_\pm=\max_x(H_n(x)\pm B(x))$. Their midpoint $W=(M_++M_-)/2$ is the least possible value of $\max_x(H_n(x)+|B(x)-h|)$ over integer $h$. Indeed the latter maximum is $\max(M_+-h,M_-+h)$, minimized at $h=(M_+-M_-)/2$. This $h$ is integral because $M_+$ and $M_-$ both have parity $dr$, and $|h|\le d$ because $|B|\le d$. Therefore
$$
 V_r=\min_{\substack{n\in\mathbb Z_{\ge0}^{G},\,\sum n_a=r-1\\ h\in\mathbb Z,\,|h|\le d}}
       \max_x(H_n(x)+|B(x)-h|),\qquad N_{d,r}=dr-V_r. \tag{1}
$$

### 2. An explicit threshold

Bowlin's Theorem 25 shows that convolution by $K$ is invertible. In his indexing a normalized column is an unordered complementary pair of sign patterns and the matrix entry is the absolute row–column sign inner product. Thus his matrix is exactly $K(x+a)$. Write $J$ for its inverse convolution kernel. Explicitly, with the unnormalized Walsh transform, $\widehat J(f)=1/\widehat K(f)$. Put
$$
 \gamma=\max_x J(x)-\frac{1}{q^2\mu},\quad k_0=d\bmod 2,
 \quad D_t=d+\min\{t(d-\mu),(q-t)(\mu-k_0)}\quad (0\le t<q).
$$
The threshold in Claim 1 can be taken to be
$$
 T_d=1+\max_{0\le t<q}\lceil q^2\gamma D_t\rceil .
$$

To prove this, allow signed integer multiplicities and fix their sum $s$. Let $F$ denote either objective $\max_x H_n(x)$ or $\max_x(H_n(x)+|B(x)-h|)$, with the same permitted $h$. In both cases $F\ge H_n(x)$ for every $x$ and $\sum_x H_n(x)=q\mu s$. If $s=uq+t$, test $n=u\mathbf 1+t e_0$ or $n=(u+1)\mathbf 1-(q-t)e_0$, where $e_0$ is one copy of the zero pattern and $h=0$ in the pinned objective. These choices give $F\le\mu s+D_t$ because $k_0\le K(x)\le d$. The signed minima exist. The objectives are integer valued, bounded below by $\mu s$, and the candidate sets contain the test vectors.

For any signed optimizer set $E(x)=F-H_n(x)\ge0$. Since $\sum_x J(x)=1/(q\mu)$, convolution inversion gives
$$
 n_a=\frac{F}{q\mu}-\sum_x J(a+x)E(x)
 \ \ge\ \frac{s}{q}-q\gamma(F-\mu s)
 \ \ge\ \frac{s}{q}-q\gamma D_t.
$$
Here $\sum_x E(x)=q(F-\mu s)$ and $\gamma\ge0$ because the average of $J$ is $1/(q^2\mu)$. Thus every signed optimizer is nonnegative for $s\ge T_d-1$. In the signed problems, adding $\mathbf 1$ to the pattern counts is a bijection from sum $s$ to sum $s+q$ and adds $q\mu$ to the objective. Apply this at $s=r$ for the radius and at $s=r-1$ for the norm. Formula (1) and the unpinned formula now give the two increments.

For Claim 2, when $d$ is even the variable $B(x)$ for uniform $x$ has the law $1+S_{d-1}$, with median interval $[0,2]$. For every $h$, $\mathbb E|B-h|\ge\mu$, with equality only on that interval. Hence the maximum in (1) is at least $r\mu$. In case of equality it must be constant in $x$, and $h$ must be $0$, $1$, or $2$. For $h=0$ or $2$, $|B(x)-h|$ is a translate of $K$. Inverting the convolution forces the full multiplicity vector to be $(r/q)\mathbf 1$. For $h=1$, use that $B$ is even and write $|B-1|=(|B|+|B-2|)/2$. Here inversion requires $n+(e_0+e_b)/2=(r/q)\mathbf 1$, where $b$ is the all-ones pattern. If $d\ge4$, there is a pattern outside $\{0,b\}$, which forces $r/q$ integral and then makes the coordinate at $0$ impossible. Conversely, when $q$ divides $r$ one can use uniform full multiplicities and $h=0$. This proves the equality characterization. A positive eventual period of the centered norm must take every sufficiently large multiple of $q$ to a multiple of $q$. Claim 1 supplies period $q$.

### 3. Width seven

Here $q=64$ and $\sum K=140$. Bowlin's Theorem 34 supplies $R_{7,r}=\lfloor154r/64\rfloor-\varepsilon_r$, with residues and exceptional lengths specified in the checker. In particular $U_{r+64}=U_r+140$ for all $r\ge71$. We use $7\le r\le70$ as individual lengths and $71\le r\le134$ as representatives of all later lengths. When $r<7$, the December 6 result applies after swapping the two parts.

An unacceptable norm would give $W\le P=U_r-2$. Raise the two pinned maxima by nonnegative even amounts until their midpoint is $P$, each time raising the smaller ceiling. The resulting half-difference $h$ is even, since $P$ and the ceilings have parity $7r$. Its absolute value is at most $7$, because raising the smaller ceiling decreases the absolute half-difference unless it is zero, when it becomes one. We have
$$
 H_n(x)+|B(x)-h|\le P\qquad (x\in G). \tag{2}
$$
The two shifts $h=0,2$ would turn (2) into an ordinary signing with peak $\le U_r-2$, contrary to the definition of $U_r$. Replacing $x$ by $x+b$ (and translating the pattern counts) maps $h$ to $2-h$. Thus it suffices to check $h=-2,-4,-6$. To rule out a violation at length $r+64j$ with $71\le r\le134$, subtract $j$ copies of every pattern from the $r+64j-1$ undistinguished counts. The remaining counts may be negative. The peak ceiling falls by $140j$ and (2) reduces to the representative length with signed multiplicities.

Set $g(x)=|B(x)-h|$ and $z_x=(P-g(x)-H_n(x))/2$. This is a nonnegative integer because $g$ is odd and $P$ and $H_n$ have the parities of $r$ and $r-1$. Its total mass is
$$
 M=\tfrac12\big(64P-140(r-1)-\sum_x g(x)\big).
$$
A negative mass excludes the case. The surviving cases and the exact replay are generated by the [checker](code/scheduled-20261207/check_width_seven.cpp). For clarity, the extra constraints used in that replay are as follows.

- Define $u_a(x)=(K(x+a)-1)/2$ modulo two. The parity patterns of $z$ belong to the translate of the binary span of $u_a+u_0$ with base vector $(P-g-(r-1)K)/2$ modulo two. This follows from $\sum_a n_a=r-1$, also for signed counts. Traverse a basis of this span by Gray code. The computed rank is 27.
- Given a parity vector $p$, write $z=p+2v$ with $v\ge0$ and $\sum v=(M-\operatorname{wt}(p))/2$. Treat $v$ as a multiset of that many points. For each frequency $f$ with $\widehat K(f)=20$, exact convolution requires $20\mid-\widehat g(f)-2\widehat z(f)$. If $p_f$ and $v_f$ count points with $f\cdot x=1$ in the support of $p$ and the multiset of $v$, respectively, this implies
  $$
      2v_f\equiv(\widehat g(f)+2M)/4-p_f\pmod5 .
  $$
  The divisor $4$ is exact in every tested case. The frequencies of weight one and two are precisely those with eigenvalue $20$. Thus the congruences specify residues for single bits and pairwise XORs of bits across the multiset.
- To enumerate the multiset, label its slots in order and assign one coordinate bit at a time. In a block of slots with identical assigned bits, put the ones before the zeros for the next bit. This is without loss by permuting slots within that block, and it enumerates every multiset. For each completed candidate, invert the convolution by exact Walsh transforms and check integrality, and also nonnegativity at individual lengths.

The check excludes 22 cases that survive the mean comparison with mass at most 33. The search leaves open only $r=26$, $h=-2$, with mass 65. Thus any $r\ne26$ in the claimed range has no unacceptable coordinate.

## Verification

From the repository root, compile and run the exact checker with a C++20 compiler:

~~~sh
c++ -std=c++20 -O3 attempts/normality-binary-linear-codes/code/scheduled-20261207/check_width_seven.cpp -o /tmp/check-width-seven
/tmp/check-width-seven
~~~

The checker uses integer arithmetic throughout. The replay admitted 100,645,232 parity vectors by the mass test across 22 cases and performed 3,325 exact inverse checks. The unpinned radii are taken from Bowlin's published theorem. The checker tests the pinned constraint and asserts which cases it leaves out. Claims 1 and 2 are analytic arguments. They and the finite result concern the Hamming radius and norm used in the frozen Lean statement. The catalog check, the 169-file statement lock, and the site build passed. This is a partial result without a Lean formalization or independent referee report.

## Dead ends

For unrestricted binary linear codes the analogue of $B$ is usually a sum of many characters. Balancing the two pinned energies requires a change in the received word that can be represented by the generator columns with their given multiplicities. The complete bipartite proof uses the full pattern set after row optimization, which is what supplies the inverse convolution and the admissible uniform batch. The argument provides no such operation for general codes.

At width seven the mean comparison and the ensuing parity reduction do not provide a small search at $r=26,h=-2$. The deficit then has mass 65. Even the weaker layered constraints obtained by summing (2) over each Hamming-weight layer admit nonnegative integral layer totals, for example $(1,0,0,20,1,2,1)$ in increasing weight order. Those totals need not arise from a valid signing. The general conjecture and that individual width-seven length remain open in this attempt.

## References and novelty check

- I read the coordinate norm and related results in the published Graham–Sloane article and the signed-graph interpretation in the published Solé–Zaslavsky article. [Graham and Sloane, 1985](https://neilsloane.com/doc/Me114.pdf) · [Solé and Zaslavsky, 1994](https://people.math.binghamton.edu/zaslav/Tpapers/cas.sidma1994.pdf)
- I read Bowlin's published §§4–5, especially Theorems 25, 27, 29 and 34. His column batching and fixed-width radius result precede the unpinned part of Claim 1. The additional results here concern an explicit feasibility threshold, the pinned objective, the least period for even widths, and normality at width seven. [Bowlin, 2012](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v19i4p10/pdf)
- I searched for “Gale-Berlekamp covering radius K7n width 7 covering radius periodic,” “Gale-Berlekamp periodic covering radius complete bipartite fixed side,” and “binary linear codes normality repeated coordinate covering radius.” The related fixed-dimension repetition literature studies generator-column multiplicities and normalized radius. Fixing one bipartite width and increasing the other instead increases the dimension. I found no coordinate-norm period or width-seven normality assertion in the sources checked. [Sloane, 1986](https://neilsloane.com/doc/Me129.pdf) · [Kilby and Sloane, 1987](https://doi.org/10.1137/0608050)
- I consulted the preceding attempts in this directory. The [December 6 cut-code result](2026-12-06-codex-scheduled.md) supplies the width-six normality result, pinned-shift argument and batch observation extended here. The earlier [cycle-code result](2026-12-05-codex-scheduled.md) uses graph ears and applies to cycle spaces. The [syndrome formulation](2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md), [small minimum-weight bounds](2026-12-01-gemini-4-neon-search-and-structure.md), [projection method](2026-12-03-codex-wave-normality.md), [near-quasi-perfect criteria](2026-12-04-codex-scheduled.md) and [random-code bounds](2026-12-06-gemini-4-neon-random-linear-normality.md) address other parts of the conjecture.
