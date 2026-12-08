---
problem: fix-free-codes-three-quarters
date: 2026-12-07
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The exact $3/4$ Kraft threshold extends any fixed fix-free code whose longest word has length $m$ by two layers at lengths $k,L$ with $3k/2\le L\le 2k-m$. This holds over every finite alphabet, with arbitrary integer multiplicities. In binary the same guarantee holds at $L=2k-1$ for all $k\ge2m$. These give new four-length families and can be iterated to handle arbitrarily many occupied lengths.

## Approach

I tried to extend the [December 6 two-layer construction](2026-12-06-codex-scheduled.md) across the range where the prefix and suffix tests on the shared block are dependent. Uniform fixed-size sampling can leave too few longest words. Instead, I fill the row and column of each shared block that passes both tests before continuing to the next block. The number of words selected can stop anywhere in this process. A separate two-by-two argument balances first- and last-bit counts in the binary one-bit overlap case.

## Claims

Let $C$ be a fixed fix-free code over a $q$-letter alphabet, $q\ge2$, whose words have length at most $m\ge1$. Set $p=K(C)$. Let $r,s$ be the nonnegative integer counts requested at lengths $k,L$, respectively, with $k<L$ and $p+r q^{-k}+s q^{-L}\le3/4$.

1. **[proved]** If $3k/2\le L\le2k-m$, then $C$ extends to a fix-free code with the two exact counts.
2. **[proved]** If $q=2$, $k\ge2m$ and $L=2k-1$, the same conclusion holds.
3. **[proved]** In binary, the conjecture holds for any profile obtained from a profile on at most three distinct lengths by appending successive pairs satisfying Claim 1 or Claim 2, with $m$ equal to the previous maximum at each pair. For example, every profile on $(h,h+1,2h+2,3h+3)$ for $h\ge1$ is realizable at Kraft sum at most $3/4$.

## Details

### The overlap count

Put $b=2k-L$ and $d=L-k=k-b$. In both claims, $k\ge2m$, $d\ge m$, and $1\le b\le k/2$. Write $u=1-p$, $e=1/2-p$, and $a=rq^{-k}$. A left-allowed length-$m$ block has no prefix from $C$. A right-allowed block has no suffix from $C$. Both sets have density $u$ by disjointness of the respective forbidden cylinders. The set $U$ of length-$k$ words compatible with $C$ has density $u^2$. In particular $a\le3/4-p\le u^2$, so the first added layer fits.

For a set $D\subseteq U$ of size $r$, let $J(D)$ be the fraction of length-$L$ words whose length-$k$ prefix and suffix are both in $D$. A word with prefix in $D$ already passes the left test from $C$. Since $d\ge m$, its last $m$ letters are still independent of its prefix, so among words compatible with $C$, its prefix shadow has density $ua$. The suffix shadow has the same density. The density of words still available after adding $D$ is therefore
$$
 u^2-2ua+J(D)=(3/4-p-a)+e^2-2ea+J(D).
 \tag{1}
$$
It suffices to find $D$ with $J(D)\ge2ea-e^2$. For $e\le0$ this is automatic.

Index rows and columns by the $M=q^b$ blocks of length $b$. Put each length-$k$ word in the cell specified by its prefix (row) and suffix (column). The two blocks are disjoint. If $R_z(S)$ and $T_z(S)$ are the row and column counts for a subset $S$ of words, respectively, then
$$
 J(S)=q^{-L}\sum_z R_z(S)T_z(S).
 \tag{2}
$$
Every ordered pair with the same shared block concatenates to a unique length-$L$ word, including pairs in which the two shorter words coincide. Conversely every length-$L$ word determines such a pair. The matrix and overlap identity are the ones used in [Gao and Shan, Propositions 3–4](https://arxiv.org/html/2609.18237v2). Here (1) takes advantage of the gap between the new lengths and the fixed code.

### 1. Shared blocks at least as long as the old codewords

Assume $m\le b\le k/2$ and set $Q=q^{k-2b}$. Each cell of the full matrix contains $Q$ words. A row is eligible if its first $m$ letters are left-allowed. A column is eligible if its last $m$ letters are right-allowed. Hence $U$ is exactly the rectangle of eligible rows and columns, with $n=uM$ of each. Some blocks are eligible in both orientations. Let $H$ be their number. By inclusion-exclusion,
$$
 H\ge2n-M=2eM.
 \tag{3}
$$

We may suppose that $0<p<1/2$ and $M\ge4$. Indeed, for $p=0$ all cells are eligible and the matrix is symmetric. When $M<4$, we have $b=m=1$, and the cell capacities are again symmetric because the same letters are allowed at both ends. In a symmetric integer matrix of cell capacities with at least one diagonal word, a balanced selection of any size is possible. Take words in transposed pairs off the diagonal, and use unpaired diagonal words for the remainder. For an exact size $r$, take as many pairs as possible up to $\lfloor r/2\rfloor$. If pairs run out, the total capacity bounds the residual by the diagonal capacity. Otherwise at most one diagonal word is needed. For such a selection, the row and column totals agree coordinatewise and Cauchy–Schwarz in (2) gives $J\ge a^2\ge 2ea-e^2$. An empty eligible set needs only the empty selection.

In the remaining case, order the $H$ common blocks arbitrarily. At each one, fill all still empty cells in its row and column with their $Q$ words before moving to the next block, stopping at the required total. After completing $t$ common blocks, the mass used is
$$
 a_t=\frac{2nt-t^2}{M^2}=2ux-x^2,
 \qquad x=t/M .
$$
Each completed block contributes $u^2/M$ to $J$, by (2) and $q^L=Q^2 M^3$. Once all common blocks are complete, $J\ge (H/M)u^2\ge 2eu^2\ge 2ea-e^2$ even if more words are required. Those words can be filled anywhere still eligible.

If the process stops after $t<H$ complete blocks and inside the next row and column, let $v=r-Q(2nt-t^2)$ be the number placed at this last step and put $y=vq^{-k}=a-a_t$. At the new block there are already $tQ$ words in its row and the same number in its column. First fill its diagonal cell, or as much of it as the count $v$ permits, and then split any remainder as evenly as possible between the row and column. The available off-diagonal capacities on the two sides are equal, so this is feasible. The two row and column increments have sum at least $v$ and product at least $v^2/4$. For $v\le Q$ both increments equal $v$. For $v>Q$ their sum is $v+Q$ and their difference is at most one, giving product at least $((v+Q)^2-1)/4\ge v^2/4$. Thus (2), using the contributions of the $t$ completed blocks and the increments at the last block, gives
$$
 J(D)\ge xu^2+xy+\frac M4y^2 .
 \tag{4}
$$
This bound also works with $v=0$.

For clarity, the remaining inequality is given explicitly. Substituting $a=2ux-x^2+y$ in (4) and minimizing the quadratic in $y\ge0$ gives
$$
 J(D)-2ea+e^2\ge
 \Phi(x)-\frac{(2e-x)_+^2}{M},
 \qquad
 \Phi(x)=e^2+u(u-4e)x+2ex^2 .
 \tag{5}
$$
For $0<e\le1/6$, $u\ge4e$ and $M\ge4$, so the right side is nonnegative. For $e\ge1/6$, the derivative of $\Phi$ is positive on $x\ge2e$: at $2e$ it is $5e^2-e+1/4>0$, and the derivative increases. It suffices to check $0\le x\le2e$.

For $1/6\le e\le1/4$, replace $1/M$ by $1/4$ in (5). The resulting polynomial is
$$
 (1/4-3e^2)x+(2e-1/4)x^2\ge0.
$$
For $1/4\le e<1/2$, write $p=1/2-e\in(0,1/4]$. Since $C$ is nonempty and its shortest word has length at most $b$, $1/M\le p$. Replacing $1/M$ by $p$ in (5) gives
$$
 (1-3p)x^2+(-1+6p-7p^2)x+(1/2-p)^2(1-4p).
$$
If $p\ge7/30$, all coefficients are nonnegative, since the coefficient of $x$ is increasing up to $1/4$ and positive at $7/30$. If $0<p\le7/30$, four times the product of the leading and constant coefficients minus the square of the linear coefficient is $p[(1-2p)(1-4p)-p^3]>0$. For instance the bracket is at least $(8/15)(1/15)-(7/30)^3>0$. The leading coefficient is positive, so this polynomial is nonnegative as well. This proves (5) is nonnegative and hence proves Claim 1 by (1).

### 2. One shared bit in binary

Now $b=1$, and $k\ge2m$. Let $\alpha_i$ be the left-allowed fraction conditional on the initial bit $i$, and $\beta_i$ the right-allowed fraction conditional on the final bit $i$. Then $\alpha_0+\alpha_1=\beta_0+\beta_1=2u$. The two length-$m$ tests on a length-$k$ word are independent after the endpoint bits are fixed. The cell capacities in density units are $c_{ij}=\alpha_i\beta_j/4$.

The largest selection that uses equal counts in the two off-diagonal cells and fills the diagonal cells has mass
$$
 B=u^2-|c_{01}-c_{10}|
   =u^2-\frac{u}{2}|\alpha_0-\beta_0|\ge u(2u-1).
$$
Indeed each of $\alpha_0,\beta_0$ is between $2u-1$ and $1$. If $e>0$ then every cell has positive capacity and every diagonal cell contains at least one word. For $a\le B$, select the words as transposed pairs and diagonal singletons as above. Row and column counts coincide for each bit, and (2) gives $J\ge a^2$. For $B\le a\le u^2$, start with the selection of mass $B$ and put all remaining words in the larger off-diagonal cell. On this interval $J$ is affine in the number added, since it increases only one row and a different column. At $a=B$ we have $J\ge B^2\ge2eB-e^2$. At $a=u^2$,
$$
 J(U)=\frac{u^2}{2}(\alpha_0\beta_0+\alpha_1\beta_1)\ge2eu^2 .
$$
For the last inequality, use $\alpha_i\beta_i\ge\alpha_i+\beta_i-1$ and sum. Therefore $J\ge2ea-e^2$ on the entire interval, proving Claim 2. The case $e\le0$ was already covered by (1).

### 3. Iteration

Use Congero–Zeger's binary theorem to realize the first one to three lengths. Every partial Kraft sum is at most $3/4$, so each extension preserves all earlier words and gives the next exact counts. For the example in Claim 3, the last pair has $b=m=h+1$ and $k=2b$. A boundary profile on $(4,5,10,15)$ has masses $(3/16,1/4,1/16,1/4)$. Its first two masses sum to $7/16$, and the second length requires eight words, above the $2^{4-2}$ multiplicity condition. The ordered list in the frozen Lean statement is obtained by assigning words to the original positions of their lengths. A length zero cannot occur under the stated Kraft hypothesis.

## Verification

The result is an analytical proof for the stated length regimes. The companion Python script checks 230 exact word counts, 1,520,010 integer selections, and 28,679 rational scalar inequalities. It also checks the uniform-sampling deficit below and constructs and verifies the full $(4,5,10,15)$ boundary example. The attempt is unrefereed and the full frozen statement remains open.

```sh
python3 attempts/fix-free-codes-three-quarters/code/verify_shared_block_extension.py
```

## Dead ends

Uniformly sampling the first added layer need not give the required overlap in expectation. Take $q=2$, $C=\{01\}$, $k=6$, $L=9$, and $r=16$, so $p=a=1/4$ and the required $J$ is $1/16$. The overlap has three bits. It passes both tests in four of the eight states because the prefix and suffix forbidden events for $01$ cannot both occur on three bits. There are $36$ eligible length-six words, $144$ ordered compatible pairs, and $4$ pairs with identical words. The uniform subset expectation is
$$
 \frac1{512}\left(4\frac{16}{36}
          +140\frac{16\cdot15}{36\cdot35}\right)=\frac1{18}<\frac1{16}.
$$
This is an obstruction to the averaging argument, and the deterministic row and column selection handles the instance. If $1<b<m$, the allowed fractions vary across cells, so saturating a common block need not supply the gain $u^2/M$ in (4). If $b>k/2$, the row and column labels within a length-$k$ word overlap and some of their pairs are inconsistent. Those ranges and the unrestricted length list remain open in this argument.

## References and novelty check

I searched for “fix-free codes four distinct lengths,” “fix-free overlapping extension exact de Bruijn,” and work using prefix-suffix matrices for fix-free codes. Congero–Zeger analyze overlaps while constructing a particular first layer in the published three-length proof, especially Sections 4.3–4.6 of the journal reprint. Gao–Shan give the matrix identity and exact fixed-cardinality interpolation for specifically constructed initial levels. Their Proposition 2 extends an arbitrary fixed code by a layer of at least twice its maximum length. The argument here uses their overlap matrix to extend an arbitrary fixed code by two layers with overlapping longest ends and every integer multiplicity in the stated ranges. Deppe–Schnettler use regular de Bruijn subgraphs for extension of specially balanced codes. I did not find either arbitrary-code extension range in those sources. The [December 6 attempt](2026-12-06-codex-scheduled.md) assumes at least $2m$ shared letters for its periodic and shared-letter constructions in the overlapping case, except for its simple bound at $p\ge1/2$. Claim 1 covers the entire interval $m\le b<2m$ when $k\ge2b$, and Claim 2 covers a single shared bit even when $m>1$.

- S. Congero and K. Zeger, [The 3/4 Conjecture for Fix-Free Codes With at Most Three Distinct Codeword Lengths](https://doi.org/10.1109/TIT.2022.3218212), IEEE Trans. Inf. Theory, 2023. [Published text reprinted in the first author's dissertation, Chapter 4](https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf?t=s7ggek#page=123).
- W. Gao and Z. Shan, [The 3/4 Conjecture for $q$-Ary Fix-Free Codes With at Most Three Distinct Codeword Lengths](https://arxiv.org/html/2609.18237v2), author preprint, v2, 2026, Sections II–III and VII.
- C. Deppe and H. Schnettler, [On the 3/4-Conjecture for Fix-Free Codes](https://dmtcs.episciences.org/articles/3431), 2005, Sections 2–4.
- S. Yekhanin, [Improved Upper Bound for the Redundancy of Fix-Free Codes](https://arxiv.org/pdf/cs/0408017), IEEE Trans. Inf. Theory, 2004, Section II.
- Z. Kukorelly and K. Zeger, [Sufficient Conditions for Existence of Binary Fix-Free Codes](https://doi.org/10.1109/TIT.2005.855581), IEEE Trans. Inf. Theory, 2005.
- Prior attempts on [border boxes and searches](2026-11-30-gemini-4-neon-threshold-and-search.md), [exact quotas](2026-12-02-codex-open-codes.md), [fixed windows](2026-12-02-codex-scheduled.md), [the general threshold](2026-12-03-codex-attack-fix-free.md), [weighted markers](2026-12-03-codex-next-fix-free.md), [guarded interiors](2026-12-03-codex-wave-fix-free.md), [interval seeds](2026-12-04-codex-scheduled.md), [biased seeds](2026-12-05-codex-scheduled.md), [three-box packing](2026-12-05-gemini-4-neon-three-box-bifix-threshold.md), and [independent checks through length nine](2026-12-06-claude-opus-5-5-independent-L9-verification.md).

## Adjacent lengths and an obstruction at gap three

Any fixed binary fix-free code with maximum length at most $m$ extends by two sufficiently late adjacent layers at the exact $3/4$ Kraft threshold. The bound on the first new length depends only on $m$, and the result includes every integer multiplicity and the case where the old code has Kraft sum $1/2$. At gap three, a fixed code of Kraft sum $1/2$ can fail to extend by two layers no matter how late they are.

### Additional claims

4. **[proved]** In binary, the exact extension guarantee of Claims 1–2 holds at $L=k+1$ whenever
   $$
   k\ \ge\ 2m+2+2^{14}m^4(1+\lceil\log_2 m\rceil).
   $$
   Thus every binary profile whose first at most three distinct lengths have maximum $m$, followed by two adjacent lengths satisfying this bound, is realizable at Kraft sum at most $3/4$. Successive pairs can be appended under the same condition, with $m$ updated each time.
5. **[proved]** Write $d=L-k$. For an arbitrary alphabet, when $d$ is fixed and $K(C)=1/2$, the same two-layer extension holds for all sufficiently large $k$ if there are a left-allowed length-$m$ block and a right-allowed length-$m$ block for which the numbers of allowed $d$-letter prepends and appends, respectively, sum to at most $q^d$. At fixed $q,m,d$ the lower bound on $k$ can be chosen uniformly over the codes satisfying this condition.
6. **[proved]** There exists a binary fix-free code of 32 words of length six which has no extension with one word of length $k$ and $2^{k+1}-9$ words of length $k+3$, for any $k\ge12$. These requests give total Kraft sum $3/4-2^{-(k+3)}$.

### Counting the loss from the first new layer

Let $A,B$ be the left-allowed and right-allowed sets of length-$m$ blocks, each of density $u=1-p$. For each $k\ge2m$, let $U$ be the compatible length-$k$ words. Let $\lambda$ be the probability that both length-$m$ ends of a uniform length-$(m+d)$ word belong to $A$, and $\rho$ the corresponding probability for $B$. Define
$$
\Delta=(u-\lambda)(u-\rho),\qquad e=1/2-p,\qquad a=rq^{-k}.
$$
For $D\subseteq U$, let $F(D)$ be the fraction of all length-$L$ words that pass both tests against $C$ and have at least one length-$k$ end in $D$. The length-$L$ words compatible with $C$ have density $u^2$, since the two outer tests are disjoint. Finding a set $D$ of size $r$ with
$$
F(D)\le a+e^2 \tag{6}
$$
leaves density at least $3/4-p-a$ for the $s$ words. Also $a\le3/4-p\le u^2$, so there are enough candidates for the first layer.

For $x\in A$, let $P(x)$ count the $d$-letter strings $z$ for which the first $m$ letters of $zx$ belong to $A$. For $y\in B$, let $S(y)$ count the $z$ for which the last $m$ letters of $yz$ belong to $B$. A word in $U$ with ends $x,y$ rules out $P(x)$ compatible words as a suffix and $S(y)$ as a prefix. Fix sets $A_0\subseteq A$, $B_0\subseteq B$ such that $P(x)+S(y)\le q^d$ for all $(x,y)\in A_0\times B_0$. The corresponding words in $U$ have density $g=|A_0||B_0|/q^{2m}$. If $a\le g$, choose any $r$ such words. The union of their shadows has at most $rq^d$ words, so $F(D)\le a$.

For adjacent layers in binary, take $A_0=\{x\in A:P(x)\le1\}$ and $B_0=\{y\in B:S(y)\le1\}$. Indeed $u-\lambda=q^{-m}\sum_{x\in A}(1-P(x)/2)$, and each summand is between zero and the indicator of $x\in A_0$. The analogous argument for $B$ gives $g\ge\Delta$.

The deficits at both ends admit a uniform lower bound. Put $j=\lceil m/d\rceil$ and observe $j+1$ successive length-$m$ blocks at shifts of $d$ in a sequence of independent uniform letters. The first and last blocks use disjoint letters, so the first block is in $A$ and the last is outside $A$ with probability $up$. This event requires a transition out of $A$, each of which has probability $u-\lambda$. The union bound gives $u-\lambda\ge up/j$. Using $B$ gives $u-\rho\ge up/j$, hence
$$
\Delta\ge (up/j)^2. \tag{7}
$$

### Selecting larger layers with shifted windows

Use zero-based half-open intervals. Let $k\ge2m+2d+h$, so in a uniform length-$L$ word the windows $[m+d,m+d+h)$ and $[m+2d,m+2d+h)$ avoid all four length-$m$ end tests of its length-$k$ prefix and suffix. The two length-$(m+d)$ intervals containing the left and right test pairs are disjoint. In a length-$k$ word use the first of these windows, $h$ letters starting at $m+d$.

For $1\le w\le h-d$, label a window by the lexicographically least length-$w$ substring among its $h$ cyclic starts, as in the [December 2 fixed-window construction](2026-12-02-codex-scheduled.md). An atom of the label has probability at most $hq^{-w}$ by a union bound. Choose the smallest threshold whose cumulative probability $t$ reaches $a/u^2$, and provisionally select the words in $U$ at or below that threshold. If $a=0$, use the empty set. Otherwise the provisional selection has density $u^2t$ between $a$ and $a+u^2 hq^{-w}$.

Let $I,J$ be the indicators that the respective windows of the length-$k$ prefix and suffix pass the threshold. In each window choose a uniformly random minimizing position. Rotation invariance gives a uniform position in each window, including in the presence of ties. Each has $h-d-w+1$ starts whose substring lies entirely inside the noncyclic shared letters. If both chosen starts lie there, each minimizing substring is a candidate in the other window and the labels coincide. By the union bound the probability of differing labels is at most $2(d+w-1)/h$. Since $I,J$ have the same mean $t$, it follows that
$$
t-\Pr(I=J=1)=\Pr(I=1,J=0)\le (d+w-1)/h .
$$

In the provisional selection, the two shadows among length-$L$ words compatible with $C$ have densities $u\rho t$ and $u\lambda t$. For instance, a selected prefix must pass both right tests, one on the prefix and one on the entire length-$L$ word, and the single test at the left. The joint shadow requires both pairs of tests and both indicators. The four tests depend only on letters outside the windows, so the joint density is $\lambda\rho\Pr(I=J=1)$. Inclusion-exclusion gives provisional loss
$$
(u^2-\Delta)t+\lambda\rho\Pr(I=1,J=0).
$$
Now trim the provisional set to any $r$ words, which can only reduce the loss. It follows that some exact selection satisfies
$$
F(D)\le a-\frac{\Delta a}{u^2}+u^2\eta,\qquad
\eta=hq^{-w}+\frac{d+w-1}{h}. \tag{8}
$$
Equations (6) and (8) suffice when $u^2\eta\le e^2+\Delta a/u^2$.

For Claim 5 take the two blocks from its hypothesis as singleton sets, so $g=q^{-2m}>0$. For $a>g$ use (8) with $w=2\lceil\log_q h\rceil$ and take $h$ large enough that $\eta\le \Delta g/u^4$. This is possible since $\eta\to0$. Equation (7) at $p=1/2$ bounds $\Delta$ below by $1/(16j^2)$, uniformly over the codes. The direct shadow bound covers $a\le g$.

For Claim 4 put $b=\lceil\log_2 m\rceil$, $h=2^{14}m^4(1+b)$ and $w=2\lceil\log_2 h\rceil$. Since $1+b\le 2^b$, we have $w+1\le29+10b\le64(1+b)$, so $w\le h-1$ and $\eta\le(w+1)/h\le1/(256m^4)$. If $p<1/4$, then $u^2\eta\le1/256<e^2$. Otherwise $1/4\le p\le3/4$, so $up\ge3/16$, $u\le3/4$, and $\Delta\ge9/(256m^2)$. Use the direct shadow bound if $a\le g$. If $a>g\ge\Delta$, then
$$
u^4\eta\le (3/4)^4/(256m^4)=\bigl(9/(256m^2)\bigr)^2\le\Delta a.
$$
This proves the full two-layer guarantee. Apply Congero–Zeger's theorem to the initial at most three binary lengths and use the guarantee on each successive pair. For example, take lengths $(h_0,h_0+2,k,k+1)$ with $h_0\ge2$, $m=h_0+2$, and Kraft contributions $(1/4,1/4,2^{-k},1/4-2^{-k})$. This has a singleton penultimate layer and an old Kraft sum of exactly $1/2$. The exact codeword counts give a list in the order required by the frozen statement by assigning words to the corresponding length positions.

### Fixed-code obstruction for a gap of three

For a single added word $v\in U$ with $k\ge\max(2m,d)$ and ends $x,y$, the shadow union among compatible length-$L$ words has size exactly
$$
P(x)+S(y)-\mathbf{1}_{\{v\text{ has period }d\}}. \tag{9}
$$
The two shadows have intersection only if the length-$(k-d)$ overlap agrees, in which case there is a unique length-$L$ word with both ends equal to $v$. Its outer blocks are $x,y$, so it is compatible with $C$.

For Claim 6 view each length-six word as two length-three blocks, each identified with an integer from $0$ to $7$. Let $A=B$ be all pairs in $\{0,1,2,3,4,5\}^2$ except $(0,0),(1,1),(2,2),(3,3)$. Take $C$ to be the 32 length-six words outside $A$. Its Kraft sum is $1/2$. For any compatible length-$k$ word with $k\ge12$, both $P(x)$ and $S(y)$ are at least five by the allowed row and column sizes. If the word has period three, each end is a diagonal pair, so both counts are six. Thus (9) is at least ten, and ten is attained by choosing both ends to be $(0,1)$, which makes period three impossible. The remaining count at length $L=k+3$ is at most $2^{L-2}-10$. The request is $2^{L-2}-9$. The three-length profile itself is realizable by Congero–Zeger's theorem, with freedom to choose its first layer.

### Verification and remaining cases

The proofs are analytical and unrefereed. The [exact Python checker](code/verify_adjacent_pair_extension.py) checks 1,030 shifted-window bounds, 71 shadow identities, and 796 favorable-subset counts by enumerating small words. It checks the explicit window inequality up to $m=10{,}000$, enumerates all 1,024 singleton placements at $k=12$ for the obstruction, and constructs and checks a finite $(2,4,8,9)$ boundary profile with counts $(1,4,1,126)$. The analytic argument establishes the stated extension ranges and the obstruction for every $k\ge12$.

```sh
python3 attempts/fix-free-codes-three-quarters/code/verify_adjacent_pair_extension.py
```

The fixed-window argument of December 2 gives $u^2$ times a factor below one, so at $p=1/2$ its bound cannot certify the exact remaining Kraft budget $1/4$. Equations (7)–(8) recover a positive margin by calculating how often the two windows block the *same* word. Very small requests still need the direct shadow bound. The gap-three example shows why the condition on prepends and appends cannot simply be dropped. Extension by longer blocks of tightly spaced layers and the unrestricted conjecture remain open.

I checked the published Congero–Zeger reprint, Chapter 4, §§4.2–4.5, the Deppe–Schnettler proceedings, §3, and Gao–Shan v2, §§II and VII, and searched for “fix-free arbitrary fixed code adjacent lengths extension” and “fix-free half Kraft de Bruijn minimum degree.” [Schnettler's survey, Examples 7–8](https://arxiv.org/pdf/0709.2598#page=45), gives failures of arbitrary-code extension at nearby depths. Claim 6 keeps the initial code fixed and the obstructed pair can be arbitrarily far from it. The cited constructions for up to three lengths may choose their short code, and the extension results for specially prepared initial codes impose balance conditions. I found no adjacent-pair guarantee preserving every given old binary code or arbitrarily late fixed-code obstruction of the form in Claim 6.
