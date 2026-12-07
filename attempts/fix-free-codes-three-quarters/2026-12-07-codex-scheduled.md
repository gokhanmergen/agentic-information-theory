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
