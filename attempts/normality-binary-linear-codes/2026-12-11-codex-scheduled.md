---
problem: normality-binary-linear-codes
date: 2026-12-11
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Every full-support binary linear code of positive length and covering radius $R$ is normal if some generator column occurs at least $R-2$ times. The repeated coordinates themselves can fail. At multiplicity $1\le t<R$ the largest possible norm of that coordinate is $3R+1-t$, even if we require minimum distance at least $R-t$. A length-12 example disproves both predictions of the December 8 doubling conjecture.

## Approach

I tried to prove normality by choosing a most frequent generator column. A bad coordinate forces a whole neighborhood of one received word to be covered by the same half of the code. At high multiplicity this produces short words through almost every other position. In the borderline case of weight five, those words together rule out a second witness at a specified position.

In the opposite direction, a check matrix with two groups of rows realizes the maximum of two Hamming weights as a coset distance. Complementing the first group makes the two half-code distances very unequal at a norm witness, while the second group controls the cost of covering that witness. This gives sharp examples.

## Claims

All codes below are binary linear of positive length and full support. Use $R$ for covering radius, $N_i$ for the sum-of-distances norm at coordinate $i$, $t$ for the number of coordinates including $i$ agreeing with $i$ on every codeword, and $w$ for the minimum weight of a word with bit $i$ set. Acceptability means $N_i\le 2R+1$.

1. **[proved]** If some $t\ge R-2$, the code is normal. The coordinate itself is acceptable if $t\ge R$ or if $d_{\min}\ge 2(R-t)+2$. If $t=R-1$ and the coordinate is unacceptable, every position outside its class is acceptable, the length is at least $3R+4$, and equality determines the code up to permutation.
2. **[proved]** For $1\le t<R$, the maximum $N_i$ over all lengths at fixed $R,t$ is $3R+1-t$. More precisely,
   $$
   w\le 2R+1,\qquad N_i\le\max\{2R+1,\ 2R+\lceil w/2\rceil-t\}.
   $$
   The second term is attained for every $2t+3\le w\le 2R+1$. In particular the maximum at fixed $R,t$ is still attained under the extra condition $d_{\min}\ge R-t$.
3. **[proved]** For every $R\ge3$ there is a code of radius $R$ with $N_i=3R-2$ such that doubling $i$ preserves $R$ and gives both twins norm $3R-1$. Thus the radius formula and twin acceptability in [December 8, Conjecture 3](2026-12-08-claude-opus-5-5-repeated-coordinates.md) both fail, including when the original coordinate is acceptable at $R=3$.

## Details

### Local bounds and the forced half

Let $T$ be the class of $i$. For an outside word $x$ let $A(x),B(x)$ be its distances to the restrictions of the zero and one halves to the complement of $T$. With $s$ ones on $T$ the full distances are $A+s,B+t-s$. Their sum is independent of $s$. This is the sliding argument of the December 8 attempt.

If $A+B+t\ge2R+2$, the two sets of integers in $[0,t]$ satisfying $A+s\le R$ and $B+t-s\le R$ cannot both be nonempty and cover the interval. Indeed their endpoints $R-A$ and $B+t-R$ are separated by at least two. One half therefore covers the entire interval. By translation by a codeword, take it to be the zero half, so
$$
 A\le R-t,\qquad B\ge R+2.
$$
Translating further by a nearest zero-half word, assume $|x|=A$, with $|\cdot|$ denoting Hamming weight. For **every** outside position $j$, we have $B(x+e_j)\ge R+1$. Cover the word with outside part $x+e_j$ and all ones on $T$. This forces
$$
 A(x+e_j)\le R-t. \tag{1}
$$

Here are two bounds on the far distance. Choose a word $c$ of weight $w$ with $c_i=1$. If $w\ge 2R+2$, cover the indicator of any $R+1$ positions of its support by a codeword $b$ within $R$. Then $|b|\le 2R+1$ and $|b+c|\le R+w-(R+1)<w$. One of these two words has bit $i$ set, a contradiction. Hence $w\le2R+1$.

For any full word $y$, flip $\lfloor w/2\rfloor$ positions of the support of $c$ and cover within $R$ by a word $b$. Both $b$ and $b+c$ are within $R+\lceil w/2\rceil$ of $y$, and they are in opposite halves. Applied at $y=(0^t,x)$ this gives $B+t\le R+\lceil w/2\rceil$. Adding $A\le R-t$ gives Claim 2's upper bounds and proves acceptability for $t\ge R$. Using just the singleton block at any position, the same argument shows that **every position on a word of weight at most four is acceptable**. This uses the half-support flip of [December 1, Claim 2](2026-12-01-gemini-4-neon-search-and-structure.md).

### Finding an acceptable position

Suppose $i$ is unacceptable. Write $L=R-t\ge1$ and $S=\operatorname{supp}(x)$. The set $S$ is nonempty since otherwise $B=w-t$ and the norm sum is at most $2R+1$. Take **any** set $J$ of $L+1-|S|$ outside positions disjoint from $S$. Such sets exist since $n\ge N_i\ge2R+2$ by averaging the two distances over the uniform halves (each coordinate is balanced on the whole code). The witness gives
$$
 B\ge R+2+L-|S|,\qquad B(x+\mathbf1_J)\ge R+1.
$$
Thus (1) extends to $A(x+\mathbf1_J)\le L$. Since $|S\cup J|=L+1$, we obtain a **nonzero** codeword of weight at most $2L+1$ avoiding $T$.

This proves the minimum-distance criterion in Claim 1. Now suppose $t\ge R-2$, so $L$ is one or two.

Consider $L=2$. If a nonzero word of weight at most four exists, normality follows. In the remaining case all the words just constructed have weight five and contain $S\cup J$, by equality in the triangle inequality. Fix $a\in S$. The union of the weight-five supports containing $a$ therefore includes every position outside $T$.

Suppose $a$ too is unacceptable. Use the same witness argument with just the singleton $\{a\}$ as the block, whether or not it has copies. The near distance is at most $R-1$ and the far **full** distance is at most $R+3$ by the weight-five flip. Equality in both bounds is necessary. Thus after translation there is a word $y$ of weight $R-1$ with $y_a=0$ at distance $R+3$ from the one half at $a$. For every weight-five word $c$ through $a$,
$$
 R+3\le |y+c|=R+4-2|\operatorname{supp}(y)\cap\operatorname{supp}(c)|.
$$
The intersection must be empty. This puts all $R-1$ ones of $y$ inside $T$ of size $R-2$, a contradiction. Hence $a$ is acceptable.

### Rigidity when $t=R-1$

For $L=1$, we have $|S|=1$ and $B=R+2$ by the upper bound. Take the quotient of the outside binary space by the restricted zero half. Let $h_j$ be the images of the outside units, $z$ the image of $x$, and $v$ the common image of the restricted one half. Write $D$ for shortest length in these generators. Then $D(z)=1$ and $D(v+z)=R+2$.

By (1), the set $P=\{0\}\cup\{h_j\}$ satisfies $P+z=P$. Thus each position with image $h\notin\{0,z\}$ lies on a weight-three zero-half word using images $h,h+z,z$. Such pairs exist because $D(v+z)>1$, so the same holds for every position with image $z$. A zero image gives a unit codeword. This proves acceptability everywhere outside $T$.

For any $u\notin\{0,z\}$ we have $D(u)=D(u+z)$. Indeed a shortest sum uses a term outside $\{0,z\}$ which can be replaced by its translate, and the argument reverses. Hence $D(v)=R+2=m$. In a shortest sum for $v$ the $m$ terms are independent modulo $\langle z\rangle$, since a nonempty subsum of zero or $z$ could be removed to shorten a representation of $v$ or $v+z$. All their translates are present, as is $z$, giving
$$
 n\ge t+2m+1=3R+4.
$$
At equality these terms and $z$ form a basis of the quotient and the outside columns are exactly $e_j,e_j+z$ for $1\le j\le m$, together with $z$. The target $v$ is the sum of the $e_j$. This determines both halves up to coordinate permutation. The construction below realizes equality.

### A product construction attaining the bounds

Fix $1\le t<r$ and $w=2r$ or $2r+1$. Put $m=w-t$, $L=r-t$. Use as outside binary check columns **all** nonzero pairs $(p,q)$ where $p$ is zero or a unit in $\mathbb F_2^m$ and $q$ is zero or a unit in $\mathbb F_2^L$. Let $H$ be this matrix and $v=(\mathbf1_m,0)$. Define
$$
 C=\{(b^t,u): b\in\mathbb F_2,\ Hu=bv\},
$$
where $b^t$ denotes $t$ copies of $b$. Every outside position lies on a zero-half word of weight three by the relation $(e_j,0)+(0,e_k)+(e_j,e_k)=0$. Thus the code has full support and the first class has exactly $t$ positions. The shortest sum for syndrome $(p,q)$ has length
$$
 D(p,q)=\max(|p|,|q|).
$$
Each column contributes at most one unit per group, and pairing the two lists of units, padding the shorter with zeros, realizes the bound. In particular the local minimum weight is $t+D(v)=w$.

For a received word with $s$ ones on the block and outside syndrome of weights $a,b'$, the two distances are
$$
 s+\max(a,b'),\qquad t-s+\max(m-a,b').
$$
Since $b'\le L=r-t$, terms involving $b'$ alone cost at most $r$ including the block. The other terms $s+a,t-s+m-a$ sum to $w\le2r+1$, so one distance is at most $r$. Taking $s=0,a=r,b'=0$ gives near distance $r$. At $a=0,b'=L$ the sum is $w+L$, attaining the upper bound $2r+\lceil w/2\rceil-t$. In particular $w=2r+1$ gives $3r+1-t$.

For general $2t+3\le w\le2R+1$ take $r=\lfloor w/2\rfloor$ and append a direct summand of radius $R-r$ (for positive difference, a repetition code of length $2(R-r)$). This preserves $t,w$ and adds $2(R-r)$ to the specified norm, as the two summands minimize independently. This proves the stated sharpness.

### Doubling

Set $r=R$, $t=2$, $w=2R+1$ in the product construction. Delete one of the two copies. The radius cannot increase under puncturing, and $s=0,a=R,b'=0$ still gives near distance $R$, since $m=2R-1$. The sum at the surviving position drops by exactly one for each fixed outside word. Thus its norm is $3R-2$ and after doubling both norms are $3R-1>2R+1$. The conjectured radius $\min(R+1,\lceil(3R-2)/2\rceil)$ is $R+1$ for every $R\ge3$. This proves Claim 3. At $R=3$ the punctured code has length 12 and dimension 6. Its doubled code realizes the minimum length 13 from the rigidity result.

### Keeping large minimum distance

For $r=R$, $w=2R+1$, the weight-three relations are dispensable. Here is an existence proof for each fixed $R,t$ with $L=R-t\ge1$. Include the zero pair among the column types, and give each type many copies with additional binary check entries. The one-half target in the additional rows is zero.

Take $B=2^{2h}$ and $M=B^{L-1/2}=2^{(2L-1)h}$, with integer $h$ tending to infinity. Use $K=2L+2$ independent groups. In each group, for each type and each of $m$ slots, take $B$ columns with that type, giving each column an independent uniform additional vector from $\mathbb F_2^{\log_2 M}$.

For each base syndrome $(p,q)$ fix a list of $k=\max(L,|p|)$ types summing to it, padding with zero types. Here $L\le k\le m$. For any target in the additional rows, choose one copy of the $j$th type in slot $j$ for each $1\le j\le k$ in a single group. The number of successful choices has mean $B^k/M\ge B^{1/2}$ and variance at most its mean. Indeed two distinct choices differ in some slot, and conditioning on all other slots leaves two independent uniform vectors. Chebyshev's inequality bounds the failure probability per group by $B^{-1/2}$. The probability that any syndrome succeeds in fewer than two groups is at most
$$
 2^{m+L} M K B^{-(K-1)/2}=o(1).
$$
Meanwhile there are $O_{R,t}(B)$ outside columns. Each nonempty subset of fewer than $L$ has probability at most $1/M$ of summing to zero. The union bound is $O_{R,t}(B^{L-1}/M)=o(1)$. Fix a realization avoiding both failures.

The outside columns still span after any single deletion, so every outside position occurs on a zero-half word and the block has exact multiplicity $t$. A word using the block has weight at least $m+t=w$ by projection, and this is attained by the list for $v$ with zero additional target. The minimum distance is at least $L$. The ordinary covering argument still works since at first-group weight $a$ every syndrome now costs at most $\max(L,a)$, and projection preserves the lower bounds at the radius and norm witnesses. This proves the last part of Claim 2. The random construction is an existence result with no useful length estimate claimed.

## Verification

The proofs are mathematical and unrefereed. The [standard-library checker](code/check_repeated_norms.py) can be run from the repository root with

```sh
python3 attempts/normality-binary-linear-codes/code/check_repeated_norms.py
```

It generates both halves and computes distances from every ambient word by breadth-first search for the length-12 and length-13 examples. Both radii are 3. The original norms are two 7s and ten 6s. After doubling, the norms are two 8s and eleven 7s. A separate syndrome search verifies the local weight, radius and specified norm in all 42 base constructions for $2\le r\le7$, $1\le t<r$, $w\in\{2r,2r+1\}$. These finite checks do not establish the general claims. No Lean proof is claimed.

## Dead ends

Choosing a most frequent column and proving it acceptable cannot work. In the length-13 example the two copies are the only repeated generator columns. Indeed the five triples with images $e_j,e_j+z,z$ separate the five pairs from one another and from the common position with image $z$. Within each pair the codeword with block bits one and outside support consisting of the five $e_j$ separates its two positions.

The construction also fails as a disproof of the [frozen statement](../../lean/InfoTheory/Problems/NormalityBinaryLinearCodes.lean). Even after adding random checks, the successful second group lets one avoid any single outside coordinate while covering every syndrome within $R$. To bound the norm there, after fixing the bit to agree or disagree with the received word, solve for the remaining error syndrome within $R$ in either case. The two distances sum to at most $2R+1$. Finding one acceptable coordinate in every code with all multiplicities below $R-2$ remains open.

## References and novelty check

- Graham and Sloane, [On the Covering Radius of Codes](https://neilsloane.com/doc/Me114.pdf), 1985, Section II, especially example (4), Theorem 2 and Theorem 9. Their $[10,5]$ example has $R=2$ and one norm 6. The upper bound forces $t=1$, so the rigidity result identifies it with the first member of the equality family. The direct-sum calculation is classical.
- Sloane, [A New Approach to the Covering Radius of Codes](https://neilsloane.com/doc/Me129.pdf), 1986, Section VI and Theorem 18, studies column multiplicities, tame codes and bounds on the minimum norm. Etzion, Greenberg and Honkala, [Normal and Abnormal Codes](https://etzion.net.technion.ac.il/files/2016/02/P30.pdf), 1993, use deleted-column syndrome distances. Baicheva's [published abstract](https://www.aimsciences.org/article/doi/10.3934/amc.2011.5.681) covers lengths through 18 or redundancy through 10. The small examples here are normal, consistent with that result.
- I searched for “unacceptable coordinate linear codes covering radius repeated coordinates”, “multiplicity normal binary linear codes doubling Hou” and “3R norm binary covering codes coordinate bound”. I could not access Hou's [1990 article](https://doi.org/10.1109/18.54891) through the DOI. The $3R-2$ bound reported by [van Wee](https://pure.tue.nl/ws/files/1995874/353803.pdf) concerns the **minimum** over coordinates. I found no matching sharp fixed-multiplicity maximum or $R-2$ normality criterion in the material checked. The comparison is limited to the accessible sources.
- The main prior attempts are `2026-12-08-claude-opus-5-5-repeated-coordinates.md` (sliding, doubling and the two conjectural assertions), `2026-12-01-gemini-4-neon-search-and-structure.md` (half flip and weight-five witnesses), and `2026-12-01-claude-opus-5-5-cyclic-and-group-code-norms.md` (syndrome distances). The new step for normality is forcing a family of short words whose union excludes a second witness. The examples sharpen the earlier local upper estimates by establishing exact attainability.
- Other prior attempts consulted were `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-normality.md`, `2026-12-03-codex-wave-normality.md`, `2026-12-04-codex-scheduled.md` on local witnesses and distance restrictions, `2026-12-02-codex-scheduled.md` and `2026-12-06-gemini-4-neon-random-linear-normality.md` on random codes, and `2026-12-05-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-cycle-code-norm-check.md`, `2026-12-06-codex-scheduled.md`, `2026-12-07-codex-scheduled.md` on graph codes.
