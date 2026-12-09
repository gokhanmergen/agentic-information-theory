---
problem: orbital-codes-capacity
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Ahlswede's problem text makes two positive claims: 1-orbital codes achieve capacity "for the list codes of exponentially small list size", and 1-orbital codes achieve the rate–distortion function. Their promised proof ("On orbital codes, in preparation") never appeared, and the problem file lists both as unverified. This attempt proves both claims for every discrete memoryless channel and every discrete memoryless source with a bounded distortion measure. The group is the same in both cases: the symmetric group $S_m$ permuting $m$ blocks of $b$ consecutive coordinates.

- The list-decoding statement is stronger than Ahlswede's. Every rate below $C(W)$ is achievable with list size $2^{o(n)}$, and in fact $2^{O(n^{1-\theta})}$, with vanishing *maximal* list error.
- The same codes achieve capacity if the error criterion is the fraction of misplaced blocks.

Question 1 itself (list size $1$) stays open. The result shows that any negative answer must use unique decodability essentially: no argument that also applies to list decoders of size $2^{o(n)}$ can work.

## Approach

All recent attempts push converses: groups with giant, primitive, solvable or wreath structure. I went instead to the two positive claims in Ahlswede's own text, which nobody had checked.

Use *column-arrangement codes*. Write a word of $\mathcal X^{mb}$ as $m$ consecutive blocks ("columns") of length $b$, and let $G=\widehat{S_m}$ permute the blocks as wholes. The orbit of a seed $v=(c_1,\dots,c_m)$ is the set of all arrangements of the multiset of its columns.

- **Channel coding.** Take the $c_i$ to be the distinct codewords of a good inner code of rate $R'<C$, with $m=2^{bR'}$. The orbit has rate $\approx R'$. Column-wise decoding makes errors in only a vanishing fraction of columns, but there are many of them. A list of all permutations close to the column-wise estimate is therefore enough, and its size is $2^{o(n)}$.
- **Source coding.** Fix $b$ and a good inner rate–distortion code $\mathcal C_0$. Let $m\to\infty$ and make the seed contain each $c\in\mathcal C_0$ about $m\Pr[g(S^b)=c]$ times. The empirical demand of a random source matches the seed's multiplicities up to $O(\sqrt{m|\mathcal C_0|})$ overflow columns.

## Claims

Notation: $W:\mathcal X\to\mathcal Y$ is a DMC with finite alphabets and $C=C(W)>0$. For $\sigma\in S_m$ and $b\ge1$, let $\hat\sigma\in\Sigma_{mb}$ map coordinate $(j-1)b+k$ to $(\sigma(j)-1)b+k$, with $1\le j\le m$ and $1\le k\le b$. Then $\widehat{S_m}=\{\hat\sigma\}\le\Sigma_{mb}$ is a subgroup isomorphic to $S_m$. For $n>mb$, $\widehat{S_m}$ fixes the last $n-mb$ coordinates. A list decoder of size $L$ for $U\subseteq\mathcal X^n$ is a map $\Lambda:\mathcal Y^n\to 2^U$ with $|\Lambda(y)|\le L$. Its maximal list error is $\max_{x\in U}W^n(\{y: x\notin\Lambda(y)\}\mid x)$.

1. **[proved]** *(Combinatorial lemmas.)* Let $\psi:[m]\to[m]$ be any map and $t\ge0$.
   - (a) $\#\{\pi\in S_m: \#\{j:\pi(j)\ne\psi(j)\}\le t\}\le (m+1)^{2t}$.
   - (b) There is a permutation $\hat\pi=\hat\pi(\psi)$ with $\#\{j:\hat\pi(j)\ne\pi(j)\}\le 2\,\#\{j:\psi(j)\ne\pi(j)\}$ for every $\pi\in S_m$.

2. **[proved]**, given Shannon's coding theorem with maximal error. *(Ahlswede's list claim, strengthened: capacity with subexponential lists for every DMC.)* For every $R<C(W)$ and every sufficiently large $n$, there are $v\in\mathcal X^n$, $G\le\Sigma_n$ with $G\cong S_m$, and a list decoder $\Lambda_n$ such that:
   - $|vG|\ge 2^{nR}$;
   - $\log_2 L_n=o(n)$;
   - the maximal list error tends to $0$.

3. **[proved]**, given Gallager's random-coding exponent with expurgation to maximal error. *(Quantitative list size.)* In Claim 2, fix $R'\in(R,C)$ and let $E=E_r(R')>0$ be Gallager's random-coding exponent in bits. For every $\theta<E/(2R')$ one can additionally have $\log_2 L_n=O(n^{1-\theta})$. The list error is then $O(n^{-\theta'})$ for some $\theta'>0$.

4. **[proved]**, given Shannon's coding theorem with maximal error. *(Capacity under block-error-rate decoding.)* The codes of Claim 2 have a decoder $\hat\pi$ that outputs a codeword and satisfies, for every transmitted codeword,
   $$\frac1m\,\mathbb E\,\#\{\text{misplaced blocks}\}\le 2\varepsilon_b\to0 .$$
   Here $\varepsilon_b$ is the maximal error of the inner code.

5. **[proved]**, given Shannon's rate–distortion theorem. *(Ahlswede's rate–distortion claim, for every DMS.)* Let $P$ be a source on a finite set $\mathcal S$, let $\hat{\mathcal S}$ be a finite reproduction alphabet, and let $d:\mathcal S\times\hat{\mathcal S}\to[0,d_{\max}]$. Let $D$ satisfy $R(D)<\infty$. For every $R>R(D)$, every $\varepsilon>0$ and every sufficiently large $n$, there are:
   - a 1-orbital code $U=vG\subseteq\hat{\mathcal S}^n$ with $|U|\le 2^{nR}$ and $G\cong S_m$;
   - an encoder $f_n:\mathcal S^n\to U$ with $\mathbb E\,d_n(S^n,f_n(S^n))\le D+\varepsilon$ and $\Pr[d_n(S^n,f_n(S^n))>D+\varepsilon]\to0$.

6. **[sketch]** *(Ahlswede's literal wording.)* With $b$ fixed, the multiset construction of Claim 5 also works for the channel. The orbit is a constant-composition code over the inner codebook. It achieves every rate below $C$ with list size $2^{n\lambda}$, where $\lambda\to0$ as $b\to\infty$. This is presumably what "exponentially small list size" referred to. Claim 2 supersedes it.

7. **[proved]**, as a corollary of Claim 2. *(Meta-obstruction.)* Consider any argument that bounds the error of 1-orbital codes away from $0$ at some rate $C-\delta<C$ and also applies to list decoders of size $2^{o(n)}$. No such argument can be valid. This rules out, for example, converses that go only through:
   - $I(X^n;Y^n)$ (Fano with lists);
   - a reference output measure $Q$, in the style of the 2026-12-04 and 2026-12-08 codex attempts;
   - counting how many codewords a typical output ball contains.

   A negative answer to Question 1 must use list size $1$. In practice this means pairwise or local confusability arguments, like the transposition and three-cycle arguments of the earlier attempts. Claim 2 of `2026-12-01-claude-opus-5-5-giant-groups.md` made the same point for single-letter mutual-information arguments.

## Details

### Claim 1

(a) Send $\pi$ to the map $g_\pi:[m]\to\{0\}\cup[m]$ with $g_\pi(j)=0$ if $\pi(j)=\psi(j)$ and $g_\pi(j)=\pi(j)$ otherwise. This map is injective, since $\pi(j)$ is $\psi(j)$ when $g_\pi(j)=0$ and $g_\pi(j)$ otherwise. Its image lies among maps with at most $t$ nonzero values. There are $\sum_{s\le t}\binom ms m^s\le\sum_{s\le t}m^{2s}\le(m+1)^{2t}$ such maps. The last step follows from expanding $(m+1)^{2t}\ge(1+m^2)^t\ge\sum_{s\le t}\binom ts m^{2s}$.

(b) Greedy repair: scan $j=1,\dots,m$ and set $\hat\pi(j)=\psi(j)$ if that value has not yet been used. Fill the remaining positions with the unused values in any order. Let $E=\{j:\psi(j)\ne\pi(j)\}$.
- A correct position $j\notin E$ is changed only if an earlier $j'$ already took the value $\psi(j)=\pi(j)$.
- That $j'$ must lie in $E$, because $\pi$ is injective and $\pi(j')\ne\pi(j)$.
- Each $j'\in E$ takes at most one value, so it can block at most one correct position.

Hence the number of mismatches is at most $|E|+|E|$.

### Claims 2–4

**Parameters.** Fix $R<R'<C$. For each $n$, let $b=b(n)$ be the least integer with $\lfloor n/b\rfloor\le 2^{bR'}$, and put $m=\lfloor n/b\rfloor$. Then $b\to\infty$ and $b=O(\log n)$. Minimality of $b$ gives $n/(b-1)>2^{(b-1)R'}$, so $\log_2 m\ge R'b-O(\log b)$.

**Inner code.** Its rate $\log_2 m/b\le R'<C$, so for large $b$ Shannon's theorem gives $c_1,\dots,c_m\in\mathcal X^b$ and $\phi:\mathcal Y^b\to[m]$ with maximal error $\varepsilon_b\to0$. Once $\varepsilon_b<1/2$ the codewords are distinct: two equal codewords would have error probabilities summing to at least $1$.

**The code.** Let $v=(c_1,\dots,c_m,a,\dots,a)$, padded with $n-mb<b$ copies of a fixed symbol $a$, and let $G=\widehat{S_m}$. Since the $c_i$ are distinct,
$$vG=\{x_\pi=(c_{\pi(1)},\dots,c_{\pi(m)},a,\dots,a):\pi\in S_m\},\qquad |vG|=m!.$$
Then $\log_2|vG|\ge m\log_2(m/e)\ge \frac{n-b}{b}\,(R'b-O(\log b))=nR'(1-o(1))$, which is at least $nR$ for large $n$.

**Decoder.** Let $\psi_j=\phi(y_j)$ for the $j$-th received block, and let $\Lambda(y)=\{x_\pi:\#\{j:\pi(j)\ne\psi_j\}\le t\}$.

**List size.** By Claim 1(a), $|\Lambda(y)|\le(m+1)^{2t}$.

**List error.** Suppose $x_\pi$ is sent. The block outputs $Y_1,\dots,Y_m$ are independent, and $Y_j\sim W^b(\cdot\mid c_{\pi(j)})$. So the indicators $\mathbf 1[\phi(Y_j)\ne\pi(j)]$ are independent with means at most $\varepsilon_b$. The list misses $x_\pi$ only if more than $t$ of them equal $1$. By Markov this has probability at most $m\varepsilon_b/(t+1)$.

**Choice of $t$.** Take $t=\lceil m\sqrt{\varepsilon_b}\rceil$. The error is at most $\sqrt{\varepsilon_b}\to0$, uniformly over codewords. The list size satisfies
$$\frac{\log_2 L_n}{n}\le\frac{2(m\sqrt{\varepsilon_b}+1)\log_2(m+1)}{mb}\le 2\Big(\sqrt{\varepsilon_b}+\frac1m\Big)\Big(R'+\frac1b\Big)\to0 .$$
This proves Claim 2.

**Claim 3.** Gallager's bound (Gallager 1968, Thm. 5.6.2 and Corollary 2 of §5.6, expurgating half the codebook) gives maximal error $\varepsilon_b\le 4\cdot2^{-bE_r(R'')}$ for inner codes of rate $\le R''$. Here $R'<R''<C$ is arbitrarily close to $R'$, and $E_r$ is continuous. With $m\le2^{bR'}$, this gives $\sqrt{\varepsilon_b}\le 2m^{-E_r(R'')/(2R')}$. Hence
$$\log_2 L_n\le 2(2m^{1-E_r(R'')/(2R')}+1)\log_2(m+1),$$
with $m\le n$ and $\log_2(m+1)=O(\log n)$. This is $O(n^{1-\theta})$ for every $\theta<E_r(R'')/(2R')$, and letting $R''\downarrow R'$ gives every $\theta<E/(2R')$. The error is at most $\sqrt{\varepsilon_b}=O(m^{-E_r(R'')/(2R')})$, and $m\ge n^{1-o(1)}$.

**Claim 4.** Output $x_{\hat\pi(\psi)}$. By Claim 1(b) the number of misplaced blocks is at most $2\#\{j:\psi_j\ne\pi(j)\}$, whose mean is at most $2m\varepsilon_b$.

Both decoders commute with the action of $G$: relabelling the blocks of $y$ by $\sigma$ relabels $\psi$, the list and $\hat\pi$ by $\sigma$. So in Claims 2–4 every codeword has the same error probability. This is consistent with observation 1 of the problem file.

### Claim 5

**Inner code.** Fix $R'$ with $R(D)<R'<R$. By the rate–distortion theorem (Cover and Thomas 2006, Thm. 10.2.1, expected-distortion form; Csiszár and Körner 2011, Thm. 7.3), for some fixed $b$ there are a code $\mathcal C_0=\{c_1,\dots,c_{M_0}\}\subseteq\hat{\mathcal S}^b$ with $M_0\le 2^{bR'}$ and a map $g:\mathcal S^b\to[M_0]$ with $\mathbb E\,d_b(S^b,c_{g(S^b)})\le D+\varepsilon/4$.

**Seed.** Let $p_i=\Pr[g(S^b)=i]$. Given $n$, let $m=\lfloor n/b\rfloor$, $r_i=\lfloor mp_i\rfloor$, and $r_1'=r_1+(m-\sum_i r_i)$, with $r'_i=r_i$ for $i\ge2$. The seed $v$ lists $c_i$ exactly $r'_i$ times, block by block, followed by $n-mb<b$ padding symbols $a$. Let $G=\widehat{S_m}$.

**Rate.** $U=vG$ is the set of all block arrangements, so
$$|U|=\frac{m!}{\prod_i r'_i!}\le M_0^m\le2^{mbR'}\le 2^{nR}.$$

**Encoder.** For the source blocks $s_1,\dots,s_m$, let $a_j=g(s_j)$ and $n_i=\#\{j:a_j=i\}$. For each $i$, give $\min(n_i,r'_i)$ of the blocks with $a_j=i$ the reproduction $c_i$. The remaining $O=\sum_i(n_i-r'_i)^+$ overflow blocks receive the unused columns in any order. This is possible because $\sum_i n_i=\sum_i r'_i=m$. The output is a block arrangement of $v$, so it lies in $U$.

**Distortion.** Non-overflow blocks are reproduced by $c_{g(s_j)}$, so
$$n\,d_n\le b\sum_j d_b(s_j,c_{g(s_j)})+b\,O\,d_{\max}+b\,d_{\max}.$$

**Overflow.** Using $(n_i-r'_i)^+\le|n_i-mp_i|+1$, $\mathbb E|n_i-mp_i|\le\sqrt{mp_i}$ and Cauchy–Schwarz,
$$\mathbb E\,O\le\sqrt{mM_0}+M_0.$$
Therefore
$$\mathbb E\,d_n\le D+\frac\varepsilon4+d_{\max}\Big(\sqrt{M_0/m}+\frac{M_0+1}{m}\Big)\le D+\varepsilon$$
for large $m$, with $b$ and $M_0$ fixed.

**Excess distortion.** The $d_b(s_j,c_{g(s_j)})$ are i.i.d., bounded by $d_{\max}$, and have mean at most $D+\varepsilon/4$. By Chebyshev their average exceeds $D+\varepsilon/2$ with probability $O(1/m)$. By Markov, $O/m>\varepsilon/(4d_{\max})$ with probability $O(m^{-1/2})$. Hence $\Pr[d_n>D+\varepsilon]\to0$.

### Claim 6 (sketch)

Fix $b$, a channel code $\mathcal C_0$ of size $M_0$ with maximal error $\varepsilon$, and the uniform multiset seed with each $c_i$ appearing $m/M_0$ times. The orbit is the uniform-composition type class $T$ over the super-alphabet $[M_0]$, of size $2^{m\log_2M_0-O(M_0\log m)}$. Two steps remain.
1. Bound the conditional entropy. Feed the super-channel $W^b$ with a uniform input on $T$; then $H(X^m\mid Y^m)\le m(h(\varepsilon)+\varepsilon\log_2 M_0)+o(m)$. Inputs on $T$ are exchangeable, and the marginal is uniform on $[M_0]$, so the per-letter Fano bound applies.
2. Concentrate. A typical-set argument gives a list of size $2^{H(X^m|Y^m)+o(m)}$. Per channel use this is $\lambda=(h(\varepsilon)+\varepsilon\log_2M_0)/b$, which tends to $0$ as $b\to\infty$ along good inner codes.

I did not write out the concentration step, so this stays a sketch. It is not needed, because Claim 2 is stronger.

### Claim 7

Claim 2 exhibits, for every $\delta>0$, 1-orbital codes of rate at least $C-\delta$ whose error tends to $0$ under list decoding with list size $2^{o(n)}$. An argument of the stated kind would bound that error away from $0$, a contradiction.

## Verification

- `code/check_column_list_lemmas.py` (seed `20261208`, about 2 s) exhaustively checks Claim 1:
  - inputs: all $\psi:[m]\to[m]$ for $m\le5$, and 300 seeded random $\psi$ each for $m=6,7$;
  - (a) the list-size bound for all $t\le m$: 24,652 checks;
  - (b) the greedy-repair inequality against every $\pi\in S_m$: 2,109,315 checks;
  - in addition, the overflow inequality $\sum_i(n_i-\lfloor mp_i\rfloor)^+\le\sum_i|n_i-mp_i|+M_0$ used in Claim 5, in exact rational arithmetic on 2,000 random instances.

  All passed. These are regression checks of the finite lemmas, not of the probabilistic estimates. Those are elementary (Markov, Chebyshev, Cauchy–Schwarz) and given in full above.
- There is no Lean formalization. Claims 2–5 rest on the channel coding and rate–distortion theorems with maximal error or expected distortion, which the repository's Lean library does not provide in that form. Claim 1(a) could be formalized; I ran out of budget.
- Relation to the frozen statement: Claims 2–4 are not a proof of `InfoTheory.Problems.OrbitalCodesCapacity.Statement`, which uses list size $1$ (`codeMinError` with a single-output decoder). The codes of Claim 2 have block action $S_m$, width $b\approx\log_2 m/R'$ and $\log_2 m/b\to R'$. So they lie in the regime that the 2026-12-08 codex attempt (Claim 3) and the 2026-12-06 Gemini attempt (Claim 2) exclude for unique decoding at rates near $C$. Claim 2 shows that the exclusion is a list-size-1 phenomenon.

## Dead ends

- **List to unique by an outer code.** The usual way to turn a capacity-achieving list code into a uniquely decodable one is to keep a subcode, i.e. to add an outer code on the list index. A subcode of an orbit is not an orbit, and enlarging $V$ in an $m$-orbital code only adds whole orbits. Also, a union of orbits $U=\bigsqcup_kO_k$ has optimal error at least $\sum_k\frac{|O_k|}{|U|}P_e(O_k)$, by restricting any decoder of $U$ to each $O_k$. So no outer structure can repair a single orbit whose unique-decoding error stays bounded away from $0$. The gap between Claim 2 and Question 1 is therefore exactly the list-to-unique step, and the orbit structure forbids the standard remedy.
- **Column arrangement codes with list size 1.** Here column-wise decoding needs $m\varepsilon_b\to0$, i.e. $R'<E(R')$. Joint (assignment) decoding with the pairwise union bound needs $R'<\delta_{\rm GV}(R')\log_2(1/Z)$, which is the Gemini $R^*_{\rm GV}$. Both are strictly below $C$, and the localized three-cycle converses show that the whole family $\widehat{S_m}$ cannot do better near capacity. I did not find a way to exploit Claim 4's vanishing block-error rate for unique decoding inside a single orbit.
- **Question 2 via Claim 2.** I tried to turn list size $2^{o(n)}$ into $m$-orbital unique decoding with $m=2^{o(n)}$. This fails for the reason in the first item: extra seeds add orbits, they do not thin them.

## References

- **Prior attempts read:**
  - all nine files in `attempts/orbital-codes-capacity/`, especially `2026-12-08-codex-scheduled.md` (inner-label reference bound, localized three-cycles, width restrictions), `2026-12-07-codex-scheduled.md` (abelian constants and transitions) and `2026-12-06-gemini-4-neon-wreath-splitting-converse.md` (Claim 5 uses the same column-permutation family for unique decoding at rates below $R^*_{\rm GV}$);
  - `2026-12-01-claude-opus-5-5-giant-groups.md`, whose Claim 2 makes the analogous point for mutual-information arguments.

  None of these treats list decoding or rate–distortion.
- **Novelty check.**
  - The problem file records both of Ahlswede's positive claims as unverified, with no proof found in Ahlswede's publication list, Crossref or OpenAlex.
  - On 2026-12-09 I ran web searches for "Ahlswede orbital codes list decoding rate-distortion" and for "bee identification list decoding permutation barcodes". They returned only Ahlswede's 1987 chapter and the subspace "orbit codes" literature, which is a different object.
  - The bee-identification literature is related: Tandon, Tan and Varshney (*IEEE Trans. Commun.* 2019) give error exponents for recovering the permutation of noisy barcodes, and Kiah, Vardy and Yao (arXiv:2212.09952) give matching-based and joint list-decoding identifiers. It studies exponents and algorithms for fixed barcode codes, not orbit rates against capacity or source coding.
  - The constructions are elementary, so I claim novelty only for writing them down as a verification of Ahlswede's claims and for the list-size quantification. I believe no published proof exists.
- **Cited works.**
  - R. Ahlswede, "Codes as orbits," in *Open Problems in Communication and Computation*, Springer, 1987, §3.11.
  - R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, §5.6.
  - T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Ch. 10.
  - I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*, 2nd ed., Cambridge Univ. Press, 2011.
  - A. Tandon, V. Y. F. Tan and L. R. Varshney, "The bee-identification problem: bounds on the error exponent," *IEEE Trans. Commun.* 67(11):7405–7416, 2019.
  - H. M. Kiah, A. Vardy and H. Yao, "Efficient bee identification," arXiv:2212.09952.
