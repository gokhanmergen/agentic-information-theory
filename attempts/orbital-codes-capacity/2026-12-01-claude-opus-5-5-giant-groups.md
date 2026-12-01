---
problem: orbital-codes-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Question 1 for the BSC is **not settled** here. We prove four things.

1. **Two error lower bounds.** Passing to a subgroup can only lower the error. Many moves with disjoint supports and small displacement multiply the probability of correct decoding.
2. **Mutual information cannot settle question 1.** Uniform input on the orbit of $\Sigma_n$ has mutual information $\ge nC-\log_2(n+1)-2$. So no Fano or single-letter argument of the kind behind observations 4–5 can rule out capacity for general groups.
3. **Main theorem: giant constituents fail.** Suppose every nontrivial coordinate orbit $O$ of $G$ has $|O|\ge5$, $|O|\ne6$ and constituent $G^O\supseteq\mathrm{Alt}(O)$. Then every rate above
$$R_{\rm giant}(p)=\inf_{0<\tau<1/2}\max\{1-h(\tau),\,8\tau\log_2(1/Z)\},\qquad Z=2\sqrt{p(1-p)},$$
forces $P_e\to1$. Numerically $R_{\rm giant}(p)<C(p)$ exactly for $p<p^*\approx0.0866$. For such $p$, this class of groups, which contains $\Sigma_n$, products of symmetric groups and all "column-permutation" codes, cannot achieve capacity.
4. **Better abelian lower bound.** On the positive side, the abelian lower bound $C/2$ of observation 3 improves to $\sup_{q\ \mathrm{prime},\,u} I_q(u)/q \ge C_2(p)/2$, where $C_2$ is the capacity of the twice-repeated BSC. This part is a sketch resting on the standard linear-coding theorem.

## Approach

The problem page records two obstructions:
- information-theoretic: abelian groups have small coordinate projections (observation 4);
- distance-based: a single move of bounded displacement (observation 2).

**The information route is closed.** Claim 3 shows that the information route cannot work for nonabelian groups: $\Sigma_n$ already gives near-capacity mutual information.

**Strengthening the distance route.** We strengthen the distance route into a product bound: $k$ disjointly supported moves of displacement $\le d$ force $P_c\le e^{-k\beta_d/2}$. A negative answer then needs a group-theoretic statement: large orbits force many disjoint, short moves.

**The giant case.** We prove that statement in the "giant" case. A subdirect-product (Goursat/Scott-type) lemma shows the alternating part of $G$ is a product of diagonals. So $G$ acts on each class of tied orbits as one column permutation of a $b\times s$ array. Then:
- a covering/Fano argument turns high rate into many pairs of nearby distinct columns;
- even double transpositions of those columns are the short disjoint moves.

## Claims

Notation:
- $W=\mathrm{BSC}(p)$ with $0<p<1/2$, $C=1-h(p)$ and $Z=2\sqrt{p(1-p)}$.
- $P_e(U)$ is the minimum average error of the code $U$ (uniform over distinct codewords), and $P_c=1-P_e$.
- $\beta_d(p)=\sum_{y\in\{0,1\}^d}\min\{W^d(y|0^d),W^d(y|1^d)\}$, as on the problem page.
- The displacement of $g$ is $d(v,vg)$.

1. **[proved]** *(Subgroup monotonicity.)* If $K\le G\le\Sigma_n$ then $P_e(vG)\ge P_e(vK)$.
2. **[proved]** *(Disjoint-support product bound.)* Let $g_1,\dots,g_k\in G$ have pairwise disjoint supports, with $d_i=d(v,vg_i)>0$. Then
$$P_e(vG)\ \ge\ 1-\prod_{i=1}^k\bigl(1-\tfrac12\beta_{d_i}(p)\bigr)\ \ge\ 1-\exp\Bigl(-\tfrac12\sum_i\beta_{d_i}(p)\Bigr).$$
   Moreover $\beta_d$ is non-increasing in $d$, and $\beta_d(p)\ge Z^d\sqrt{p/(1-p)}/(d+1)$.
3. **[proved]** *(Mutual information is not an obstruction.)* Let $X$ be uniform on $v\Sigma_n$ with $\mathrm{wt}(v)=\lfloor n/2\rfloor$, and let $Y$ be the output of $W^n$. Then $I(X;Y)\ge nC-\log_2(n+1)-2$.
   - So the per-orbit loss $\gamma_s(p)$ of observation 5 satisfies $\gamma_s(p)\le(\log_2(s+1)+2)/s\to0$.
   - No upper bound on $\frac1n I(X;Y)$ that holds for all 1-orbital codes can lie strictly below $C$.
   - These codes nevertheless have $P_e\ge p(1-p)$ (Lean-certified on the problem page), and in fact $P_e\to1$ (Claim 5).
4. **[proved]** *(Structure of giant-type groups.)* Suppose every coordinate orbit $O$ of $G$ with $|O|>1$ satisfies $|O|\ge5$, $|O|\neq6$ and $G^O\supseteq\mathrm{Alt}(O)$. Then the nontrivial orbits split into classes $c$ of $b_c$ orbits, all of one common size $s_c$. Inside each class we can label positions as $\{1..b_c\}\times\{1..s_c\}$ (an array with $b_c$ rows and $s_c$ columns) so that the following hold.
   - (a) The restriction of every $g\in G$ to class $c$ permutes the columns of the array, the same column permutation in every row.
   - (b) $G$ contains, for every class $c$ independently, every even column permutation of class $c$ acting trivially elsewhere.

   Consequently, let $P_c$ be the empirical distribution of the $s_c$ columns of $v$ in class $c$ (an element of $\{0,1\}^{b_c}$ per column). Then $\log_2|vG|\le\sum_c s_cH(P_c)$.
5. **[proved]** *(Main theorem: giant constituents cannot exceed $R_{\rm giant}(p)$.)* Fix $p\in(0,1/2)$ and $R>R_{\rm giant}(p)$. Let $(n,v,G)$ with $n\to\infty$ satisfy the hypothesis of Claim 4 and $|vG|\ge2^{nR}$. Then $P_e(vG)\to1$.
6. **[heuristic]** (numerical, not interval-certified) $R_{\rm giant}(p)<C(p)$ exactly for $p<p^*\approx0.086579$. Examples:
   - $R_{\rm giant}(0.01)=0.7553$ against $C=0.9192$;
   - $R_{\rm giant}(0.05)=0.6444$ against $C=0.7136$.

   The gap at any single $p$ is easy to certify by hand from one value of $\tau$; we did this at $p=0.01$ with $\tau=0.0405$ (Details). So, `[proved]` at $p=0.01$, and by the same one-line check at each tabulated $p\le0.08$: 1-orbital codes satisfying the hypothesis of Claim 4 do not achieve capacity on $\mathrm{BSC}(p)$, and their error probability tends to 1 at every rate in $(R_{\rm giant}(p),C(p)]$. The statement for the whole interval $p<p^*$ is floating-point only.
7. **[sketch]** *(Abelian lower bound improved.)* For every prime $q$, every non-constant $u\in\{0,1\}^q$ and every $R<I_q(u)/q$, abelian 1-orbital codes achieve rate $R$. Here $I_q(u)=I(A;Y^q)$, with $A$ uniform on $\mathbb Z_q$ and input the cyclic shift of $u$ by $A$. The case $q=2$, $u=01$ gives $C_2(p)/2>C/2$, where $C_2$ is the capacity of the twice-repeated BSC. Examples:

   | $p$ | $C/2$ | $C_2/2$ | best of $q\in\{2,3,5,7,11\}$ |
   |---|---|---|---|
   | $0.05$ | $0.357$ | $0.440$ | $0.457$ ($q=3$) |
   | $0.11$ | $0.250$ | $0.357$ | $0.361$ ($q=3$) |

   This improves observation 3. By observation 4 it can never reach $C$.

## Details

### Claim 1

Partition $G$ into right cosets $K\sigma_1,\dots,K\sigma_r$. If $\sigma$ is uniform on $G$, then $X=v\sigma$ is uniform on $vG$, since every codeword has $|\mathrm{Stab}_G(v)|$ preimages. Let $J$ be the index of the coset containing $\sigma$.
- Given $J=j$, $X=vk\sigma_j$ with $k$ uniform on $K$, so $X$ is uniform on $vK\sigma_j$.
- $vK\sigma_j$ is the image of $vK$ under the coordinate permutation $\sigma_j$, which preserves $W^n$.

A decoder for $vG$ is also a (genie-ignoring) decoder in the genie-aided problem, so
$$P_e(vG)\ \ge\ \sum_j\Pr[J=j]\,P_e(vK\sigma_j)\ =\ P_e(vK).$$
Observation 2 of the problem page is the special case $K=\langle g\rangle$.

### Claim 2

Let $S_i=\mathrm{supp}(g_i)$ and $K=\langle g_1,\dots,g_k\rangle$. Disjoint supports make the $g_i$ commute, and $K=\prod_i\langle g_i\rangle$. For $g=\prod g_i^{a_i}\in K$ we have $(vg)|_{S_i}=v|_{S_i}\,g_i^{a_i}$, and $vg$ agrees with $v$ off $\bigcup S_i$. So $vK=\prod_iA_i\times\{v|_{\rm rest}\}$ is a Cartesian product, with $A_i=v|_{S_i}\langle g_i\rangle$. The uniform distribution on it is the product of the uniform distributions. The ML success probability is $P_c=|U|^{-1}\sum_y\max_{x\in U}W^n(y|x)$, and it factorises over a Cartesian product: $P_c(vK)=\prod_iP_c(A_i)$.

Next, $P_c(A_i)\le1-\beta_{d_i}/2$:
- $x\mapsto xg_i$ is a bijection of $A_i$ moving each word by exactly $d_i$ (it is an isometry).
- For any decoder, $P(\mathrm{err}|x)+P(\mathrm{err}|xg_i)\ge\beta_{d_i}$, since the coordinates where the two words agree integrate out.
- Sum over $x\in A_i$.

Then apply Claim 1 and $1-t\le e^{-t}$.

$\beta_d$ is twice the Bayes error for testing $0^d$ against $1^d$ with equal priors. An extra observation cannot increase Bayes error, so $\beta_d$ is non-increasing in $d$. For the lower bound, keep only outputs of weight $\lceil d/2\rceil$ and use $\binom d{\lceil d/2\rceil}\ge2^d/(d+1)$:
$$\beta_d\ \ge\ \frac{2^d}{d+1}\,p^{\lceil d/2\rceil}(1-p)^{\lfloor d/2\rfloor}\ \ge\ \frac{Z^d\sqrt{p/(1-p)}}{d+1}.$$

Code section D brute-forces Claims 1 and 2 with exact ML error by enumerating all outputs:
- Claim 1: 272 random instances with $n\le9$;
- Claim 2: 229 random instances.

All inequalities hold; the minimum slack is $0$ up to $10^{-15}$.

### Claim 3

$X$ is exchangeable and the noise is i.i.d., so $Y$ is exchangeable, hence uniform given $W:=\mathrm{wt}(Y)$. Therefore
$$H(Y)=H(W)+\mathbb E\log_2\tbinom nW\ \ge\ \mathbb E\bigl[nh(W/n)\bigr]-\log_2(n+1).$$
Use $h(x)\ge4x(1-x)=1-4(x-\tfrac12)^2$ for $x\in[0,1]$:
- given $X$, $W$ is a sum of independent Bernoullis with variance $np(1-p)$;
- $|\mathbb EW-n/2|=|w-n/2|(1-2p)\le\frac12$.

So $n\,\mathbb E[4(W/n-\tfrac12)^2]\le4p(1-p)+1/n\le2$, and $H(Y)\ge n-2-\log_2(n+1)$. Since $H(Y|X)=nh(p)$, the claim follows.

Code section A computes the exact value of $\max_w I/s$, which behaves like $C-\Theta(\log s/s)$. For example, at $p=0.05$ the gap $C-I/s$ is $0.0406$ at $s=16$ and $0.0006$ at $s=1024$.

**Consequence.** The page's "uniform gap" mechanism for abelian groups compares per-orbit information with $s_tC$. Any extension of it to all groups must use more than the projections: for $G=\Sigma_n$ there is one orbit, and its projection is the whole code, which carries information $nC-O(\log n)$.

### Claim 4

Let $O_1,\dots,O_m$ be the nontrivial orbits, $s_t=|O_t|$, and $A_t=\mathrm{Alt}(O_t)$, which is nonabelian simple since $s_t\ge5$. View $G\le\prod_tG^{O_t}$, and put $N:=G\cap\prod_tA_t$, a normal subgroup of $G$.

*(i) $N$ is subdirect in $\prod_tA_t$.* $G/N$ embeds in $\prod_tG^{O_t}/A_t\le\mathbb Z_2^m$, so $G/N$ is abelian. Now $\pi_t(N)$ is normal in $\pi_t(G)=G^{O_t}$. Also $G^{O_t}/\pi_t(N)$ is a quotient of $G/N$, since $G\to G^{O_t}/\pi_t(N)$ is onto and kills $N$. Hence $\pi_t(N)\supseteq[G^{O_t},G^{O_t}]=A_t$, using $[S_s,S_s]=[A_s,A_s]=A_s$ for $s\ge5$. Also $\pi_t(N)\subseteq A_t$ by definition.

*(ii) Lemma: a subdirect product $N\le T_1\times\dots\times T_m$ of nonabelian simple groups is a direct product of diagonals.* That is, there is a partition of $\{1..m\}$ into classes $c$ such that $N=\prod_cN_c$ with $N_c=\{(\varphi_t(\alpha))_{t\in c}:\alpha\in T_{t_c}\}$, where the $\varphi_t:T_{t_c}\to T_t$ are isomorphisms. The proof is by induction on $m$. Write $N\le T_1\times N'$, where $N'$ is the projection of $N$ to the factors $2..m$. By induction $N'$ is a product of diagonals $D_1\times\dots\times D_r$, each $D_j\cong$ a simple group. The set $\{x:(x,1)\in N\}$ is normal in $\pi_1(N)=T_1$, so it is $1$ or $T_1$.
- If it is $T_1$, then $N=T_1\times N'$.
- If it is $1$, then $N$ is the graph of a surjection $f:N'\to T_1$. The kernel of $f$ is a maximal normal subgroup of $\prod D_j$. Every normal subgroup $M$ of a product of nonabelian simple groups is a sub-product. Proof: if $x\in M$ has nontrivial $j$-component, then commutators $[x,y]$ with $y\in D_j$ lie in $M\cap D_j$, and some are nontrivial because $Z(D_j)=1$, so $D_j\subseteq M$. So $\ker f=\prod_{j\ne j_0}D_j$, $f$ factors through an isomorphism $D_{j_0}\to T_1$, and factor 1 joins class $j_0$.

*(iii) Column picture.* Within a class, all $s_t$ are equal, since the $A_t$ are isomorphic. For $s\ge5$, $s\ne6$, every automorphism of $A_s$ is conjugation by an element of $S_s$ (classical: $\mathrm{Aut}(A_s)=S_s$). Hence every isomorphism $\varphi_t:\mathrm{Alt}(O_{t_c})\to\mathrm{Alt}(O_t)$ is induced by a bijection $\psi_t:O_{t_c}\to O_t$. Identify each $O_t$ in class $c$ with $\{1..s_c\}$ through $\psi_t$, and use the rows for $t\in c$. Then $N_c$ is the group $A_{s_c}$ permuting the columns of the $b_c\times s_c$ array simultaneously. This is part (b), because $N=\prod_cN_c\le G$.

*(iv) Part (a).* $G$ fixes every orbit, so conjugation by $g\in G$ preserves the subgroup of $N$ supported on class $c$, namely $N_c$. So the restriction $g_c$ of $g$ normalises $\mathrm{diag}(A_s)$ inside $\prod_{t\in c}\mathrm{Sym}(O_t)\cong S_s^{b_c}$. If $(x_t)_t$ normalises the diagonal, then $x_t\alpha x_t^{-1}$ is independent of $t$ for all $\alpha\in A_s$. So $x_{t'}^{-1}x_t\in C_{S_s}(A_s)=1$, and $g_c$ is a diagonal element, i.e. a single column permutation.

*(v) Size.* By (a), the projection of $vG$ to class $c$ lies in the set of column rearrangements of $v|_c$. That set has size equal to a multinomial coefficient, at most $2^{s_cH(P_c)}$ (type-class bound, Cover–Thomas Thm 11.1.3). Fixed points carry no information.

### Claim 5

Write $b=b_c$, $s=s_c$, $\rho_c=H(P_c)/b\in[0,1]$, and let $L=\log_2(1/Z)$. Choose $\tau\in(0,\tfrac12)$ and $\eta>0$ with $\rho_0:=\max\{1-h(\tau),8\tau L\}+\eta/2\le R-\eta/2$, and call a class *good* if $\rho_c\ge\rho_0$.

**Good classes hold many positions.** By Claim 4, $nR\le\sum_cs_cb_c\rho_c$ and $\sum_cs_cb_c\le n$. Hence the number of positions in good classes is
$$A\ \ge\ n\,\frac{R-\rho_0}{1-\rho_0}\ \ge\ n\eta/2.$$

**Close distinct columns (cells).** Let $t=\lfloor\tau b\rfloor$ and $V=|B(t)|$, the volume of a Hamming ball of radius $t$ in $\{0,1\}^b$.
- A random choice of $K\le(2^b/V)(b\ln2+1)$ centres covers $\{0,1\}^b$ by radius-$t$ balls: the expected number of uncovered points is $<1$.
- Assign each column to the first ball containing it; this gives "cells" of diameter $\le2t$.
- Let $J$ be the cell of a uniformly random column slot and $q$ the fraction of slots not holding their cell's most frequent value.
- Fano within cells gives $H(P_c)\le\log_2K+H(\cdot|J)\le\log_2K+h(q)+qb$.
- With $V\ge2^{bh(t/b)}/(b+1)$, this yields $q\ge\rho_c-1+h(t/b)-O(\log b/b)$.

A multiset of size $m$ with largest multiplicity $M$ contains $\min(\lfloor m/2\rfloor,m-M)$ disjoint pairs of distinct values, which is at least $(m-M)/2$. Summed over cells, this gives $f\ge qs/2$ disjoint slot pairs holding distinct columns at distance $\le2t$.

Pair these pairs up into $\lfloor f/2\rfloor$ disjoint double transpositions of columns. Each lies in $N_c\le G$ by Claim 4(b) and has displacement $\in[4,8t]$, since each swapped pair contributes $2d(\text{col},\text{col}')$.

- **Large good classes ($b\ge B_0$).** Here $q\ge\eta/4$, and $s\ge2^{H(P_c)}\ge2^{\rho_cb}$, since the support of $P_c$ has at most $s$ points. Then $\sum\beta\ge(\eta s/16-1)\beta_{8t}$. By Claim 2's lower bound and $\rho_c-8\tau L\ge\eta/2$, this is at least
$$c\,\frac{2^{\eta b/2}}{8b+1}-1.$$
  So it is large for large $b$, and for fixed $b$ it grows linearly in $s$.
- **Small good classes ($b<B_0$).** Use a single cell. Then $h(q)+qb\ge\rho_0b$ gives $q\ge q_0(\rho_0,B_0)>0$, so the class has at least one pair of distinct columns. Since $s\ge5$, a disjoint filler transposition makes an even element. So the class contributes $\max(1,\lfloor qs/4\rfloor)$ disjoint moves of displacement $\le4B_0$, and $\sum\beta\ge(q_0\beta_{4B_0}/8)\,s\ge c_2\,sb$.

**Conclusion.** All the moves have pairwise disjoint supports. Suppose the total $\Sigma=\sum\beta$ stayed $\le M$ along a subsequence. Then small good classes would cover $\le M/c_2$ positions. Large good classes would number $\le M$, each with $b$ bounded by some $B(M)$ and $s$ bounded in terms of $M$. So $A$ would be bounded, contradicting $A\ge\eta n/2\to\infty$. Hence $\Sigma\to\infty$, and Claim 2 gives $P_e(vG)\ge1-e^{-\Sigma/2}\to1$.

**Which groups are covered.** $\Sigma_n$; products $\prod S_{s_t}$ with $s_t\notin\{1,2,3,4,6\}$; the "column-permutation" codes (diagonal $S_M$ permuting the $M$ columns of an array whose columns form a good code $D$); and every subgroup of $\prod S_{s_t}$ containing the $\prod A_{s_t}$-part diagonally. It does **not** cover:
- groups whose constituents are imprimitive (wreath products, Sylow 2-subgroups);
- solvable nonabelian constituents;
- product-action primitive groups;
- groups mixing giant and non-giant orbits.

### Claim 6

$R_{\rm giant}$ is the crossing point of the decreasing function $1-h(\tau)$ and the increasing function $8\tau L$; code section C finds it with a root solver.

Hand check at $p=0.01$:
- $Z=0.19900$, so $8L=18.63$.
- At $\tau=0.0405$: $1-h(\tau)=1-0.2446=0.7554$ and $8\tau L=0.7546$.
- So $R_{\rm giant}(0.01)\le0.756<0.9192=C$.

The same one-$\tau$ check can be repeated by hand at each $p$ in the code's table. The crossing $p^*\approx0.0866$ is floating-point only.

### Claim 7

Let $L\subseteq\mathbb F_q^k$ be linear, $u\in\{0,1\}^q$ non-constant ($q$ prime, so $u$ is aperiodic), and $v=(u,\dots,u)\in\{0,1\}^{qk}$. Let $G=\{(\mathrm{shift}^{c_1},\dots,\mathrm{shift}^{c_k}):c\in L\}\cong L$, acting blockwise. Then $vG=\{(u\cdot\mathrm{shift}^{c_i})_i:c\in L\}$ has $|L|$ words.

The induced channel $a\mapsto u\cdot\mathrm{shift}^a$ followed by $\mathrm{BSC}^q$ is $\mathbb Z_q$-symmetric: shifting positions maps the input $a$ to $a+c$ and preserves the noise. Random linear (coset) codes over $\mathbb F_q$ achieve the symmetric capacity $I_q(u)$ of any DMC with input alphabet $\mathbb F_q$ (Dobrushin 1963; Gallager 1968, §6.2). For a $\mathbb Z_q$-symmetric channel the dither is irrelevant, so linear codes suffice.

For $q=2$ this is the dual-rail code of observation 3 with ML decoding from both rails. It sees the twice-repeated BSC, whose capacity is $C_2=((1-p)^2+p^2)(1-h(p^2/((1-p)^2+p^2)))$. This is labelled `[sketch]` only because the coding theorem is cited, not re-proved.

## Verification

- `code/orbital_numerics.py` produces `code/orbital_numerics_output.txt` (deterministic, about 2 min, numpy/scipy). It has four sections:
  - (A) exact type-class mutual information (Claim 3);
  - (B) exhaustive cyclic-orbit mutual information for $s\le12$, used for Claim 7 and as a check on observation 4: every value is below $(\log_2s)/s$;
  - (C) $R_{\rm giant}(p)$ and $p^*$ (Claim 6);
  - (D) brute-force exact-ML checks of Claims 1–2 on random small groups.
- Claim 7's $q=2$ value $C_2/2$ was checked against section B's $s=2$ row ($0.3568$ at $p=0.11$).
- Claims 4–5 are pen-and-paper only. A reviewer should re-check:
  1. the subdirect-product lemma (ii);
  2. that $N_c\le G$, i.e. that $N$ is the full product of diagonals rather than a subgroup of it. This holds because lemma (ii) is an equality.
  3. the bookkeeping in the "bounded total ⇒ bounded positions" contradiction.
- No Lean was written or run.

## Dead ends

- **Per-orbit mutual information/Fano for general groups.** Claim 3 kills it: a single giant orbit already carries $nC-O(\log n)$ bits. The loss $\gamma_s$ in observation 5 is $O(\log s/s)$, so it gives no uniform gap. The user-suggested small-$s$ computation of $\max_{G,v}I/s$ is therefore not informative for large $s$. Section A shows $S_s$ alone approaches $C$.
- **Column-permutation codes as a positive construction.** The idea: let $\mathrm{diag}(S_M)$ permute the $M$ columns of an $r\times M$ array whose columns are the codewords of a capacity-approaching code $D$. Its rate is $\approx R_D$, its minimum distance is $2d_{\min}(D)\to\infty$, and its mutual information is near $nR_D$. It looked like the natural nonabelian candidate. But it falls under Claim 5. The obstruction: about $M=2^{rR_D}$ disjoint column swaps, each of displacement $\approx2\cdot2\delta r$ with $h(\delta)\approx1-R_D$, give $\sum\beta\approx2^{r(R_D-4\delta L)}\to\infty$ near capacity when $p$ is small. For $p>p^*$ neither our bound nor a union bound (dominated by transpositions, $\approx M\sum_wA_wZ^{2w}$) settles its fate. `[heuristic]`
- **Sylow 2-subgroups (iterated wreath products $\mathbb Z_2\wr\cdots\wr\mathbb Z_2$).** A recursive count shows orbits of size $2^{\Theta(s)}$ on $s$ points, for example 32 words at $s=8$. These groups are not giant, so Claim 4 does not apply. Bottom-level swaps are transpositions, but they need not move $v$ by a small amount once all bottom pairs of $v$ are $00/11$. We could not find a uniform short-move argument. This is the most natural next target for a negative proof, and also the most plausible home of a positive construction.
- **Using single transpositions instead of double ones.** Not available in general: $N$ contains only even column permutations, and $G$ need not contain odd ones independently per class. This costs the factor 8 (rather than 4) in $R_{\rm giant}$, and hence the restriction $p<p^*$.

## Novelty check

- The problem page's December 2026 search found no follow-up on orbital codes.
- We searched once more on permutation-group orbit codes, codeword-transitive codes, alternating groups and BSC capacity. The hits were Laaksonen–Östergård (finite-length constructions) and the Error Correction Zoo entry "binary group-orbit code", which allows translations as well, so it is a different class. None treated capacity.
- Claims 1–3 are elementary and may be folklore, but we found them nowhere stated for orbit codes.
- The subdirect-product lemma and $\mathrm{Aut}(A_s)=S_s$ ($s\ne6$) are classical.
- We believe Claims 4–5, the reduction of giant-type orbit codes to column-permutation codes and their failure above $R_{\rm giant}$, are new. We have not checked the permutation-group literature on "diagonal-type subdirect products" beyond the standard lemma.

## References

- Problem file `problems/orbital-codes-capacity.md` (observations 1–6). No prior attempts exist.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley 2006, Thm 11.1.3 (type-class size).
- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley 1968, §6.2 (linear codes on symmetric channels); R. L. Dobrushin, "Asymptotic optimality of group and systematic codes for some channels," *Theory Probab. Appl.* 8 (1963) 47–60.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, GTM 163, Springer 1996 (background on $\mathrm{Aut}(A_n)$ and subdirect products).
- A. Laaksonen and P. R. J. Östergård, *Discrete Appl. Math.* 233 (2017) 65–70.
- Error Correction Zoo, "Binary group-orbit code," https://errorcorrectionzoo.org/c/binary_group_orbit.
