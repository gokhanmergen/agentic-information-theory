---
problem: list-decoding-zero-error-capacity
date: 2026-12-05
attempter: codex-scheduled
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

A trifferent code with subexponential inverse density in its affine span has asymptotic rate at most about $0.37843$ bits per coordinate, improving the previous $\tfrac13\log_2 3\approx0.52832$ bound. A polynomial rank estimate limits repeated short differences. An averaging argument over translates of a Hamming ball converts this estimate to a rate bound and also improves the prior bound for codes of subexponential inverse normalized additive energy. A stronger bound applies above density $1/3$ in the affine span. The unrestricted strict rate inequality remains open.

## Approach

The original problem asks for an exponential improvement over $(3/2)^n$ for arbitrary trifferent codes. I used the same three-word predicate as the frozen Lean statement. For a pair with a prescribed difference, the product over its differing coordinates of linear factors vanishing at the third symbol gives a sparse evaluation matrix. I tried using the resulting bound on short differences in a rate–distance converse. Bounding how often a short difference occurs suffices for the Hamming-ball argument after averaging over all translates inside the affine span.

## Claims

Represent a nonempty code by $C=a+L(A)$, where $A\subseteq V=\mathbb F_3^k$, $k$ is the affine dimension, and $L\colon V\to\mathbb F_3^n$ is linear and injective. Put $\rho=|A|/3^k$. Write $m(k,j)$ for the number of monomials in $k$ variables with exponents in $\{0,1,2\}$ and total degree at most $j$. Define $g(t)=2t-\tfrac32t^2$ and $H_3(t)=[t\ln 2-t\ln t-(1-t)\ln(1-t)]/\ln3$, with the usual continuous endpoint values.

1. **[proved]** For each $u\ne 0$ of encoded weight $w=\operatorname{wt}(L(u))$,
   $$
   \frac{|A\cap(A-u)|}{3^k}\le 3^{1-k}m(k,\lfloor w/2\rfloor).
   $$
2. **[proved]** For integers $0\le r\le 2n/3$ and $1\le d\le n$, let $V_3(n,r)=\sum_{j=0}^r\binom nj 2^j$, $\theta=1-ng(r/n)/(d+1)$, and $\eta=3^{1-k}m(k,\lfloor d/2\rfloor)$. If $\theta\rho^2>\eta$, then
   $$
   |C|\le \frac{\rho^2}{\theta\rho^2-\eta}\frac{3^n}{V_3(n,r)}.
   $$
   In particular, for any sequence with $-\ln\rho=o(n)$,
   $$
   \limsup_{n\to\infty}\frac{\log_2 |C|}{n}\le R_*\log_2 3\approx 0.37843,
   $$
   where $R_*=g(t_*)/2=1-H_3(t_*)$ and $t_*$ is the unique intersection in $(0,2/3)$. Even for $-\ln\rho\le 10^{-7}n$, the rate is at most $\tfrac{6}{25}\log_2 3$ for all sufficiently large $n$.
3. **[proved]** The bound $R_*\log_2 3$ also holds if $H(X-X')-\ln|C|=o(n)$ for independent uniform $X,X'$ on $C$, with entropy in nats. It holds under the same condition with addition, and if $E(C)/|C|^3=\exp(-o(n))$, where $E(C)$ is the number of ordered quadruples with equal pair differences.
4. **[proved]** If $\rho>1/3$ and $-\ln(\rho-1/3)=o(n)$, the asymptotic rate is at most $(\log_2 3)/4.55\approx0.34834$ bits per coordinate. The ambient linear code $L(V)$ may fail trifference.

## Details

### 1. A polynomial for repeated differences

Coordinate translations preserve trifference, so take $a=0$ and let $\ell_i$ be the coordinate forms of $L$. Fix $u\ne0$, put $S=\{i:\ell_i(u)\ne0\}$, and write $B=A\cap(A-u)$. Over $\mathbb F_3$ form the matrix indexed by $x,z\in B$ with entries
$$
K(x,z)=\prod_{i\in S}\left(1+\frac{\ell_i(z-x)}{\ell_i(u)}\right).
$$
For a fixed $x\in B$, the known codewords $L(x)$ and $L(x+u)$ agree off $S$. In coordinate $i\in S$ the third symbol is $\ell_i(x)-\ell_i(u)$, where the factor in $K$ vanishes. By trifference, $K(x,z)=0$ for every $z\in B\setminus\{x,x+u\}$. The two possible entries are $K(x,x)=1$ and $K(x,x+u)=(-1)^w$ when the latter column is present.

Partition $B$ by lines parallel to $u$. A line with at most one point in $A$ contributes zero rows. A line with two points in $A$ contributes one row and column with a unit diagonal. A full line contributes a three-by-three block with unit diagonal and one cyclic off-diagonal. Its restriction to any two rows and the same two columns is triangular up to reordering, with unit diagonal. Thus the matrix has rank at least $2|B|/3$.

The kernel polynomial has total degree at most $w$ in the two $k$-variable blocks. Reducing exponents by $t^3=t$ on field inputs preserves evaluations and cannot increase degree. Each resulting monomial has degree at most $\lfloor w/2\rfloor$ in at least one block. Assign a monomial low in both blocks to the first. Grouping by the low-degree monomial in the assigned block writes $K$ as a sum of at most $2m(k,\lfloor w/2\rfloor)$ outer products. Comparing ranks proves Claim 1. The kernel is a normalized support polynomial evaluated at $z-x+u$. Alfarano et al. use such polynomials to bound the weight of maximal words in a linear code. Here the translated evaluation matrix and the degree split of Croot–Lev–Pach bound multiplicities of repeated differences in an arbitrary subset of the parent.

A uniform monomial exponent in each variable is uniform on $\{0,1,2\}$ with mean one. For $k>0$ and $d<2k$, Hoeffding's inequality gives the convenient estimate
$$
3^{1-k}m(k,\lfloor d/2\rfloor)
\le 3\exp\left[-\frac{(k-d/2)^2}{2k}\right].
$$

### 2. Averaging over translates of a Hamming ball

A Hamming ball of radius $r$ with some center $y\in\mathbb F_3^n$ contains at least $3^{k-n}V_3(n,r)$ words of $L(V)$ by averaging over all centers. Let $U=\{v:L(v)\in B_r(y)\}$, with $b=|U|>0$. For each $h\in V$, $L(A\cap(U+h))$ lies in the ball centered at $y+L(h)$. Write $M_h=|A\cap(U+h)|$.

For any nonempty set of words in a ball of radius $r$, let $p_i$ be the fraction differing from the center at coordinate $i$. Two independent uniform draws from the set differ there with probability at most $1-(1-p_i)^2-p_i^2/2=g(p_i)$, since the squares of the two noncentral frequencies sum to at least $p_i^2/2$. The sum of the $p_i$ is at most $r$. Concavity of $g$ and its monotonicity up to $2/3$ give mean distance at most $ng(r/n)$. Thus the number of ordered pairs of distinct words at distance at most $d$ in the translated restriction is at least $\theta M_h^2-M_h$. This inequality also holds for an empty restriction.

Average over uniform $h$. The expectation of $M_h$ is $\rho b$. If $\theta\rho^2>\eta$, then $\theta>0$, so the average number of distinct close pairs is at least $\theta\rho^2b^2-\rho b$ by Jensen's inequality. In the other direction, fix any ordered pair of distinct $v,v'\in U$ with $\operatorname{wt}(L(v'-v))\le d$. The probability that both $v+h$ and $v'+h$ belong to $A$ is precisely $|A\cap(A-(v'-v))|/3^k\le\eta$ by Claim 1. Summing yields an upper bound of $\eta b^2$ on the same average. Consequently $b\le \rho/(\theta\rho^2-\eta)$. Combining the upper and lower bounds on $b$ gives Claim 2.

For the asymptotic statement, divide rates by $\log_2 3$. The rate of $C$ in these units and $k/n$ differ by $o(1)$ for inverse density $\exp(o(n))$. On any subsequence along which both converge to $R>R_*$, choose $t=t_*$ and fix $\Delta$ with $g(t)<\Delta<\min(2R,1)$. Choose $r=\lfloor tn\rfloor$ and $d=\lfloor\Delta n\rfloor$. Then $\theta$ is bounded below by a positive constant and $\eta$ is exponentially small by the monomial estimate, so $\eta/\rho^2\to0$. The Hamming-ball volume satisfies $n^{-1}\log_3 V_3(n,r)\ge H_3(t)-o(1)$ using the term $\binom nr 2^r$ and Stirling's formula. The finite bound would give $R\le 1-H_3(t_*)=R_*$, a contradiction. The intersection is unique because $g/2$ strictly increases and $1-H_3$ strictly decreases on $[0,2/3]$, and the endpoint inequalities have opposite signs.

For the explicit density range take $t=311/1000$ and $\Delta=239/500$. Here $g(t)<\Delta<12/25$ and $1-H_3(t)<6/25$. If $k/n\ge6/25$, the monomial estimate gives $\eta\le3e^{-5\cdot 10^{-7}n}$ because $k-d/2\ge n/1000$ and $k\le n$. The condition $\rho\ge e^{-10^{-7}n}$ again gives $\eta/\rho^2\to0$. The finite bound when multiplied by $1/\rho$ would give $k/n\le1-H_3(t)+10^{-7}/\ln3+o(1)<6/25$, using the strict comparison checked by the verifier. Therefore $k/n<6/25$ for all sufficiently large $n$ in this range.

### 3. Additively structured codes

The localization argument of [the December 3 attempt](2026-12-03-codex-attack-trifference.md) uses the bounded-torsion entropic Marton theorem of Gowers, Green, Manners and Tao. If $H(X-X')-\ln|C|=o(n)$, it gives a linear subspace $W\le\mathbb F_3^n$ for which the entropic Ruzsa distance from $X$ to the uniform law on $W$ is $o(n)$. Apply the theorem to $X,-X$ under its sum convention. For the sum entropy condition use $X,X$.

For clarity, with $Q=X+W$ the coset index, twice this Ruzsa distance is $2H(Q)+\ln|W|-\ln|C|$. If $A_Q=C\cap Q$, this equals the expectation of
$$
(\ln|C|-\ln|A_Q|)+(\ln|W|-\ln|A_Q|).
$$
Both terms are nonnegative, so some coset restriction loses $o(n)$ in log size and has inverse density $\exp(o(n))$ in that coset, hence also in its own affine span. It is trifferent. Apply Claim 2 to this restriction.

If $E(C)/|C|^3=\exp(-o(n))$, Reiher–Schoen give a subset $C'$ with $\ln|C|-\ln|C'|=o(n)$ and $|C'-C'|/|C'|=\exp(o(n))$. The support bound for entropy gives the difference entropy condition for $C'$. Applying the preceding argument proves Claim 3.

### 4. From overlap to minimum distance above density one third

On a line parallel to $u$, if there are $j$ code messages, the overlap with a shift by $u$ has size at least $j-1$. (The exact sizes for $j=0,1,2,3$ are $0,0,1,3$.) Hence $|A\cap(A-u)|/3^k\ge\rho-1/3$ for every $u\ne0$. If $k>0$, Claim 1 and its exponential estimate imply
$$
d_{\min}(L(V))\ge
2k-2\sqrt{2k\ln\frac{3}{\rho-1/3}}.
$$
The inequality is immediate if the minimum distance is at least $2k$ and follows by taking logarithms otherwise.

Pass to a subsequence on which $k/n$ and the relative minimum distance converge, say to $R$ and $\delta$. The density assumption gives $\delta\ge2R$. For $R>0$, the ternary Plotkin bound gives $\delta\le 2/3$. The ternary first linear programming bound, stated as Theorem 2.10 in Bishnoi et al., gives $R\le M_3(\delta)\le M_3(2R)$, where $M_3$ is nonincreasing. Their evaluation in Section 6.2 gives $M_3(2/4.55)<1/4.55$. Thus $R\le1/4.55$, and the conclusion follows by taking a subsequence realizing the limsup. The case of zero rate is immediate. For a finite example of the density assumption with a nontrifferent parent, the words $00,01,12,22$ form a trifferent code of density $4/9$ in $\mathbb F_3^2$.

## Verification

Run from the repository root.

```sh
python3 attempts/list-decoding-zero-error-capacity/code/verify_short_differences.py
```

The script tests all 613 nonempty trifferent subsets in two nine-word parents, the ternary square and the tetracode. It checks 4,904 evaluation matrices by elimination over $\mathbb F_3$ and 6,540 parameter cases for the ball inequalities by enumerating the translations. It checks the rate constants by rational interval arithmetic. These finite checks support the displayed arguments. The bounds are proved above and await independent review and Lean formalization.

## Dead ends

A direct application of the Hamming-ball argument to a general code may take $k=n$. In that case, at the target rate $\log_2(3/2)$, $\rho=(1/2)^{n+o(n)}$. The lower bound obtained by averaging over translates contains $\rho^2$, whereas even the constant monomial in the upper estimate gives $\eta\ge3^{1-n}$. Consequently the condition $\theta\rho^2>\eta$ fails for large $n$. A pointwise upper bound on the multiplicity of short differences of this form does not supply an unrestricted exponential improvement.

## References and novelty check

- I read all nine existing attempts. The closest are [the December 2 affine-density bound](2026-12-02-codex-scheduled.md), [the December 3 entropy-growth bound](2026-12-03-codex-attack-trifference.md) and [the December 4 affine-law nonseparation estimate](2026-12-04-codex-scheduled.md). The first two gave $\tfrac13\log_2 3$ in the subexponential density and energy regimes, respectively. They controlled the rank of the forms vanishing on a direction. The polynomial here uses the complementary set of forms, where a difference is nonzero. The December 4 result concerns the probability of nonseparation under a uniform affine-linear input law.
- I searched for polynomial trifference bounds on repeated differences, minimum distance in dense nonlinear subcodes of affine codes, and Hamming-ball converses for trifferent codes. The published [Bishnoi–D'haeseleer–Gijswijt–Potukuchi paper](https://doi.org/10.1112/jlms.12938), §§2.2, 4 and 6.2, gives the minimum-distance route and the $1/4.55$ bound for linear trifferent codes. [Kurz](https://doi.org/10.1016/j.exco.2024.100139) discusses distance-restricted trifferent codes. [Bhandari–Khetan's published converse](https://doi.org/10.1007/s00493-024-00130-2) and their [November 2026 preprint, §3](https://arxiv.org/html/2611.33212v1) use bounds on binary boxes and retain the upper rate $\log_2(3/2)$. I found neither the repeated-short-difference bound nor its translate averaging in these sources.
- G. Alfarano, M. Borello, A. Neri and A. Ravagnani, [Three Combinatorial Perspectives on Minimal Codes](https://doi.org/10.1137/21M1391493), §§2.2–2.3. Their support polynomial is the product of the coordinate forms on the support of a word. Theorem 2.8 bounds the weight of a maximal word using the number of nonzeros of that polynomial on the full message space. Here the same polynomial appears in a translated matrix indexed by repeated differences of a nonlinear code.
- The matrix rank step uses the polynomial degree split of [Croot, Lev and Pach](https://annals.math.princeton.edu/2017/185-1/p07). The ball argument adapts the rate–distance method of [Bassalygo](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=762&wshow=paper). The additive localization uses [Gowers, Green, Manners and Tao, Theorem 1.3](https://afst.centre-mersenne.org/item/10.5802/afst.1839.pdf) and [Reiher and Schoen, Theorem 1.2](https://link.springer.com/article/10.1007/s00493-024-00092-5).
