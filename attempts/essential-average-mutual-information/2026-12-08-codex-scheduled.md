---
problem: essential-average-mutual-information
date: 2026-12-08
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For a uniform observation on $n$ letters, the worst-case loss from quantizing to $K$ cells has an exact finite formula when the target alphabet has at least $n$ letters. One merge of $n-K+1$ letters suffices, and the sharp loss is strictly smaller when the target alphabet has fewer than $n$ letters. The proof determines a sharp relative-entropy inequality for the channel that outputs a random fixed-size subset containing its input.

## Approach

For the original $a(4,3)$, I started with the six pair-merge losses written as relative entropies of the conditional laws of the observation. The marginal weights in these losses are unequal for general laws, as in the best known upper-bound construction. When the marginal is uniform, one can minimize a symmetric entropy functional by varying two coordinates at a time. This reduces the problem to conditional laws uniform on their support. A comparison of hypergeometric moments identifies the worst support size and makes it possible to characterize equality for joint laws.

## Claims

1. **[proved]** Let $2\le k<n$, let $U$ be uniform on $[n]$, and let $T_k$ output a uniformly random $k$-subset containing its input. With natural logarithms, define
   $$
   \ell_m=\log\frac{m}{m-1},\qquad
   h_{n,k}=\frac{(k-1)\ell_k}{(n-1)\ell_n}.
   $$
   For every input law $q$,
   $$
   D(qT_k\|UT_k)\ \ge\ (1-h_{n,k})D(q\|U).
   $$
   Equality holds precisely when $q=U$ or $q$ is uniform on the complement of one letter.

2. **[proved]** For $2\le K<n$, set $k=n-K+1$. For a uniform observation $S$ and any finite target $C$ with $I(S;C)>0$, some $K$-cell quantizer retains at least
   $$
   1-B_{n,k},\qquad
   B_{n,k}=\frac{k}{n}h_{n,k}
           =\frac{k(k-1)\ell_k}{n(n-1)\ell_n},
   $$
   of the mutual information. The quantizer can merge one $k$-set and keep all other letters separate. The constant is sharp against arbitrary $K$-cell quantizers when $|C|\ge n$. The worst-case joint laws are exactly those for which every positive-mass target posterior $P_{S\mid C=c}$ is $U$ or uniform outside one letter, with the same positive total mass on each of the $n$ possible missing letters.

3. **[proved]** If $2\le |C|<n$, the infimum of the optimal retained fraction over uniform-observation laws is strictly greater than $1-B_{n,k}$. In particular the uniform-observation restriction of $a(4,3)$ is strictly greater than $1-\log 2/[6\log(4/3)]=0.5984\ldots$. This strictness holds at the infimum over positive information, including sequences whose information tends to zero.

## Details

### 1. Sharp subset inequality

For a probability vector $q$, put $x_i=nq_i$, so $\sum_i x_i=n$. Write
$\phi(x)=x\log x$ with $\phi(0)=0$, and let $R$ be a uniform $k$-set. Then
$$
D(q\|U)=\frac1n\sum_i\phi(x_i),\qquad
D(qT_k\|UT_k)=\mathbb E_R\phi\left(\frac1k\sum_{i\in R}x_i\right).
$$
The latter formula follows because $UT_k$ is uniform on the $k$-sets and the output likelihood ratio at $R$ is their average input likelihood ratio.

Let $b=1-h_{n,k}$ and minimize
$$
F(x)=\mathbb E_R\phi\left(\frac1k\sum_{i\in R}x_i\right)
      -\frac b n\sum_i\phi(x_i)
$$
over this compact simplex. Every minimizer has equal positive coordinates. To see this, suppose a minimizer has two unequal positive entries, write them as $t,u-t$ with $0<t<u/2$, and fix the other entries. Along this line let $G$ denote $F$ and write $s_A=\sum_{i\in A}x_i$ for a $(k-1)$-set $A$ among the other $n-2$ entries. Terms containing both entries or neither are constant. For $0<t<u$ we have
$$
\frac{G''(t)}{1/t+1/(u-t)}
=\frac1{k\binom nk}\sum_A
  \frac{2s_A+u}{u}\,
  \frac{t(u-t)}{s_A(s_A+u)+t(u-t)}
  -\frac b n. \tag{1}
$$
Each summand is nondecreasing on $(0,u/2]$ and is strictly increasing when $s_A>0$. At an interior minimizing $t$ the first derivative is zero and (1) is nonnegative. If some $s_A>0$, then $G''$ is strictly positive between $t$ and $u/2$, contradicting $G'(u/2)=0$ by symmetry. If all $s_A=0$, (1) equals $[(n-k)/(n-1)-b]/n>0$, since $\ell_k>\ell_n$. This gives the same contradiction. Thus each minimizer is uniform on its support.

For such a $q$, let $j$ be the number of missing letters, with $1\le j\le n-1$ (the case $j=0$ has $F=0$). Under $qT_k$, generate $R$ by choosing the input with law $q$ and then adding $k-1$ letters without replacement. Let $Y$ be the number of missing letters added. Its law is hypergeometric with population $n-1$, missing count $j$, and draw size $k-1$. Put $f_m(y)=-\log(1-y/m)$ for integer $0\le y<m$. The output likelihood ratio is $\frac{n}{n-j}(1-Y/k)$, so
$$
D(q\|U)=f_n(j),\qquad
D(qT_k\|UT_k)=f_n(j)-\mathbb E f_k(Y). \tag{2}
$$

Write $a_{m,d}=\Delta^d f_m(0)$ for forward differences, $1\le d<m$, and $(s)_d=s(s-1)\cdots(s-d+1)$ for falling factorials. Discrete Newton expansion gives $f_m(y)=\sum_{d=1}^y\binom yd a_{m,d}$. Counting the probability of including any $d$ specified missing letters gives $\mathbb E\binom Yd=\binom jd(k-1)_d/(n-1)_d$ for $d<k$ and zero for $d\ge k$. We will prove
$$
\frac{(k-1)_d a_{k,d}}{(k-1)a_{k,1}}
\ \le\
\frac{(n-1)_d a_{n,d}}{(n-1)a_{n,1}}\qquad(1\le d<k), \tag{3}
$$
strictly for $d\ge2$. It follows coefficientwise that $\mathbb E f_k(Y)\le h_{n,k} f_n(j)$. The coefficient at $d=1$ matches because $a_{m,1}=\ell_m$. If $j\ge2$, the $d=2$ term is strictly smaller, including $k=2$ where the numerator lacks that term. For $j=1$ there is equality. Together with minimization and (2) this proves Claim 1 and its equality statement.

For (3), the identity $f_m(y)=\int_0^\infty e^{-mt}(e^{yt}-1)\,dt/t$ follows by integrating $\int_0^\infty e^{-(m-z)t}\,dt=1/(m-z)$ in $z$ from zero to $y$. Taking a finite difference under the integral and using $1/t=\int_0^\infty e^{-st}\,ds$ gives
$$
a_{m,d}=\int_0^\infty\!\int_0^\infty
         e^{-(m+s)t}(e^t-1)^d\,dt\,ds
       =d!\int_0^\infty\frac{ds}{(m+s)(m-1+s)\cdots(m-d+s)}.
$$
Here the integrand after taking the difference is nonnegative, and the inner integral is $\int_0^1 z^{m+s-d-1}(1-z)^d\,dz$ by $z=e^{-t}$. Repeated integration by parts evaluates this beta integral. In particular $a_{m,d}>0$.

Multiply by $(m-1)_d$ and set $s=(m-1)v$. Normalize the integrand for $d=1$ to a probability density $\mu_m$ on $[0,\infty)$. The result is
$$
\frac{(m-1)_d a_{m,d}}{(m-1)a_{m,1}}
=d!\,\mathbb E_{v\sim\mu_m}
     \prod_{h=2}^d \frac{m-h}{m-h+(m-1)v},\qquad
d\mu_m(v)\ \propto\ \frac{dv}{(m/(m-1)+v)(1+v)} .
$$
For $n>k$, the ratio of the two densities $\mu_n/\mu_k$ is proportional to $(k/(k-1)+v)/(n/(n-1)+v)$, which decreases in $v$. Consequently the expectation of any bounded decreasing function is at least as large under $\mu_n$ as under $\mu_k$. This follows from nonnegative covariance under $\mu_k$ between that function and the density ratio. The product in the expectation decreases in $v$ and increases with $m$ because $(m-h)/(m-1)=1-(h-1)/(m-1)$ increases with $m$. For $d\ge2$, the product strictly increases with $m$ at every $v>0$. These two comparisons prove (3).

### 2. Information loss and equality

For the partition that merges $R$ and keeps the remaining letters as singletons, write $L_R(q)$ for the loss of $D(q\|U)$ when both laws are passed through this partition. The singletons cancel in the loss. Thus, with the convention $0\log0=0$,
$$
L_R(q)=\frac1n\sum_{i\in R}\phi(x_i)-\frac{k}{n}\phi\left(\frac1k\sum_{i\in R}x_i\right),\qquad
\mathbb E_R L_R(q)=\frac{k}{n}\big[D(q\|U)-D(qT_k\|UT_k)\big].
$$
For $q_c=P_{S\mid C=c}$ and $p_c=P_C(c)$, $I(S;C)=\sum_c p_cD(q_c\|U)$, and the loss for this partition is $\sum_c p_c L_R(q_c)$. Claim 1 bounds the average of these losses by $B_{n,k}I(S;C)$. At least one deterministic $R$ does as well as the average.

If the optimal $K$-cell quantizer loses exactly this fraction, the average over $R$ must meet the bound, and Claim 1 must have equality separately for all positive-mass posteriors. Write $v_i$ for the law uniform outside $i$ and $w_i=\sum_{c:q_c=v_i}p_c$, and put $W=\sum_i w_i>0$. The uniform observation condition at $i$ gives $(1-W)/n+(W-w_i)/(n-1)=1/n$, so $w_i=W/n$.

Conversely, for this structure any partition with cell sizes $s_1,\ldots,s_J$ loses, as a fraction of $I(S;C)=W\ell_n$,
$$
\frac{\sum_{a=1}^J c_{s_a-1}}{n(n-1)\ell_n},
\qquad
c_r=r(r+1)\log(1+1/r)\ (r\ge1),\quad c_0=0.
$$
Indeed, a posterior $v_i$ loses nothing on a cell lacking $i$, and loses $(s-1)\ell_s/(n-1)$ on a cell of size $s\ge2$ containing $i$. These contributions add over cells and missing letters. By refinement one may minimize over partitions with exactly $K$ cells. Their deficits $s_a-1$ sum to $k-1$. Since $c_r/r=(r+1)\log(1+1/r)$ decreases in $r>0$ by $\log(1+x)<x$, their sum of $c_{s_a-1}$ is at least $c_{k-1}$, attained by one $k$-set merge. To realize the structure with $n$ target letters, take $C$ uniform on $[n]$ and $q_i=v_i$. Extra target letters can have mass zero.

### 3. Strict gap with fewer target letters

For $q\ne U$ define $g_R(q)=L_R(q)/D(q\|U)\in[0,1]$. The average over $R$ of this quantity has a direction-independent limit at $U$. In fact, set $z_i=x_i-1$ so $\sum_i z_i=0$. Taylor expansion gives
$$
D(q\|U)=\frac1{2n}\sum_i z_i^2+O(\|z\|_\infty\textstyle\sum_i z_i^2),\qquad
D(qT_k\|UT_k)=\frac12\mathbb E_R\left(\frac{\sum_{i\in R}z_i}{k}\right)^2
       +O(\|z\|_\infty\textstyle\sum_i z_i^2),
$$
where the constants may depend on $n,k$. First and second inclusion probabilities of $R$ give $\mathbb E_R(\sum_{i\in R}z_i)^2=k(n-k)\sum_i z_i^2/[n(n-1)]$. Therefore $\mathbb E_R g_R(q)\to(k-1)/(n-1)$ as $q\to U$. This is strictly less than $B_{n,k}$ since $m\log(m/(m-1))$ decreases for real $m>1$, again by $\log(1+x)<x$.

Suppose a sequence of laws with $M<n$ target letters has optimal loss fractions converging to $B_{n,k}$. On each law the normalized information contributions $\alpha_c=p_cD(q_c\|U)/I(S;C)$ sum to one. Choose arbitrary $q_c$ for null letters. Pass to a subsequence where each $q_c$ and $\alpha_c$ converges. Interpret $\alpha_c g_R(q_c)$ as zero when $q_c=U$, since then $\alpha_c=0$. On the sequence the average loss fraction over $R$ tends to $B_{n,k}$ by the upper bound and the assumed limit of the optimal loss. Every limiting $\alpha_c>0$ must therefore have $q_c\to v_i$ for some $i$. Indeed, the average $\mathbb E_R g_R$ is continuous off $U$, is strictly below $B_{n,k}$ there except at the $v_i$, and has a strictly smaller limit at $U$. For the limiting positive contributions we may now use continuity of each $g_R$ at $v_i$. If $z_i$ denotes the sum of limiting $\alpha_c$ attached to $v_i$, the limit of the loss fraction for $R$ is
$$
\frac{(k-1)\ell_k}{(n-1)\ell_n}\sum_{i\in R}z_i.
$$
Each of these limits must equal $B_{n,k}$, since each is at least the limiting optimum and their mean equals it. Thus $\sum_{i\in R}z_i$ is constant on the $k$-sets. Comparing two sets differing in one letter, possible because $k<n$, gives $z_i=1/n$ for every $i$. This requires $n$ distinct positive-contribution target letters, contradicting $M<n$.

### Comparison with the fixed-reduction bound

Writing $r=n-K$, the exact loss fraction for uniform $S$ with at least $n$ target letters is $c_r/[n(n-1)\ell_n]$. At fixed $r$ its leading coefficient is $c_r$, as in the earlier fixed-reduction theorem. The with-replacement calculation of [the December 6 attempt](2026-12-06-codex-scheduled.md) gives $c_r/(nP_{n,r+1})$, where $P_{n,k}$ is the probability of distinct draws. For $2\le k<n$, $P_{n,k}\le(n-1)/n<(n-1)\ell_n$, so the new comparison strictly improves that bound at every finite size in this range. It also works when $k$ is proportional to $n$, where the distinct-draw bound can be vacuous. For fixed $0<\alpha<1$ and $K=\lfloor\alpha n\rfloor$, the exact uniform-observation loss for targets of size at least $n$ satisfies $n B_{n,n-K+1}-(n-K)\to 1-\alpha/2$. This follows from $c_r=r+1/2+O(1/r)$ and $(n-1)\ell_n=1-1/(2n)+O(n^{-2})$. For uniform four-letter observations, the earlier [December 3 bound](2026-12-03-codex-attack-essential-mi.md) was $7/12$.

## Verification

The proofs above are analytic. The accompanying [replay](code/verify_uniform_merges.py) cross-checks the subset inequality on rational simplexes, the hypergeometric comparison on all support sizes in a specified finite range, and partition optimality on the complement-of-identity witness. It uses rational outward bounds for logarithms. Run `python3 attempts/essential-average-mutual-information/code/verify_uniform_merges.py` from the repository root. It passed 4,379 rational simplex checks (denominator 18, $3\le n\le8$), 4,048 hypergeometric comparisons ($3\le n\le24$), and 5,280 witness partition checks ($3\le n\le8$). Each range uses every $k$ from 2 through $n-1$. The new results are proved here in prose and have no Lean formalization. The frozen statement already has a Lean disproof.

## Dead ends

For general $P_S$, varying two conditional likelihood ratios with fixed conditional mass requires preserving a weighted sum. The resulting one-dimensional objective does not have the symmetry $G(t)=G(u-t)$ used in (1). In particular, this proof cannot transfer the sharp finite coefficient to the rare and strongly nonuniform observation marginals of the known upper-bound family for $a(4,3)$. The exact unrestricted $a(4,3)$ and the exact uniform-marginal infimum with a ternary target remain open.

## References

- Abu-Mostafa, *Essential Average Mutual Information*, in Cover and Gopinath, eds., 1987, pp. 75–76. The publisher listing verifies the citation. The full chapter was inaccessible, so I used the prior [scope audit](2026-12-05-sol-lit-audit.md) for the statement of the problem. [Publisher contents](https://link.springer.com/book/10.1007/978-1-4612-4808-8?page=2)
- Bhatt, Nazer, Ordentlich, and Polyanskiy, *Information-Distilling Quantizers*, IEEE Trans. Inf. Theory 67(4), 2472–2487, 2021, Proposition 1. The general lower bound on retention is $(K-1)/n$ and allows arbitrary observation marginals. [Author-hosted journal version](https://www.orordentlich.net/_files/ugd/c3df21_339e3e3e3a4645fc9d60d47250aaddc6.pdf)
- Kartowsky and Tal, *Greedy-Merge Degrading Has Optimal Power-Law*, IEEE Trans. Inf. Theory 65(2), 917–934, 2019, Theorems 1–2. Their bounds concern absolute rather than relative information loss. [Author-hosted journal version](https://webee.technion.ac.il/people/idotal/papers/journal/DegradingUpgrading.pdf)
- When $k=n-1$, labeling the output by its excluded letter gives the antiferromagnetic Potts channel at eigenvalue $-1/(n-1)$. I checked [Gu and Polyanskiy's COLT paper](https://proceedings.mlr.press/v195/gu23a.html) for related entropy contraction bounds and [Volkov's December 2026 preprint](https://arxiv.org/abs/2612.06365) for the contraction profile at nonnegative eigenvalues. Those comparisons address upper bounds on the output divergence. The inequality here gives its sharp lower ratio relative to the uniform reference for every subset size. Searches for “reverse strong data processing Potts channel uniform complement,” “subset channel relative entropy reverse contraction,” and “sharp entropy inequality uniform subsets average without replacement” did not turn up this ratio or the finite quantization formula.
