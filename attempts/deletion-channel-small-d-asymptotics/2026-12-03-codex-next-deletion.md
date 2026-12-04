---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-03
attempter: codex-next-deletion
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The cubic coefficient of the optimized finite-block excess converges to the cubic coefficient of the achievable Kanoria–Montanari renewal rate. A finite renewal law conditioned to start and end at run boundaries has exactly the optimizer's first derivative. A local score calculation for one random insertion identifies the only mixed output-entropy coefficient needed at cubic order. Passing from coefficients to the operational capacity still requires control of the finite-block Taylor errors as the block length grows.

## Approach

To attack the all-orders question directly, I tried interchanging the finite-block Taylor calculation with the capacity limit. At cubic order the unknown second derivative of the optimizer drops out of the value. This permits replacing the optimizer by a law whose local distributions and entropy derivatives can be controlled. The raw finite-block Taylor coefficients converge through this order, but the available Taylor remainders and boundary penalties do not justify passing them through the limit.

## Claims

Use bits for information. Let $J_n(P,d)$ denote the finite $n$-bit deletion-channel mutual information for input law $P$, and let $K\sim\operatorname{Bin}(n,d)$ count deletions. As in the [earlier finite-block calculation](2026-12-02-codex-cat-sync.md), define $F_n(P,d)=J_n(P,d)+\mathbb E\log_2\binom nK$ and $R_n(d)=n^{-1}\max_P F_n(P,d)-1$. Let $g_\ell=2^{-\ell}$ for $\ell\ge1$, $G\sim g$, $a=\mathbb E[G\ln G]/2$, $z_\ell=\ell\ln\ell-a\ell$, and $p_\ell(s)=g_\ell(1+s z_\ell)$. Write $I(s,d)$ for the information rate of the stationary alternating renewal source with run law $p(s)$ at deletion probability $d$. The cubic coefficient of $I(d,d)-(1-h_2(d))$ is $\beta_3$ from the [earlier localization calculation](2026-12-03-codex-scheduled.md).

1. **[proved]** For each fixed $n\ge1$, the finite law proportional to $\prod_j p_{\ell_j}(d)$ on binary words with run lengths $\ell_1,\ldots,\ell_r$ attains the coefficients of $\max_P F_n(P,d)$ through order three. Specifically its finite-block excess differs from $R_n(d)$ by $O_n(d^4)$.
2. **[proved]** $\lim_{n\to\infty}[d^3]R_n(d)=\beta_3$. The corresponding limits at degrees one and two are the Kanoria–Montanari coefficients $c_1,c_2$.

## Details

### 1. Matching the optimizer's derivative

Let $u_n(s)=\sum_{r\ge0}p(s)^{*r}(n)$, with $u_0=1$. The renewal law conditioned to start and end at run boundaries gives each word with run lengths $\ell_1,\ldots,\ell_r$ the probability
$$
P_{n,s}(x)=\frac{\prod_{j=1}^r p_{\ell_j}(s)}{2u_n(s)}.
$$
The factor two accounts for the initial fair bit. For each fixed $n$, this is analytic near $s=0$ and $P_{n,0}$ is uniform since $u_n(0)=1/2$ and $\prod g_{\ell_j}=2^{-n}$. Put $S_n(x)=\sum_j z_{\ell_j}$. The derivative of $P_{n,s}/P_{n,0}$ at zero is $S_n-\mathbb E S_n$. Because $\sum_j\ell_j=n$, this is exactly the centered score $\sum_j\ell_j\ln\ell_j$ of the finite optimizer in the [earlier perturbation formula](2026-12-02-codex-cat-sync.md). Both laws thus differ by $O_n(d^2)$ for $s=d$. At the optimizer the derivative on the probability simplex is zero. The bounded Hessian for fixed $n$ near the interior uniform law gives a loss $O_n(d^4)$ by Taylor's theorem, proving Claim 1.

### 2. Convergence of the embedding contribution

For the finite law $P_{n,s}$ let $L_n(s,d)=\mathbb E\log_2 N$ where $N$ is the number of embeddings of the output into the input. Let $A(s,d)$ be the corresponding stationary normalized log-embedding expectation from the [localization calculation](2026-12-03-codex-scheduled.md). Then $L_n(s,d)/n$ converges to $A(s,d)$ coefficient by coefficient near $(0,0)$.

To prove this, fix a small $\epsilon>0$ with $(1+\epsilon)\cdot0.99<1$. Take a common complex $s$-disk around zero small enough that $|p_\ell(s)|\le [(1+\epsilon)/2]^\ell$ for every $\ell$. This is possible since $|z_\ell|$ grows at most as $O(\ell\ln(\ell+1))$. Put $P_s(w)=\sum p_\ell(s)w^\ell$ and $U_s(w)=(1-P_s(w))^{-1}$. They converge or extend meromorphically on some disk $|w|\le r$ with $r>1$. At $s=0$, $P_0(w)=w/(2-w)$ and $1-P_0(w)$ has a single simple zero in that disk, at one. On a smaller $s$-disk, Rouché's theorem gives the same zero count and $P_s(1)=1$ fixes that zero. Put $\mu(s)=P_s'(1)$. Subtracting $1/[\mu(s)(1-w)]$ from $U_s(w)$ and taking Cauchy coefficients gives
$$
u_j(s)=1/\mu(s)+O(r^{-j})\qquad(j\ge1),\tag{1}
$$
with a constant uniform in $s$. Since $u_j(0)=1/2$ for all $j\ge1$, after shrinking the $s$-disk the $u_j(s)$ are uniformly bounded above in modulus and uniformly bounded away from zero. For large $j$ this follows from (1), and for finitely many $j$ it follows from continuity.

The marginal probability of a prescribed interval word of length $m$ in $P_{n,s}$ is bounded in modulus by $C[(1+\epsilon)/2]^m$, uniformly in the interval location and $n,m$. To see this, let the interval have $l$ positions before it and $r'$ after it. Sum over extensions of $i\le l$ positions to the left and $j\le r'$ to the right of the first and last intersecting runs. For at least two intersecting runs of displayed lengths $a_1,\ldots,a_v$, the summand is
$$
\frac{u_{l-i}(s)u_{r'-j}(s)}{2u_n(s)}
  p_{a_1+i}(s)p_{a_v+j}(s)\prod_{k=2}^{v-1}p_{a_k}(s).
$$
For one intersecting run, replace the product of run weights by $p_{m+i+j}(s)$. The factor one-half remains valid regardless of the number of preceding runs because the initial bit is fair. Bound the renewal factors uniformly and sum the geometric tails in $i,j$. For a fixed interval word, letting both distances to the block boundaries grow gives the stationary renewal word probability. In the sum just given, replace the renewal factors by $1/\mu(s)$ using (1) and geometric domination. This gives the stationary formula with the two residual tails, or the length-biased single-run law. Convergence is uniform on the smaller complex disk.

For each interval $J$ of length $m$, use the sample second difference $\Phi_J$ of four log-embedding counts from the [localization proof](2026-12-03-codex-scheduled.md). Its expectation under a fair iid word, with absolute complex deletion weights, is dominated in absolute-value expectation by $C_0m(0.99)^m$ on $|d|\le10^{-4}$. This follows from the proof there that $\Phi_J$ vanishes in the presence of a fixed interior survivor and from the stated bound on the absolute weight of the complementary event. The preceding bound on the complex marginal multiplies it by at most $C(1+\epsilon)^m$. Hence the expectations are uniformly summable in the interval length. For a sample word and deletion mask, summing $\Phi_J$ over all subintervals $J$ telescopes to the log-embedding count of the full word. After dividing by $n$, fix a length $m$, average the expectations over starting positions, and send $n$ to infinity. The bulk marginal convergence gives the stationary expectation at length $m$. The summable geometric bound then gives convergence uniform on closed smaller complex disks to $\sum_m\mathbb E_{s,d}\Phi_{[1,m]}=A(s,d)$. Cauchy's formula gives the coefficient convergence used below.

### 3. Convergence of the output entropy contribution

Let $D_{n,k}(s)$ be the divergence in bits of the output distribution under $P_{n,s}$, conditional on exactly $k$ deletions, from the uniform law on words of length $n-k$. For each $n,k$, $D_{n,k}(s)$ has zero constant and linear terms because the fair iid source produces a uniform output. The finite decomposition is
$$
\frac{F_n(P_{n,s},d)}n-1
   =-d + \frac{L_n(s,d)}n
      -\frac1n\sum_k\Pr(K=k)D_{n,k}(s).
\tag{2}
$$
Consequently the output divergence contributes through total degree three only in $s^2,s^3,s^2d$. At $d=0$, the coefficients of $D_{n,0}(s)/n$ through degree three converge to those of $D(p(s)\Vert g)/\mu(s)$. Here is one direct renewal argument. In nats the log likelihood ratio of $P_{n,s}$ against the fair word is $\sum_j\ln(1+s z_{\ell_j})-\ln(2u_n(s))$. The mean sum over runs is
$$
\frac{[w^n]U_s(w)^2\sum_\ell p_\ell(s)\ln(1+s z_\ell)w^\ell}{u_n(s)}.
$$
The two factors $U_s$ account for the runs before and after the run carrying the reward. For coefficients through $s^3$, the reward numerator can be replaced by the degree-three polynomial in $s$ obtained by expanding $(1+s z_\ell)\ln(1+s z_\ell)$ termwise. The coefficient functions of the resulting series converge on $|w|<2$. The pole expansion at $w=1$ gives $[w^n]U_s(w)^2R_s(w)=nR_s(1)/\mu(s)^2+O(1)$ uniformly on the smaller $s$-disk, where $R_s$ is the truncated series. Indeed, removing the double and simple poles leaves a holomorphic function on $|w|\le r$. By (1) and Cauchy's formula, division by $nu_n(s)$ yields the stated coefficient limits. The log-normalization term is bounded analytically on a uniform smaller disk and vanishes after division by $n$. Conversion to bits gives the stated output divergence.

For the mixed term, the $s^2d$ coefficient of the last sum in (2), before its minus sign, equals $[s^2](D_{n,1}-D_{n,0})$. The first-order density score of the one-deletion output is $\mathbb E[S_n\mid Y]-\mathbb E S_n$ under fair iid input, by differentiation of the finite marginal. The quadratic divergence coefficient of a centered score is its variance divided by $2\ln 2$. Thus
$$
[s^2](D_{n,1}-D_{n,0})=-\frac{\mathbb E\operatorname{Var}(S_n\mid Y)}{2\ln 2}.
\tag{3}
$$

Under fair iid input, conditional on the one-deletion output $Y$, the original word has the law of inserting an independent fair bit into a uniform one of the $n$ gaps of $Y$. Define $W$ to be the change in $S_n$ under that insertion in a two-sided iid sequence. Only the runs touching the gap can contribute. Their outward lengths $G,H$ are independent of each other and of the adjacent bit values, and both have law $g$. According as the inserted bit agrees with both adjacent values, neither, only the left, or only the right, the score change is one of the four equally likely cases
$$
z_{G+H+1}-z_{G+H},\quad z_G+z_H+z_1-z_{G+H},\quad
z_{G+1}-z_G,\quad z_{H+1}-z_H.
\tag{4}
$$
To justify the limiting conditional variance in (3), couple all interior gaps to a two-sided iid extension of $Y$. At a gap far from either end the finite and infinite increments differ only when an adjacent run reaches an end, with geometrically decaying probability. The increments have uniformly bounded fourth moments because their lengths have geometric tails and the score grows at most polynomially. The two endpoint gaps have a uniform second moment bound and combined weight $2/n$. Thus the finite and infinite gap increments have vanishing mean-square difference when averaged over the uniform gap. The conditional expectation of the infinite increment, averaged over a uniformly selected gap and the independent inserted bit, tends in $L^2$ to $\mathbb E W$ by the $L^2$ ergodic theorem for the iid shift. Conditioning the full-sequence average down to $Y$ preserves this convergence by contraction. Subtracting squared conditional means from second moments, and observing that $S_{n-1}(Y)$ is fixed given $Y$, shows $\mathbb E\operatorname{Var}(S_n\mid Y)\to\operatorname{Var}(W)$.

For comparison with the stationary renewal entropy, put $v=\mathbb E z_G^2$ and let $b_\ell$ be the coefficient $[sd]q_\ell(s,d)/g_\ell$ of the shortened and merged output run law from the [generating function identity](2026-12-03-codex-scheduled.md). That formula gives
$$
b_\ell=\tfrac12(\ell+1)z_{\ell+1}-\ell z_\ell
          +\tfrac12(\ell-1)z_1+\sum_{j<\ell}z_j.
\tag{5}
$$
In (4), $\mathbb E W=0$. In fact, the mean contributions from the first, third and fourth cases before dividing by four sum to $\mathbb E[G z_G]-z_1$, and that from the second is the negative, since $\mathbb E z_G=0$. Squaring the four shifts and using $\Pr(G+H=\ell)=(\ell-1)g_\ell$ gives
$$
\mathbb EW^2=\mathbb E[G z_G^2]+v/2
 -\tfrac12\mathbb E[(G+1)z_G z_{G+1}]
 -\tfrac12 z_1\mathbb E[(G-1)z_G]
 -\mathbb E[z_G\textstyle\sum_{j<G}z_j]
 =v/2-\mathbb E[z_G b_G].
\tag{6}
$$
For example, the squared first, third and fourth cases sum to $\mathbb E[(G+1)(z_{G+1}-z_G)^2]$. The cross term in the squared second case uses $\mathbb E[z_G z_{G+H}]=\mathbb E[z_G\sum_{j<G}z_j]$. This gives (6) by collecting terms.

The stationary output divergence penalty is $(1-d)D(q(s,d)\Vert g)/\nu(s,d)$, where $\nu$ is the mean output run length. At $s=0$ fair iid input yields $q(0,d)=g$ and $\nu(0,d)=2$ for every $d$. Its coefficient of $s^2d$ is $(\mathbb E[z_G b_G]-v/2)/(2\ln 2)$, by expanding the quadratic divergence at $q=g$. This equals the limit in (3) by (6). The pure $s^2,s^3$ coefficients have already been checked at $d=0$. Hence (2) with $s=d$ has limiting coefficients through cubic order equal to those of the stationary excess $I(d,d)-(1-h_2(d))$. Claim 1 completes the proof for optimized block values.

## Verification

The proof uses the cited analytic localization estimate and direct renewal and entropy calculations. To check the insertion identity with exact rational arithmetic, replace the score by the centered finitely supported vector $(1,-2,3,-6,0,\ldots)$. Use masses $(1/2,1/4,1/8,1/16,1/16)$ for lengths $1,2,3,4,\ge5$. In (4) every occurrence of a length above four has score zero, so the last atom can be represented by five. The following reproduces the check.

```python
from fractions import Fraction as F

scores = {1: 1, 2: -2, 3: 3, 4: -6}
def score(j):
    return scores.get(j, 0)

mass = {j: F(1, 2**j) for j in range(1, 5)}
mass[5] = F(1, 16)
assert sum(mass[j] * score(j) for j in mass) == 0
v = sum(mass[j] * score(j)**2 for j in mass)
cross = sum(mass[j] * score(j) * (
    F(j + 1, 2) * score(j + 1) - j * score(j)
    + F(j - 1, 2) * score(1) + sum(score(k) for k in range(1, j))
) for j in scores)
mean = second = F(0)
for l, left_weight in mass.items():
    for r, right_weight in mass.items():
        shifts = (score(l + r + 1) - score(l + r),
                  score(l) + score(r) + score(1) - score(l + r),
                  score(l + 1) - score(l), score(r + 1) - score(r))
        weight = left_weight * right_weight / 4
        mean += weight * sum(shifts)
        second += weight * sum(change**2 for change in shifts)
assert mean == 0 and second == v / 2 - cross == F(217, 8)
```

I checked Kanoria and Montanari's published second-order expansion and its all-orders question, the orbit-reduction and optimizer arguments of Khodaiemehr–Feng, and the prior finite-block, renewal-divergence, and localization attempts. Searches included “binary deletion small deletion third order capacity finite block Taylor coefficients,” “deletion channel renewal cubic correction score,” and “deletion channel capacity conditional renewal finite blocks.” The earlier finite-block formula does not take a limit at cubic order. The stationary localization formula supplies a cubic achievable coefficient but does not cover optimization of the finite blocks. The coefficient identity here joins those statements.

## Dead ends

- **Interchanging optimized Taylor series and the operational limit.** The finite-block optimum agrees with the renewal-conditioned law to order three at each fixed length. The estimate $O_n(d^4)$ has no uniform constant. In order for the general block boundary error to be $o(d^3)$ one can take $n d^3/\ln(1/d)\to\infty$. At that scale the proof gives no bound on the optimizer's higher derivatives. The limiting cubic coefficient established here is for the family of finite optimized expansions. It leaves the operational cubic coefficient and the frozen analyticity statement open.
- **Complex analyticity of the renewal entropy.** The estimates here apply the complex disk only to the embedding expectation, the renewal masses, and a finite Taylor polynomial of the run entropy. They do not justify summing the untruncated entropy logarithms on a common disk. The [input entropy obstruction](2026-12-02-codex-open-entropy.md) and the [stationary rate divergence result](2026-12-03-codex-attack-deletion-asymptotics.md) rule out this shortcut for the affine renewal law.

## References

- Y. Kanoria and A. Montanari, “Optimal Coding for the Binary Deletion Channel With Small Deletion Probability,” IEEE Trans. Inf. Theory 59(10), 6192–6219, 2013. [Published author copy](https://ykanoria.github.io/Deletion_paper.pdf).
- H. Khodaiemehr and C. Feng, “Orbit Reduction and Learned Run Distributions for Finite-Blocklength Binary Deletion Channels,” 2026. [arXiv:2609.24889v2](https://arxiv.org/abs/2609.24889v2).
