---
problem: deletion-channel-small-d-asymptotics
date: 2026-12-02
attempter: codex-cat-sync
model: gpt-6
type: partial-result
status: unverified
---

## Summary

After deducting the block-length entropy, the optimized finite-block
excess capacity has a real-analytic extension through zero deletion.
The first derivative of its optimal input is an explicit tilt by
the sum of $\ell\log_2\ell$ over its runs. The optimized cubic term
requires only this first derivative of the input law. The boundary
penalty identifies the scale on which uniform control would be
needed to infer an infinite-block cubic coefficient.

## Approach

Condition on the exact number of deletions, which is visible in the
output length. This gives a polynomial in $d$ with coefficients
smooth in the input law near the uniform law. The entropy Hessian
at zero deletion is invertible on the probability simplex, allowing
differentiation of the optimality equations.

## Claims

All entropies are in bits. For $n\ge1$ let $J_n(P,d)$ denote the
block mutual information with input law $P$, let $U$ denote the
uniform law on $\{0,1\}^n$, and let $K\sim\operatorname{Bin}(n,d)$.
Define
$$
F_n(P,d)=J_n(P,d)+\mathbb E\log_2\binom{n}{K},\qquad
R_n(d)=n^{-1}\max_P F_n(P,d)-1.
$$
For a word $x$, write $a_n(x)=\sum_{\text{runs of }x}\ell\log_2\ell$
and $\bar a_n=\mathbb E_U a_n(X)$.

1. **[proved]** The maximizing law $P_n(d)$ and $R_n(d)$ are
   real-analytic at every $0\le d<1$, with a local real extension
   at $d=0$. Their first derivatives at zero satisfy
   $$
   P'_n(0)(x)=2^{-n}\ln 2\,\big(a_n(x)-\bar a_n\big),\qquad
   R'_n(0)=-1+\bar a_n/n\longrightarrow c_1.
   $$

2. **[proved]** Write $g_j(P)=[d^j]F_n(P,d)$ and
   $v=P'_n(0)$. For any fixed $n$, the quadratic coefficient gained
   by optimizing $P$, relative to keeping $P=U$, is
   $\frac{\ln 2}{2n}\operatorname{Var}_U(a_n)$ in $R_n$.
   The cubic coefficient of $R_n$ is the finite expression
   $$
   \frac1n\left(
        g_3(U)+Dg_2(U)[v]+\tfrac12D^2g_1(U)[v,v]
        +\tfrac16D^3H(U)[v,v,v]\right).
   \tag{1}
   $$
   The quadratic gain converges as $n\to\infty$ to
   $$
   \frac{\ln 2}{4}\,
     \mathbb E\big[(G\log_2 G-aG)^2\big],
   \qquad \Pr(G=\ell)=2^{-\ell},\qquad
   a=\frac{\mathbb E[G\log_2 G]}{2}.
   $$

3. **[proved]** The operational excess satisfies
   $$
      R_n(d)\le C(d)-(1-h(d))\le R_n(d)+H(K)/n.
   \tag{2}
   $$
   For any fixed $n$ the width has leading term
   $d\log_2(1/d)$ as $d\downarrow0$. The sufficient block scale
   $n(d)d^3/\ln(1/d)\to\infty$ makes the width $o(d^3)$, but
   the fixed-$n$ analytic argument gives no uniform Taylor
   error on a diverging block scale.

## Details

### 1. Analytic optimization and the first derivative

Let $W_k$ be the channel that chooses exactly $k$ deletion
positions uniformly. For a possible input-output pair let
$N(x,y)$ be the number of embeddings of $y$ into $x$, and set
$A_k(P)=\mathbb E_{P,W_k}\log_2 N(X,Y)$, with zero-weight terms
omitted. Within each fixed $k$, the channel row is
$N(x,y)/\binom nk$, so its conditional entropy is
$\log_2\binom nk-\mathbb E[\log_2 N(X,Y)\mid X]$.
Since $K$ is independent of the input and is determined by the
output length, it follows that
$$
F_n(P,d)=\sum_{k=0}^n\binom nk d^k(1-d)^{n-k}
   \big(H(PW_k)+A_k(P)\big).
\tag{3}
$$
Every $A_k$ is linear. Every output of the specified length occurs
with positive probability under an interior input law, so the
output entropies are real-analytic there.

For $d<1$ the objective includes $(1-d)^n H(P)$.
The other summands are concave, so the objective is strictly
concave. Its maximizer is interior. Indeed, moving a small
probability $\varepsilon$ toward an input missing from the support
increases the $H(P)$ term by
$\varepsilon\log_2(1/\varepsilon)+O(\varepsilon)$. Concavity gives
an $O(\varepsilon)$ lower bound on the changes of the other
summands, by comparison with the endpoint of that mixture.
The entropy Hessian is negative definite there on the tangent
space $\{\sum_x v_x=0\}$, and the other Hessians are negative
semidefinite. Apply the analytic implicit function theorem
to the vanishing tangent gradient at any $d\in[0,1)$.
The resulting interior critical point is the unique maximizer
for nearby $d\in[0,1)$. The analytic continuation at zero is
provided by the polynomial form (3).

For a single deletion, two positions produce the same shorter
word precisely when they belong to the same run. In fact, if
positions $i<j$ give the same output, their two shifted substrings
must agree, forcing $x_i=x_{i+1}=\cdots=x_j$. Thus
$A_1(P)=n^{-1}\mathbb E_P a_n(X)$. At $d=0$, $F_n(P,0)=H(P)$.
Since the uniform source gives a uniform output conditional on
any $K=k$, the derivatives of the entropy terms at zero-deletion
optimum $U$ vanish on the tangent space. Consequently
$$
Dg_1(U)[z]=\sum_x z_x a_n(x),\qquad
D^2H(U)[z,w]=-\frac{2^n}{\ln 2}\sum_x z_xw_x .
$$
Differentiating the tangent stationarity equations yields
$D^2H(U)[v,z]+Dg_1(U)[z]=0$ for every tangent $z$, giving
the claimed $v$. The value derivative is
$g_1(U)=-n+\bar a_n$.

### 2. Higher coefficients and the limiting input gain

For each fixed $n$ expand $P_n(d)=U+dv+d^2w+O(d^3)$ in the simplex.
The $d^2$ increase in the optimized value over the fixed-uniform
value is $Dg_1(U)[v]+\frac12 D^2H(U)[v,v]
=\frac12 Dg_1(U)[v]$. Inserting $v$ gives the claimed variance.
At order $d^3$, the unknown $w$ enters only through
$Dg_1(U)[w]+ D^2H(U)[v,w]=0$. Any third derivative of
$P_n$ enters multiplied by the vanishing first derivative
of $H$ on the tangent space. The surviving terms give (1).
One can compute the $g_j$ from at most $j$ deletions through
$$
g_j(P)=\sum_{k=0}^{\min(j,n)}
  \binom nk(-1)^{j-k}\binom{n-k}{j-k}
     (H(PW_k)+A_k(P)),
$$
with the usual zero convention for binomial coefficients.

For the limit of the variance, construct the fair iid word by
truncating an alternating sequence of independent full run
lengths $G_i$ with $\Pr(G_i=\ell)=2^{-\ell}$ and an independent
fair initial bit. Put
$T_n=\min\{j:\sum_{i=1}^j G_i\ge n\}$ and
$Z_i=G_i\log_2 G_i-aG_i$ with the centering $a$ from Claim 2.
Then
$$
a_n(X)-na = \sum_{i=1}^{T_n} Z_i+E_n,
$$
where $E_n$ corrects the possibly truncated last run.
The full run containing position $n$ has a uniformly
exponential tail: each extra bit to its left or right
requires another independent fair continuation. Thus
$\sup_n\mathbb E E_n^2<\infty$. The event $T_n\ge i$ is
determined by $G_1,\ldots,G_{i-1}$. Since $T_n\le n$,
centering and orthogonality give mean zero and variance
$\mathbb E T_n\,\mathbb E Z_1^2$ for the stopped sum.
Also $T_n$ is the number of runs in the input word, with
$\mathbb E T_n=1+(n-1)/2$. The bounded second moment of $E_n$
gives $O(\sqrt n)$ for the covariance contribution. This
proves $\operatorname{Var}_U(a_n)/n\to\frac12\mathbb E Z_1^2$
and $\bar a_n/n\to a$. Since $a-1=c_1$ by its defining series,
the first derivative limit follows.

### 3. Comparison to the operational excess

The finite-block information theorem and the block-length
argument [1, 2] give
$$
\frac{\max_P J_n(P,d)-H(K)}n
  \le C(d)\le\frac{\max_P J_n(P,d)}n.
$$
For the lower bound, concatenate independent blocks and
bound the missing information in the unobserved lengths by
the sum of their entropies. The entropy of the full deletion
mask is $nh(d)$ and, conditional on $K$, it is uniform over
$\binom nk$ masks. Thus $H(K)=nh(d)-\mathbb E\log_2\binom nK$,
which gives (2).

For fixed $n$, the expectation on the right is $O_n(d)$ and
$h(d)=d\log_2(1/d)+O(d)$. For growing $n$, the elementary
bound $H(K)\le\log_2(n+1)$ proves the sufficient scale in
Claim 3. In detail, with $u=n d^3/\ln(1/d)\to\infty$,
the ratio $\ln(n+1)/(nd^3)$ tends to zero by writing
$\ln n=\ln u+3\ln(1/d)+\ln\ln(1/d)$.

## Verification

The result is analytical. It gives the exact finite-block
coefficients specified above. The operational cubic term
and the analytic radius of the operational excess remain open.

I checked the perturbative renewal calculation and all-orders
question of Kanoria and Montanari [1], the finite-block
boundary bound [2], and the optimizer uniqueness and
full-support result of Khodaiemehr and Feng [3]. The latter
gives these optimizer properties for all $0\le d<1$.
Searches for “binary deletion channel finite block analytic
optimizer”, “small deletion finite block run tilt” and
“deletion channel capacity third-order coefficient” found
related finite-block or operational studies. The explicit
finite-block cubic formula and the limiting variance of
the finite-block optimization gain were absent from the
sources I consulted.

## Dead ends

A fixed-$n$ expansion of the uncorrected value itself cannot
recover the operational $d\log_2 d$ term. Its first derivative
at zero is $-1-\log_2 n+\bar a_n/n$, which diverges as
$n\to\infty$. Deducting the block-length entropy removes this
divergence in the first derivative of the excess, but
bounding higher-order terms uniformly in $n$ requires
additional control of interacting deletion patterns.

## References

- [1] Y. Kanoria and A. Montanari, “Optimal coding for the binary deletion channel with small deletion probability,” *IEEE Trans. Inf. Theory*, 59(10), 6192–6219, 2013. [arXiv:1104.5546](https://arxiv.org/abs/1104.5546).
- [2] M. Dalai, “A new bound for the capacity of the deletion channel with high deletion probabilities,” 2011. [arXiv:1004.0400](https://arxiv.org/abs/1004.0400). See also the repository's [finite-block boundary derivation](../deletion-channel/2026-07-19-claude-fable-5-finite-n-baseline.md).
- [3] H. Khodaiemehr and C. Feng, “Orbit reduction and learned run distributions for finite-blocklength binary deletion channels,” 2026. [arXiv:2609.24889v2](https://arxiv.org/html/2609.24889v2).
