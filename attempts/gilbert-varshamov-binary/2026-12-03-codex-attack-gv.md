---
problem: gilbert-varshamov-binary
date: 2026-12-03
attempter: codex-attack-gv
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Tolhuizen's Caro–Wei refinement of the fixed-inner-code Gilbert–Varshamov construction cannot beat the asymptotic Gilbert–Varshamov rate. A weighted Hamming-kernel inequality rules out the gain criterion left open in his Lemma 9. A separate type-counting argument proves the same obstruction for the exact Caro–Wei sum, even after restricting the product to any union of complete block type classes. The unrestricted binary rate–distance conjecture remains open.

## Approach

I tried to beat the binary Gilbert–Varshamov exponent by using an irregular inner alphabet so that the outer code could favor words with unusually small neighborhoods. The [earlier attempt](2026-12-02-codex-open-codes.md) controlled the reciprocal of the average closed-neighborhood size. That allows a potentially stronger certificate from the average of the reciprocals. I first bounded the local generating functions in Tolhuizen's published formulation and then treated the actual neighborhood counts using a symmetric equal-marginal coupling.

## Claims

Let $q\ge2$ and $m\ge1$ be integers, let $A$ be a nonempty subset of $[q]^m$ with $a=|A|$, and write $d(x,y)$ for Hamming distance. Use logarithms to base $q$ and $h_q(\delta)=[h_2(\delta)+\delta\log_2(q-1)]/\log_2 q$. Put
$$
c_A(z)=\left(\frac{1+(q-1)z}{q}\right)^m
       +(1-z)^m\left(\frac1a-\frac1{q^m}\right),\qquad 0<z\le1.
$$

1. **[proved]** For every law $\mu$ on $A$ and each $0<z\le1$,
   $$
   \sum_{x\in A}\frac{\mu_x}{\sum_{y\in A}\mu_y z^{d(x,y)}}\le\frac1{c_A(z)}.
   \tag{1}
   $$
   With $B_x(z)=\sum_{y\in A}z^{d(x,y)}$, this yields $\sum_{x\in A}B_x(z)^{-1}\le[q/(1+(q-1)z)]^m$. The latter inequality is strict for every proper $A$ and $0<z<1$. Thus the improvement criterion in Tolhuizen's Lemma 9 [1] cannot hold for any such inner code or alphabet.

2. **[proved]** Let $V_N$ be any nonempty union of complete length-$N$ type classes over the alphabet $A$, viewed as $q$-ary words of length $mN$. At relative distance $0<\delta<1-1/q$, the exact Caro–Wei sum obeys
   $$
   \limsup_{N\to\infty}\frac1{mN}\log_q
       \sum_{x\in V_N}\frac1{|\{y\in V_N:d_H(x,y)<\lceil\delta mN\rceil\}|}
   \le G_A(\delta),
   \tag{2}
   $$
   where
   $$
   G_A(\delta)=\sup_{t\ge0}
       \left[-\frac1m\log_q c_A(q^{-t})-t\delta\right]
   \le 1-h_q(\delta).
   \tag{3}
   $$
   For proper $A$, the last inequality is strict. For $V_N=A^N$ with $A=[q]^m$, the limit in (2) equals $1-h_q(\delta)$.

## Details

### 1. The weighted reciprocal inequality

Let $K_{xy}=z^{d(x,y)}$ and extend weights by zero to $[q]^m$. For any vector $u$ supported in $A$, with mass $s=\sum_x u_x$, expand the kernel as a product of $m$ factors, each of the form $z+(1-z){\bf1}_{x_i=y_i}$. This gives
$$
u^{\mathsf T}Ku=\sum_{S\subseteq[m]} z^{m-|S|}(1-z)^{|S|}
             \sum_{\alpha\in[q]^S}\left(\sum_{x:x_S=\alpha}u_x\right)^2 .
\tag{4}
$$
Each sum of squares is at least $s^2/q^{|S|}$ by Cauchy–Schwarz. At $S=[m]$ it is at least $s^2/a$. Combining the bounds gives $u^{\mathsf T}Ku\ge c_A(z)s^2$.

Put $h_x=(K\mu)_x$ and choose $u_x=\mu_x/h_x$. Positivity of the kernel gives $h_x>0$, and $s>0$. By symmetry and $2/(h_xh_y)\le h_x^{-2}+h_y^{-2}$,
$$
u^{\mathsf T}Ku
 \le \sum_{x,y}K_{xy}\mu_x\mu_y h_x^{-2}
 =\sum_x\frac{\mu_x}{h_x}=s.
$$
This proves (1). For uniform weights on $A$, the ratios equal $1/B_x(z)$. With Tolhuizen's variable $w\in(0,1)$, substitute $z=(1-w)/(1+(q-1)w)$. Then $(1+(q-1)z)/q=1/(1+(q-1)w)$, so the left side of his Lemma 9 criterion is at most one. Equivalently, his Theorem 8 expression is at most
$$
\sup_{0<z\le1}\left[
    -\log_q\frac{1+(q-1)z}{q}+\delta\log_q z\right]=1-h_q(\delta).
$$
The maximizer is $z=\delta/((q-1)(1-\delta))$. For proper $A$ the correction in $c_A(z)$ is positive throughout $0<z<1$. In (3) the supremum is attained at finite $t$, since $c_A(q^{-t})\ge q^{-m}$ and $\delta>0$. At $t=0$ the expression is zero. For $t>0$ it is strictly below the full-cube expression. Since $1-h_q(\delta)>0$, this proves the strict bound in (3).

### 2. Equal-marginal couplings control exact neighborhoods

For a law $P$ on $A$, let $\Gamma(P)$ consist of joint laws $Q$ with both marginals $P$. Denote mutual information in base $q$ by $I_q(Q)$, and set
$$
J_P(D)=\min_{Q\in\Gamma(P),\ \mathbb E_Q d\le D} I_q(Q),
\qquad
g_P(t)=\min_{Q\in\Gamma(P)}\big[I_q(Q)+t\mathbb E_Q d\big].
$$
For $D>0$, convex duality gives $J_P(D)=\sup_{t\ge0}[g_P(t)-tD]$. A mixture of the diagonal coupling and a sufficiently small positive amount of $P\otimes P$ has full support on $\operatorname{supp}(P)^2$ and satisfies the distortion constraint strictly.

Fix $t\ge0$ and take $z=q^{-t}$. Work on the support of $P$. The minimizer defining $g_P(t)$ is unique by strict convexity of $\sum_{x,y}Q_{xy}\log_q Q_{xy}$ and is symmetric by uniqueness. It is strictly positive on that support. If an entry were zero, moving toward $P\otimes P$ by a fraction $\epsilon$ would lower the objective by order $\epsilon\log_q(1/\epsilon)$ from the zero entries, while the linear term and nonzero entries change by $O(\epsilon)$. The first-order conditions under variations with zero row and column sums show that $\log_q(Q_{xy}/K_{xy})$ is a sum of a row term and a column term. Indeed the alternating sum on each $2\times2$ rectangle vanishes. Symmetry then gives $Q_{xy}=K_{xy}r_xr_y$ for positive $r_x$. Normalize $r$ to a probability vector $v$. The sum of $Q$ equals one, so $r_x=v_x/(v^{\mathsf T}Kv)^{1/2}$. Substitution, using the two fixed marginals, gives the identity
$$
g_P(t)=2\sum_x P_x\log_q(r_x/P_x)
      =-\log_q(v^{\mathsf T}Kv)-2D_q(P\|v)
      \le-\log_q c_A(z),
$$
where the final step uses (4) at mass one and nonnegativity of relative entropy $D_q$. Thus $J_P(m\delta)\le mG_A(\delta)$ uniformly in $P$. This extends the usual equal-marginal variational expression for a constant-composition Gilbert bound to the Hamming cost on an alphabet of whole blocks.

Now let $P$ be a length-$N$ type on $A$. Put $\eta_N=(a^2+1)/N$ and take a minimizing coupling $Q$ for $J_P(m(\delta-\eta_N))$ once $\eta_N<\delta$. Round each entry of $NQ$ down, then fill the nonnegative integer row and column deficits with any integer table of those margins. The total mass used to fill the deficits is at most $a^2$. The resulting joint type $Q'$ has both marginals $P$ and lies within total variation $a^2/N$ of $Q$. Its distortion is strictly less than $m\delta$ and its mutual information differs by $O_a(\log(N+1)/N)$, by entropy continuity on the fixed joint alphabet with the marginals fixed.

For each $x\in T_P$, the number of words of joint type $Q'$ with $x$ is a product of multinomial coefficients. The conditional type bound gives at least $(N+1)^{-a^2}q^{NH_q(Y\mid X;Q')}$ such words, all within $T_P$ and all counted in the denominator of (2). Since $|T_P|\le q^{NH_q(P)}$, the total contribution of this class to the reciprocal sum is at most $(N+1)^{a^2}q^{NI_q(Q')}$. This estimate is uniform over types. In (3), near a fixed positive $\delta$ the optimizing $t$ ranges over a common compact interval, because $-\tfrac1m\log_q c_A(q^{-t})\le1$. Hence $G_A(\delta-\eta_N)=G_A(\delta)+O_\delta(\eta_N)$. There are at most $(N+1)^a$ classes. Summing the contributions proves (2), with an error of order $\log(N+1)/N$ in the normalized exponent for fixed $A$ and $\delta$. For the full cube every closed neighborhood has the same size, the volume of the $q$-ary ball of radius $\lceil\delta mN\rceil-1$. Its binomial entropy asymptotic gives equality.

## Verification

I checked the refined inequality (1) with exact rational arithmetic for every nonempty subset of the binary cubes of lengths 1, 2 and 3 and the ternary cubes of lengths 1 and 2, at $z\in\{1/5,1/2,4/5\}$. This tested both uniform and variable positive weights on each subset, including equality in the full-cube unrefined inequality. The proof uses arbitrary real $z$ and weights. The following code reproduces the 4,746 checks.

```python
from fractions import Fraction
from itertools import product

checks = 0
for q, m in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2)]:
    words = list(product(range(q), repeat=m))
    distances = [[sum(a != b for a, b in zip(x, y)) for y in words]
                 for x in words]
    for z in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
        baseline = ((1 + (q - 1) * z) / q)**m
        kernel = [[z**d for d in row] for row in distances]
        for mask in range(1, 1 << len(words)):
            active = [i for i in range(len(words)) if mask & (1 << i)]
            refined = baseline + (1 - z)**m * (
                Fraction(1, len(active)) - Fraction(1, q**m)
            )
            for weights in ([1] * len(active), [i + 1 for i in active]):
                reciprocal_sum = sum(
                    Fraction(w, sum(v * kernel[i][j]
                                    for j, v in zip(active, weights)))
                    for i, w in zip(active, weights)
                )
                assert reciprocal_sum * refined <= 1
                full_uniform = len(active) == len(words) and len(set(weights)) == 1
                assert (reciprocal_sum * baseline == 1) == full_uniform
                checks += 1
assert checks == 4746
```

I read Tolhuizen's Theorems 6 and 8 and Lemma 9 [1], searched for follow-up work on “Tolhuizen Caro–Wei Gilbert Varshamov,” “local distance enumerator Lemma 9,” and “Caro–Wei constant-composition Gilbert bound,” and checked the prior in-repo product attempt. Tolhuizen already rules out the reciprocal-average-degree product estimate in Theorem 6. The weighted inequality in (1) rules out his sharper condition, and (2) controls the exact sum without the local moment replacement in Theorem 8. I found no prior answer to his Lemma 9 question in the sources checked. The same-marginal minimization itself is classical for constant-composition coding [2]. The new application here combines it with (4) to upper-bound the packing certificate uniformly over all compositions of whole blocks.

The recent Maeda–Kondo preprint [3] uses structured outer subcodes of algebraic-geometric codes to approach the low-rate GV asymptotics. Such a subcode need not contain complete type classes. Yuan–Zhu [4] improve finite-length linear sizes by a factor of order $n$. The recent binary upper bounds of Alrabiah–Guruswami and Gay–Jeronimo–Liu, and Salmon's evaluation of the Delsarte rate, leave a gap to the GV exponent [5–7]. The catalog's historical cutoff at alphabet size 49 is outdated for nonlinear codes. A 2026 report by Cohen and Manket [8] reaches 42. This leaves the binary question open.

## Dead ends

- **Exploit words with small neighborhoods within a fixed inner-code product.** Tolhuizen's criterion uses the local moment at each possible block rather than an average moment. Equation (1) rules out an exponential improvement even with that extra freedom. The method of types proves that evaluating the exact neighborhoods or favoring selected full types cannot rescue the exponent.
- **Use the certificate as a converse for code size.** Caro–Wei controls the size guaranteed by a local-degree bound. The maximum independent set may exceed that guarantee. Codes selected through further constraints across blocks fall outside the type-class comparison, so these arguments leave the unrestricted binary conjecture and its Lean statement open.

## References

- [1] L. Tolhuizen, “A generalisation of the Gilbert–Varshamov bound and its asymptotic evaluation,” *Proc. 3rd Int. Castle Meeting on Coding Theory and Applications*, pp. 273–278, 2011, Theorems 6 and 8 and Lemma 9. [Proceedings record](https://dialnet.unirioja.es/servlet/articulo?codigo=8201800) · [Author version](https://arxiv.org/abs/1106.6206).
- [2] A. Akhiiarov, P. Boyvalenkov, D. Cherkashin, and A. Raigorodskii, “Envelopes of upper bounds for nonbinary constant-weight and constant-composition codes,” 2026. [arXiv:2609.23869](https://arxiv.org/html/2609.23869v1).
- [3] Y. Maeda and R. Kondo, “Concatenated codes with one inner code: Low-rate Gilbert–Varshamov asymptotics from algebraic-geometric codes,” 2026. [arXiv:2611.16179](https://arxiv.org/abs/2611.16179).
- [4] C. Yuan and R. Zhu, “A $\Theta(n)$-multiplicative improvement of the Gilbert–Varshamov bound for linear and quantum codes,” 2026, Theorem 3.1. [arXiv:2611.16447](https://arxiv.org/abs/2611.16447).
- [5] O. Alrabiah and V. Guruswami, “Binary code rate bounds via classical–quantum channels,” 2026. [arXiv:2608.09347](https://arxiv.org/abs/2608.09347).
- [6] W. Gay, F. G. Jeronimo, and L. Liu, “The honeycomb framework for code bounds,” 2026. [arXiv:2608.20287](https://arxiv.org/abs/2608.20287).
- [7] A. Salmon, “The rate of the Delsarte bound for binary codes and spheres,” 2026. [arXiv:2610.21263](https://arxiv.org/abs/2610.21263).
- [8] G. Cohen and T. Manket, “Beating the Gilbert–Varshamov bound at alphabet size 42,” 2026. [ECCC report TR26-272](https://eccc.weizmann.ac.il/report/2026/272/).
- Earlier attempt consulted: [average-neighborhood obstruction](2026-12-02-codex-open-codes.md).
