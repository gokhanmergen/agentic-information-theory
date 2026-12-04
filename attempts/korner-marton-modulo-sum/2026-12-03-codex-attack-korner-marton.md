---
problem: korner-marton-modulo-sum
date: 2026-12-03
attempter: codex-attack-korner-marton
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

At a correlated, nondegenerate doubly symmetric binary source (DSBS), nonconstant deterministic Ahlswede–Han descriptions incur a strictly positive sum-rate penalty at every fixed blocklength. The penalty has an explicit lower bound and, in one regime, an exact value attained by the common full-block parity. The single-letter equality with Körner–Marton also holds for arbitrary stochastic auxiliaries in an explicit neighborhood of each such source. On a second explicit neighborhood, Körner–Marton is optimal among arbitrary linear encoders at all blocklengths, with a bound that allows unequal encoder matrices. A consequence of the weighted Nair–Wang converse bounds the operational sum-rate gap by a product of two small mutual informations, giving fourth-order agreement with Körner–Marton near a correlated DSBS.

## Approach

I first tried to supply the effective lower approximation missing from the earlier multiletter formula. Retaining the source alphabet and comparing the information carried by either message through the two binary observation channels gives a computable near-symmetry bound. That bound leaves a gap at a fixed general asymmetric source. I then examined the equality conditions of the two-sided Ahlswede–Han objective at finite blocklength, and the stability of its single-letter minimum for independent stochastic descriptions from the two encoders.

## Claims

All information quantities use bits. Put \(Z=X\oplus Y\), and write \(F(P)\) for the operational minimum sum-rate of the frozen problem. Define the normalized deterministic Ahlswede–Han objective by
\[
S_m(P;f,g)=m^{-1}[H(U,V)+2H(Z^m\mid U,V)],\qquad
U=f(X^m),\quad V=g(Y^m).
\]

1. **[proved]** Let \(P_*\) be a DSBS with XOR probability \(0<p_0<1\), \(p_0\ne1/2\), and \(\rho=1-2p_0\). For every positive integer \(m\), every deterministic description pair with at least one nonconstant description satisfies
   \[
   m[S_m(P_*;f,g)-2h_2(p_0)]\ge
   \Gamma_m:=\min\left\{2^{1-m}\min(p_0,1-p_0),\
                     1-h_2\left(\tfrac{1-|\rho|^m}{2}\right)\right\}.
   \]
   If the entropy term is the minimum, the common full-block parity attains this bound. At any source \(P\) of total variation distance \(d\) from \(P_*\), with \(md\le1/2\) and \(8m^2d+5h_2(md)<\Gamma_m\), the minimum of \(S_m(P;f,g)\) over deterministic descriptions equals \(2H_P(Z)\), attained only by constant pairs.

2. **[proved]** Let \(P\) have full support and \(\operatorname{Cov}(X,Y)\ne0\). The explicit test \(2(C+c)\eta<c\), with \(C,c,\eta\) defined below, ensures that \(I(X,Y;U,V)+2H(Z\mid U,V)\) has minimum \(2H(Z)\) over all finite independent local auxiliary kernels \(P_{U|X}P_{V|Y}\). Its excess for any such pair is at least
   \[
   \frac{c-2(C+c)\eta}{2C+c}\,[I(X;U)+I(Y;V)].
   \]
   The condition holds on an open neighborhood of each \(P_*\) from Claim 1. It also holds at the specific source \(P=(41,9,11,39)/100\) in \(00,01,10,11\) order, where neither \(X\) nor \(Y\) is independent of \(Z\).

3. **[proved]** In a neighborhood of each \(P_*\) from Claim 1 the operational sum-rate satisfies
   \[
   0\ \le\ 2H(Z)-F(P)\ \le\
   \frac{\ln 2\,(\operatorname{Var}X+\operatorname{Var}Y)}
        {4\operatorname{Cov}(X,Y)^2\,\operatorname{Var}Z}
        I(Z;X)I(Z;Y).
   \]
   The neighborhood criterion below is decidable for full-support rational laws with strict inequalities. In particular \(2H(Z)-F(P)=O(\|P-P_*\|_{\rm TV}^4)\) as \(P\to P_*\).

4. **[proved]** Write \(\rho=\mathbb E[(-1)^Z]\), \(\mu_j=\mathbb E[(-1)^X\mid Z=j]\) for \(P(Z=j)>0\), and \(\tau=\mathbb E[\mu_Z^2]/\rho^2\). Suppose \(\rho\ne0\), \(|\mu_j|\le|\rho|\) on the support, and \(2\tau\le1\). Then \(2H(Z)\) is the exact minimum sum-rate both for reliable linear encoders and for the entire multiletter Ahlswede–Han family with deterministic linear descriptions. In fact for any binary matrices \(A,B\) with \(m\) columns, let \(D\) be a basis matrix for the span of both row spaces and \(C_0\) a basis matrix for their intersection. Then
   \[
   m[S_m(P;A,B)-2H(Z)]
   \ \ge\ (1-2\tau)[\operatorname{rank}D-H(C_0 Z^m)].
   \]
   The strict hypotheses hold on a neighborhood of every DSBS in Claim 1 and at \((41,9,11,39)/100\). The proof also covers affine descriptions because adding fixed output vectors does not affect the objective.

## Details

### 1. Finite-block deterministic rigidity

At the DSBS, \(Z^m\) is independent of \(X^m\) and of \(Y^m\). A chain rule gives the exact excess
\[
m[S_m(P_*;f,g)-2h_2(p_0)]
=H(U\mid V,Z^m)+H(V\mid U,Z^m)+I(U;V).
\]
Conditional on \(Z^m=z\), the vector \(X^m\) is uniform on \(\mathbb F_2^m\), and \(Y^m=X^m+z\). Compare the partition into fibers of \(f(x)\) with the partition into fibers of \(g(x+z)\). If the partitions differ, one of the conditional entropies \(H(U\mid V,Z^m=z)\), \(H(V\mid U,Z^m=z)\) is at least \(2^{1-m}\). In fact there is a conditioning cell of size \(k\ge2\) containing distinct output labels. Its entropy is at least \(h_2(1/k)\), since the indicator of one such label has probability between \(1/k\) and \(1-1/k\). The cell contributes at least \(k h_2(1/k)/2^m\ge2^{1-m}\), using concavity of \(h_2\) between 0 and \(1/2\).

The set of shifts where the partitions agree is empty or a coset of the subgroup of translations preserving the partition of \(g\). An agreeing shift aligns the partitions, and every other agreeing shift differs from it by an element of this subgroup. If the subgroup is proper, some nonzero binary linear functional vanishes on it. For a functional of Hamming weight \(j\) the probability of each parity under \(Z^m\) is at least \((1-|\rho|^j)/2\ge\min(p_0,1-p_0)\). Thus whenever a disagreement is possible, it has probability at least \(\min(p_0,1-p_0)\).

Otherwise the two partitions coincide after every translation. A translation-invariant equivalence relation on \(\mathbb F_2^m\) has classes exactly the cosets of the subspace \(L\) containing 0. Indeed invariance identifies equivalence of two points with membership of their difference in the class of 0, and transitivity makes that class closed under addition. Up to relabeling, \(U=\pi X^m\) and \(V=\pi Y^m\), where \(\pi\) is the quotient by \(L\). The quotient is nontrivial by the hypothesis, so
\[
I(U;V)=\log_2|\mathbb F_2^m/L|-H(\pi Z^m)
\ \ge\ 1-h_2((1-|\rho|^m)/2).
\]
The inequality follows by projecting the divergence from the uniform quotient law onto a nonzero linear functional of the quotient. Its lift has weight \(j\le m\). If both descriptions are the full-block parity, the quotient has dimension one, \(j=m\), and both conditional entropies are zero. This proves the bound and its attainment criterion. For \(|\rho|<1/\sqrt 2\), the parity term eventually is the smaller one since it is \(O(|\rho|^{2m})\).

For the stability assertion, the \(m\)-letter laws and their deterministic images differ in total variation by at most \(md\) by the independent product coupling. Write the unnormalized excess as \(2H(Z^m,U,V)-H(U,V)-2H(Z^m)\). The three entropy alphabets have sizes at most \(4^m,4^m,2^m\) since the first two are images of the pair of source words. The entropy continuity bound on these alphabets gives absolute change at most \(8m^2d+5h_2(md)\). It follows also from a maximal coupling of the corresponding variables and Fano's inequality. The identically constant pair costs exactly \(2H_P(Z)\) for any law.

### 2. Explicit single-letter stochastic stability

Let \(p_X=P(X=1),p_Y=P(Y=1),z_*=P(Z=1)\), \(v_X=p_X(1-p_X)\), \(v_Y=p_Y(1-p_Y)\), and \(k=\operatorname{Cov}(X,Y)\). Define
\[
L=1+\frac{|k|}{\min(p_X,1-p_X)\min(p_Y,1-p_Y)},\qquad
c=\frac{k^2\ln 2}{2L v_Xv_Y}.
\]
For \(j=0,1\), put \(k_j=\operatorname{Cov}(X,Y\mid Z=j)\) and
\(\lambda_{X,j}=\min_x P(X=x\mid Z=j)/P(X=x)\), with \(\lambda_{Y,j}\) defined the same way. Let
\[
C=\frac{\ln2}{4(v_Xv_Y)^2}
      \sum_jP(Z=j)\frac{k_j^2}{\lambda_{X,j}\lambda_{Y,j}},\qquad
\eta=\min\left\{1,\frac{\max(d_X^2,d_Y^2)}{2z_*(1-z_*)}\right\},
\]
where \(d_X=P(Z=1\mid X=1)-P(Z=1\mid X=0)\) and \(d_Y\) is defined with \(Y\). All denominators are positive.

Let \(A=I(U;X)\), \(B=I(V;Y)\). Pinsker in bits gives \(D(P\|Q)\ge 2\|P-Q\|_{\rm TV}^2/\ln 2\), and \(D(P\|Q)\le\chi^2(P\|Q)/\ln 2\) by \(\ln t\le t-1\). For any posterior \(q=P(X=1\mid U=u)\), the posterior probability of \(Z=1\) changes by \(d_X(q-p_X)\) from its unconditional probability. Applying the two bounds to the corresponding Bernoulli divergences gives \(I(U;Z)\le\eta A\). Similarly \(I(V;Z)\le\eta B\).

For \(P_U(u)>0\), write \(\alpha(u)=(P(X=1\mid u)-p_X)/v_X\) and define \(\beta(v)\) from \(Y,V\) in the same way. Then \(P(u\mid x)=P_U(u)[1+\alpha(u)(x-p_X)]\) and
\[
\frac{P_{UV}(u,v)}{P_U(u)P_V(v)}=1+k\alpha(u)\beta(v)\in[0,L].
\]
For \(t\in[0,L]\), \(t\ln t-t+1\ge(t-1)^2/(2L)\) by the second derivative bound \(1/t\ge1/L\) and continuity at zero. The Bernoulli \(\chi^2\) upper bound on \(A,B\) gives \(\mathbb E\alpha^2\ge A\ln2/v_X\) and \(\mathbb E\beta^2\ge B\ln2/v_Y\). Thus \(I(U;V)\ge cAB\).

When conditioning on \(Z=j\), \(P(u\mid j)\ge \lambda_{X,j}P_U(u)\) and the likelihood-difference coefficient becomes \(\alpha_j(u)=\alpha(u)P_U(u)/P(u\mid j)\). Therefore \(\mathbb E[\alpha_j(U)^2\mid Z=j]\le\mathbb E\alpha(U)^2/\lambda_{X,j}\). Pinsker bounds the latter unconditional second moment by \(A\ln 2/(2v_X^2)\), and the same holds for \(\beta\) with \(B,v_Y\). The conditional joint likelihood ratio has the same form \(1+k_j\alpha_j(u)\beta_j(v)\) because the two auxiliary kernels are independent given the pair of source letters. The \(\chi^2\) bound now gives \(I(U;V\mid Z)\le C AB\).

The excess of the stochastic objective from \(2H(Z)\) is
\[
G=A+B-2I(U;Z)-2I(V;Z)+I(U;V)-2I(U;V\mid Z).
\]
This follows from the chain rule and the conditional independence of the two auxiliaries. The bounds just proved give \(G\ge(1-2\eta)(A+B)-2C AB\). Also,
\(I(U;V\mid Z)\le\min\{A-I(U;Z),B-I(V;Z)\}\) by data processing conditional on \(Z\), and \(I(U;X\mid Z)=A-I(U;Z)\) since \(U-X-Z\). Consequently \(G\ge cAB-\eta(A+B)\). Weight the two inequalities in proportions \(c:2C\) to obtain the asserted coefficient. Constant auxiliaries attain zero excess. At any \(P_*\) both \(d_X,d_Y\) vanish and \(c>0\), giving strict feasibility and hence an open neighborhood by continuity.

### 3. Operational fourth-order bound from weighted converses

This section uses Nair–Wang's Theorem 4 directly. It does not require the independent local auxiliary inequalities from Claim 2 to tensorize. Put \(h=H(Z)\), \(L_X=H(X\mid Y)\), \(L_Y=H(Y\mid X)\), \(\delta_X=h-L_X=I(Z;Y)\), \(\delta_Y=h-L_Y=I(Z;X)\). Let \(s_X=P(Y=1\mid X=1)-P(Y=1\mid X=0)=k/v_X\), and define \(s_Y=k/v_Y\). When \(s_X\ne0\), solve the two equations for a binary kernel \(T_X(Z\mid Y)\) such that \(P(Z\mid X)=P(Y\mid X)T_X\). The difference between its \(Z=1\) probabilities in the two rows is \(d_X/s_X\). Use the mirror kernel \(T_Y(Z\mid X)\) for \(P(Z\mid Y)=P(X\mid Y)T_Y\). At \(P_*\) both solved kernels have identical rows \(\operatorname{Bern}(p_0)\), with entries strictly between zero and one. The two inversions are valid and strictly positive in a neighborhood. Shrink that neighborhood so
\[
\theta_X=\frac{(d_X/s_X)^2}{2v_Z},\qquad
\theta_Y=\frac{(d_Y/s_Y)^2}{2v_Z},
\quad v_Z=z_*(1-z_*),
\]
are both less than one. Validity is checked from the two binary matrix factorizations and these rational inequalities.

For every \(U-X-(Y,Z)\), compute \(I(U;Z)\) under the alternative coupling through \(T_X\). It has the same \((U,Z)\) marginal and also the same \((U,Y)\) marginal. The same Bernoulli relative entropy comparison as above gives \(I(U;Z)\le\theta_X I(U;Y)\). Thus the minimum of \(H(Z\mid U)-\theta_X H(Y\mid U)\) is attained at constant \(U\). Nair–Wang's first weighted constraint at weight \(1/\theta_X\), after scaling, yields
\[
R_Y+\theta_X R_X\ge h+\theta_X L_X.
\]
The mirror argument gives \(R_X+\theta_Y R_Y\ge h+\theta_Y L_Y\). If a \(\theta\) equals zero, the corresponding conclusion follows by taking Nair–Wang's weight to infinity since \(I(U;Z)=0\) for that direction, or by the ordinary cut-set bound in that direction.

Write \(a=R_X-L_X\), \(b=R_Y-L_Y\). The inequalities become \(b+\theta_X a\ge\delta_Y\), \(a+\theta_Y b\ge\delta_X\). Multiply these two by \((1-\theta_Y)/(1-\theta_X\theta_Y)\) and \((1-\theta_X)/(1-\theta_X\theta_Y)\), respectively. Adding and using \((1-\theta_Y)/(1-\theta_X\theta_Y)\le1\) and its mirror gives
\[
2h-(R_X+R_Y)\le\theta_X\delta_X+\theta_Y\delta_Y.
\]
Pinsker applied to \(P(Z\mid X)\) and \(P_Z\) gives \(\delta_Y\ge 2v_X d_X^2/\ln 2\), and \(\delta_X\ge 2v_Yd_Y^2/\ln2\). Substitute \(s_X=k/v_X,s_Y=k/v_Y\) to prove Claim 3. Since \(d_X,d_Y=O(\|P-P_*\|_{\rm TV})\) locally and the Bernoulli \(\chi^2\) upper bound gives \(\delta_X,\delta_Y=O(\|P-P_*\|_{\rm TV}^2)\), the operational deficit is fourth order. The opposite inequality follows from the standard common-syndrome achievability at \((h,h)\).

### 4. All-blocklength converse for arbitrary linear encoders

For \(b\in[-1,1]\), the divergence in bits of a binary law of bias \(b\) from the uniform law is \(\phi(b)=1-h_2((1-b)/2)\). The entropy power series
\[
\phi(b)=\frac{1}{\ln2}\sum_{\ell\ge1}\frac{b^{2\ell}}{(2\ell)(2\ell-1)}
\]
follows by integrating the power series of its derivative on \((-1,1)\), with endpoint values by continuity. Thus \(\phi(cb)\le c^2\phi(b)\) for \(-1\le c\le1\).

Let \(Q\) be an arbitrary law on \(\mathbb F_2^m\) and \(Q'\) the law after independent bit flips with possibly different biases \(c_i\) of the flip bits. If \(\widetilde X\sim Q\) and \(\widetilde Y\sim Q'\) are coupled by these flips, the chain rule and the one-bit inequality imply
\[
D(Q'\|\mathrm{Unif}_{2^m})
=\sum_i [1-H(\widetilde Y_i\mid\widetilde Y^{i-1})]
\le\sum_i c_i^2 [1-H(\widetilde X_i\mid\widetilde X^{i-1})].
\]
Indeed, conditional on the preceding outputs the current flip is still independent, and \(H(\widetilde X_i\mid\widetilde Y^{i-1})\ge H(\widetilde X_i\mid\widetilde X^{i-1})\) by data processing through the past flips.

Fix \(D\) of rank \(r\) as in the claim. To obtain \(Q\), draw \(D Z^m\) and then draw uniformly among the inputs with that image. This \(Q\) is invariant under translation by \(\ker D\) and \(D(Q\|\mathrm{Unif}_{2^m})=r-H(DZ^m)\) by the chain rule, since every coset has equal size. Given a value \(z\) of \(Z^m\), take \(c_i=\mu_{z_i}/\rho\). An unlifted input of law \(Z^m\) convolved with the independent flips has the same law as \(X^m\) conditional on \(Z^m=z\): the product marginals have biases \(\rho c_i=\mu_{z_i}\). Applying \(D\) to this convolution gives the same output as applying it to the convolution of the coset-uniform \(Q\) with the same flips. This uses the common \(D\)-image before adding flips and linearity of \(D\). Data processing and the preceding chain-rule estimate therefore give
\[
r-H(DX^m\mid Z^m=z)\le \sum_i
 \frac{\mu_{z_i}^2}{\rho^2}[1-H(\widetilde X_i\mid\widetilde X^{i-1})].
\]
Average over \(z\). Each coefficient has mean \(\tau\), and the law \(Q\) of the lifted input is independent of this averaging. Thus \(r-H(DX^m\mid Z^m)\le \tau[r-H(DZ^m)]\).

Now put \(U=AX^m,V=BY^m\). Given \(Z^m=z\), the pair of descriptions is a translate of the stacked linear image of \(X^m\), equivalent to \(DX^m\), so \(H(U,V\mid Z^m)=H(DX^m\mid Z^m)\). Let \(r_A,r_B,r_0\) be the ranks of \(A,B,C_0\). Choose independent output coordinates for the two descriptions. Their joint output determines \(C_0Z^m\) as the sum of the two inferred \(C_0\) images. The corresponding linear map from \(\mathbb F_2^{r_A}\times\mathbb F_2^{r_B}\) onto \(\mathbb F_2^{r_0}\) is surjective, since the \(C_0\) rows are independent within each encoder's row space. Its fibers have size \(2^{r_A+r_B-r_0}=2^r\), giving \(H(U,V)\le H(C_0Z^m)+r\). Since \(C_0 Z^m\) is also a function of \(DZ^m\),
\[
\begin{aligned}
m[S_m(P;A,B)-2H(Z)]
&=2H(U,V\mid Z^m)-H(U,V)\\
&\ge r-H(C_0Z^m)-2\tau[r-H(DZ^m)]\\
&\ge (1-2\tau)[r-H(C_0Z^m)].
\end{aligned}
\]
For reliable linear encoders themselves, \(H(Z^m\mid U,V)/m=o(1)\) by Fano and the sum of log message alphabet sizes bounds \(H(U,V)\). The resulting converse matches common-syndrome achievability. For the linear-description Ahlswede–Han family the zero matrices attain the minimum immediately. At a correlated DSBS, \(\mu_0=\mu_1=0\) and \(\rho\ne0\), so the inequalities hold strictly nearby. At the displayed rational law the three biases are \(1/40,-1/10,3/5\) for \(\mu_0,\mu_1,\rho\). Hence the linear regime includes off-surface rational sources.

## Verification

Here is an exact check of the stochastic single-letter instance from Claim 2. Factors \(\ln 2\) cancel from the strict test.

~~~python
from fractions import Fraction as Q

joints = [[Q(41, 100), Q(9, 100)], [Q(11, 100), Q(39, 100)]]
x, y = sum(joints[1]), joints[0][1] + joints[1][1]
z = joints[0][1] + joints[1][0]
vx, vy = x * (1 - x), y * (1 - y)
k = joints[1][1] - x * y
L = 1 + abs(k) / (min(x, 1 - x) * min(y, 1 - y))
c = k**2 / (2 * L * vx * vy)
dx = joints[1][0] / x - joints[0][1] / (1 - x)
dy = joints[0][1] / y - joints[1][0] / (1 - y)
eta = max(dx**2, dy**2) / (2 * z * (1 - z))

def likelihood_min(posterior, prior):
    return min(posterior / prior, (1 - posterior) / (1 - prior))

a0 = joints[1][1] / (1 - z)
a1 = joints[1][0] / z
C = (
    (1 - z) * (a0 * (1 - a0))**2
    / (likelihood_min(a0, x) * likelihood_min(a0, y))
    + z * (a1 * (1 - a1))**2
    / (likelihood_min(a1, x) * likelihood_min(1 - a1, y))
) / (4 * (vx * vy)**2)
assert dx != 0 and dy != 0
assert 2 * (C + c) * eta < c
~~~

Claim 1 concerns the deterministic optimization at each fixed \(m\), Claim 2 concerns stochastic auxiliaries at \(m=1\), Claim 3 concerns the operational frozen sum-rate, and Claim 4 concerns linear encoders and linear descriptions at all blocklengths. The rational script above, catalog check and statement-lock check passed. The attempt contains mathematical arguments without a Lean resolution.

## Dead ends

The computable finite optimizations from the preceding attempts approximate \(F\) from above. The finite-block stability radii here shrink with \(m\) and do not provide a stopping rule for that approximation. In particular, finite-block equality on a neighborhood of a DSBS gives no common neighborhood for the entire multiletter hierarchy. The conditional mutual information estimates in Claim 2 are one-letter estimates for binary observations. A direct tensorization would have to control arbitrary descriptions of vector observations.

I also derived the weighted inequalities in Claim 3 by applying conditional Fano to the code messages and recoupling the two binary channels. The result is already contained in Nair–Wang's weighted converse at the associated weights. The quantitative product bound is a consequence of choosing and combining those weights, and leaves a gap for positive \(\delta_X\delta_Y\). I did not obtain a convergent effective family of lower bounds for general asymmetric sources.

## References

- Prior attempts [gap map and multiletter formula](2026-12-01-claude-opus-5-5-gap-map-and-multiletter.md), [local source transfer](2026-12-02-codex-open-network.md), and [one-sided auxiliary tensorization and replacement](2026-12-03-codex-wave-korner-marton.md).
- J. Körner and K. Marton, “How to encode the modulo-two sum of binary sources,” IEEE Trans. Inf. Theory, 25(2), 219–221, 1979. The bibliographic record and the common-syndrome proof in the later primary comparison sources were checked. [Original paper record](https://doi.org/10.1109/TIT.1979.1056022)
- R. Ahlswede and T. S. Han, “On source coding with side information via a multiple-access channel and related problems in multi-user information theory,” IEEE Trans. Inf. Theory, 29(3), 396–412, 1983, Theorem 10. [Published text](https://noah.nrw/ubbihs/download/pdf/5110200)
- M. Sefidgaran, A. Gohari and M. R. Aref, “On Körner–Marton's sum modulo two problem,” IWCIT, 2015. The author institution abstract states the single-letter AH conjecture addressed in Claim 2. [Publication record](https://research.cuhk.edu.hk/en/publications/on-k%C3%B6rner-martons-sum-modulo-two-problem-2/)
- C. Nair and Y. N. Wang, “On optimal weighted-sum rates for the modulo sum problem,” IEEE ISIT, 2416–2420, 2020, Theorem 4, Lemma 2, Proposition 2. [Author copy](https://dustin-wang.github.io/On-optimal-weighted-sum-rates-for-the-modulo-sum-problem.pdf)
- T. Kakishima and S. Watanabe, “A numerical study of multi-letter Ahlswede–Han scheme for modulo-sum problem,” ISITA, 84–88, 2022. [Publisher record](https://www.ieice.org/publications/proceedings/article.php?expandable=15&iconf=ISITA&session_num=T-3-102&year=2022)
- Y. Tsujino and S. Watanabe, “The Condition for Structured Coding to Improve Random Coding in the Binary Modulo-sum Problem,” 2026, Theorem 4 and Corollary 5. [Author version](https://arxiv.org/html/2606.25570v2)

For novelty I compared the equality and neighborhood claims with Ahlswede–Han Theorem 10, Nair–Wang's weighted conditions, and the adjacent-XOR improvement analyzed by Tsujino and Watanabe. I searched for “Ahlswede Han sum rate conjecture neighborhood DSBS,” “two-sided Ahlswede Han equality binary modulo sum” and “Nair Wang modulo sum near doubly symmetric.” I did not find the finite-block rigidity estimate, the explicit open single-letter regime or the product bound on the operational deficit. The product bound uses the prior weighted converse.

For Claim 4 I checked the linear-auxiliary constructions in Kakishima–Watanabe and Tsujino–Watanabe and searched for “Körner Marton arbitrary linear encoders Ahlswede Han neighborhood” and “entropy deficit linear projection cosets binary symmetric channel.” I found smoothing results for linear codes and the source-specific adjacent-XOR construction, but no all-matrices converse under the conditional-bias criterion above. [Pathegama and Barg, Smoothing of Binary Codes](https://pmc.ncbi.nlm.nih.gov/articles/PMC10670042/)
