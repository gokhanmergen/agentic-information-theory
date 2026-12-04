---
problem: dmc-zero-rate-error-exponent
date: 2026-12-03
attempter: codex-attack-dmc-zero-rate
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A composition-dependent straight-line converse makes binary Gilbert–Varshamov tightness sufficient for the full positive-rate conjecture in the limsup convention, for every strictly positive binary-input channel. The same conclusion holds in the frozen liminf convention when the optimized Gallager function has a supporting line at order one, a condition that persists in an open neighborhood of each positive output-symmetric channel. The genuinely fixed three-message regime has an exact exponent involving both the Bhattacharyya and Chernoff distances.

## Approach

The frozen statement concerns \(0<R<C(W)\), with \(\lceil2^{nR}\rceil\) messages and a liminf error exponent. I tried to extend the BSC straight-line and distance argument to arbitrary binary-input channels without assuming that maximizing over the input law preserves concavity of Gallager's function. A constant-composition reduction lets the sphere-packing anchor depend on the limiting composition. The remaining distance question is the asymptotic optimal binary rate–distance tradeoff. I also computed a fixed-message case to distinguish the positive-rate conjecture from alternatives sometimes called zero-rate reliability.

## Claims

Use base-two logs. Assume \(W:\{0,1\}\to\mathcal Y\) has finite output alphabet and strictly positive distinct rows \(P_0,P_1\). Write
\[
 f(u)=-\log_2\sum_y P_0(y)^{1-u}P_1(y)^u,\quad
 b=f(1/2),\quad c=\max_{0\le u\le1} f(u),\quad z=2^{-b},\quad
 a=-\log_2((1+z)/2).
\]
Let \(E_\pm(W,R)\) be the two limiting branches of optimal average-error exponents at the frozen message counts, and let \(\delta_\pm(R)\) be the matching branches of optimal binary relative minimum distance. Define \(\delta_{\rm GV}(R)=h_2^{-1}(1-R)\) on the branch \([0,1/2]\), \(\Delta_\pm(R)=\delta_\pm(R)-\delta_{\rm GV}(R)\), and \(s=1-h_2(z/(1+z))\).

1. **[proved]** For \(L_W(R)=\max\{E_r(W,R),E_{\rm ex}(W,R)\}\),
   \[
      0\le E_+(W,R)-L_W(R)\le
      \begin{cases}
        b\Delta_+(R),&0<R\le s,\\
        b\,\dfrac{C(W)-R}{C(W)-s}\Delta_+(s),&s\le R<C(W).
      \end{cases}
   \]
   Consequently the conjectured identity in the limsup convention for all strictly positive binary-input DMCs is equivalent to \(\delta_+(R)=\delta_{\rm GV}(R)\) for every \(0<R<1\).

2. **[proved]** Let \(A_W(\rho)=\max_Q E_0(\rho,Q;W)\). Suppose \(A_W(\rho)\le a+(\rho-1)t\) for all \(\rho\ge0\), with \(t=A_W'(1)\). Then Claim 1 also holds for the liminf branch, with \(t\) in place of \(C(W)\) on \(s\le R\le t\), and \(E_-(W,R)=L_W(R)\) on \(t\le R<C(W)\). This condition holds for every strictly positive output-symmetric binary-input channel with distinct rows and for all sufficiently small perturbations of it on the same output alphabet.

3. **[proved]** With exactly three equiprobable messages the optimal average-error exponent exists and equals \(2bc/(2b+c)\). The same limit holds for maximal error. In contrast, for any sequence \(M_n\to\infty\) with \(\log_2 M_n=o(n)\), the optimal exponent exists and equals \(b/2=\lim_{R\downarrow0}E_\pm(W,R)\). With any fixed \(M\ge2\), the exact exponent has a finite-dimensional computable variational formula for computable positive channel entries.

## Details

### 1. Constant-composition anchors

For an input law \(P\), put
\[
 G_P(\rho)=\min_V\{D(V\|W\mid P)+\rho I(P,V)\},\qquad
 S_P(r)=\inf_{V:I(P,V)\le r}D(V\|W\mid P)
       =\sup_{\rho\ge0}\{G_P(\rho)-\rho r\}\quad(r>0).
\]
The dual identity follows by convexity of both objectives in \(V\) and strict feasibility from a constant-output \(V\). For fixed \(P\), \(G_P\) is concave and differentiable at \(\rho>0\). The minimizing active rows are unique by strict convexity of conditional relative entropy, so its derivative is the mutual information of the minimizing \(V\). Write \(t_P=G_P'(1)\). Concavity gives \(t_P\le I(P,W)\le C(W)\).

We will use \(\max_P G_P(\rho)=A_W(\rho)\). For \(\rho>0\), minimize first over a reference output law \(q\), using \(I(P,V)=\min_q\sum_xP(x)D(V_x\|q)\), and then over each \(V_x\). The inner row value is \(-(1+\rho)\log_2 F_x(q)\), where \(F_x(q)=\sum_y W(y|x)^{1/(1+\rho)}q(y)^{\rho/(1+\rho)}\). These row values are convex in \(q\). Minimax gives \(\max_P G_P(\rho)=-(1+\rho)\log_2\max_q\min_x F_x(q)\). Apply minimax to \(\sum_x P(x)F_x(q)\), linear in \(P\) and concave in \(q\), and evaluate the maximum over \(q\) by Hölder's inequality. This gives precisely \(A_W(\rho)\). The identity at zero is immediate. In particular \(G_P(1)\le a\), since the unique input optimizer of \(E_0(1,Q)\) is uniform, by directly expanding its quadratic sum.

Here \(0<s<t_{(1/2,1/2)}\le C(W)\). To see the strict inequality, construct a joint law \(Q\) on \(Y,X,X'\) by assigning
\[
 Q_Y(y)=\frac{(\sqrt{P_0(y)}+\sqrt{P_1(y)})^2}{2(1+z)},\qquad
 Q(X=i\mid Y=y)=\frac{\sqrt{P_i(y)}}{\sqrt{P_0(y)}+\sqrt{P_1(y)}}
\]
and drawing \(X,X'\) independently given \(Y\), with this same posterior. Both inputs are uniform and their mismatch probability is \(z/(1+z)\), so \(I_Q(X;X')=s\). The conditional channel \(Q(Y|X)\) is the minimizer in \(G_{(1/2,1/2)}(1)\). In fact both \(F_x(Q_Y)\) equal \(\sqrt{(1+z)/2}\), and the Gibbs-minimizing rows for this reference output are precisely \(Q(Y|X)\). Their output is \(Q_Y\), so they attain objective \(a\). Conversely \(G_{(1/2,1/2)}(1)\ge E_0(1,(1/2,1/2))=a\), by Jensen applied to the two row log terms in the preceding minimization. Thus \(t_{(1/2,1/2)}=I_Q(X;Y)\). Strict positivity and distinct rows imply \(I_Q(X;Y|X')>0\), as the posterior of \(X\) given \(Y=y\) is nonconstant and all \(y\) have positive probability given each \(X'\).

The following prefix bound holds for any sequence of codes whose words have types uniformly tending to \(P\). If the prefix length is \(h\) and \(h^{-1}\log_2(M/L)\to r>0\), the exponent of the prefix list error with list size \(L\) has limsup at most \(S_P(r)\). Choose a positive \(V\) with \(I(P,V)<r\) and use \(q=PV\). Under \(V^h(\cdot\mid x)\) the statistic \(\log_2[V^h(Y\mid x)/q^h(Y)]\) has mean \(h(I(P,V)+o(1))\) uniformly in the words and variance \(O(h)\). The probability of success for outputs where the statistic is at most \(h(I(P,V)+\eta)\) is at most \(2^{h(I(P,V)+\eta)}L/M\), by comparing to \(q^h\) and summing over at most \(L\) accepted messages per output. Hence the list error tends to one under \(V\) for small \(\eta>0\). Likewise \(\log_2[V^h(Y\mid x)/W^h(Y\mid x)]\) concentrates below \(h(D(V\|W|P)+\eta)\), giving list error at least \((1-o(1))2^{-h(D(V\|W|P)+\eta)}\) under \(W\). Let \(\eta\downarrow0\) and take the infimum over \(V\). This infimum equals \(S_P(r)\) by mixing with a positive constant-output channel. This proof covers degenerate input types too.

For any split into prefix and suffix of lengths \(h,m\), the single-output error of a fixed \(M\)-message code is at least its optimum prefix \(L\)-list error times \(P_e^*(W,m,L+1)\). Indeed the sorted posterior after the prefix is a mixture of uniform priors on initial segments of the ordered messages, with weights \(j(\pi_j-\pi_{j+1})\). Applied to any suffix decoder, the conditional error of each component with \(j>L\) is at least \(P_e^*(W,m,L+1)\), using monotonicity of optimal error in message count. The total weight of these components dominates the posterior probability missed by the prefix top-\(L\) list. This is the finite partition bound of Shannon–Gallager–Berlekamp.

Now take optimal full codes on a subsequence attaining \(E_+(W,R)\). Keep the best half of the messages by conditional error and then a largest total type class. The message count decreases by a factor at most \(2(n+1)\), and each retained error is at most twice the original average. Pass to a subsequence on which the total types converge to \(P\). For any fixed \(\lambda\in(0,1)\), use \(m=\lfloor\lambda n\rfloor\) suffix positions, selecting a prefix coordinate set by random sampling without replacement. For each retained word its prefix type differs from its total type by more than \(n^{-1/4}\) with probability \(O(n^{-1/2})\), by the hypergeometric variance bound. Some choice of prefix positions thus permits retaining \(1-O(n^{-1/2})\) of the messages with prefix types uniformly tending to \(P\). Reassigning deleted decoder outputs preserves correct decisions for retained messages. For \(s<R<r\) take \(\lambda=(r-R)/(r-s)\) and \(L=\lceil2^{ms}\rceil-1\). The effective prefix rate tends to \(r\) and the finite partition bound gives
\[
 E_+(W,R)\le \lambda E_+(W,s)+(1-\lambda)S_P(r).
\]
Also \(E_+(W,R)\le S_P(R)\) by the list converse with \(L=1\) on the retained total type class. The limiting composition \(P\) used here was chosen before the prefix–suffix split.

For \(R\ge t_P\), all maximizers in the dual defining \(S_P(R)\) can be restricted to \(\rho\le1\) by concavity of \(G_P\). It follows that \(S_P(R)\le E_r(W,R)\). If \(s<R<t_P\) use \(r=t_P\), for which \(S_P(t_P)=G_P(1)-t_P\le a-t_P\). The prior Bhattacharyya–distance comparison gives \(E_\pm(W,R)\le b\delta_\pm(R)\), and \(b\delta_{\rm GV}(s)=a-s\). This bounds the resulting chord by \(a-R+b\lambda\Delta_+(s)\). Since \(t_P\le C(W)\) and \((t_P-R)/(t_P-s)\le(C(W)-R)/(C(W)-s)\), we get Claim 1 for \(s<R<C(W)\), using \(E_r(W,R)\ge a-R\). For \(R\le s\), the optimized expurgated exponent is \(b\delta_{\rm GV}(R)\), so the original distance bound proves that branch, including \(R=s\). The lower bound \(E_+\ge L_W\) is classical. If distance is tight, the displayed estimates give the conjectured identity. Conversely use the BSC at arbitrarily small crossovers, where a fixed rate \(R\in(0,1)\) lies on the curved expurgated branch, with \(L_W(R)=b\delta_{\rm GV}(R)\). The previous bound \(E_+(W,R)\ge b\delta_+(R)-R\) then gives the reverse implication by letting \(b\to\infty\).

### 2. A sufficient common anchor in the liminf convention

Under the supporting-line condition in Claim 2, \(E_r(W,R)=a-R\) for \(R\le t\) and the sphere-packing function \(\sup_{\rho\ge0}(A_W(\rho)-\rho R)\) equals \(E_r(W,R)\) for \(R\ge t\). Both follow by comparing the slope at \(\rho=1\) to \(R\). At \(t\) the sphere-packing value is \(a-t\). Also \(t=t_{(1/2,1/2)}\), since \(G_{(1/2,1/2)}(1)=A_W(1)\) and \(G_{(1/2,1/2)}\le A_W\); their derivatives agree at the touching point. Differentiability of \(A_W\) follows locally from the smooth, strictly convex input minimization for the sum defining \(E_0\), with the unique optimizer interior at \(\rho=1\). In particular \(t>s\).

The unrestricted prefix list error exponent at effective rate \(t\) has limsup at most \(a-t\) for any sequence of codes. To see this, keep a largest prefix type class, paying at most a factor \(h+1\) in average-error lower bounds, and apply the prefix converse along any subsequence whose types converge. All the \(S_P(t)\) are at most \(a-t\). The finite partition converse now gives the same-branch liminf upper bound: for \(s<R<t\) set \(\lambda=(t-R)/(t-s)\), let \(m_j\) attain \(E_-(W,s)\), and set \(n_j=\lceil m_j/\lambda\rceil\), \(h_j=n_j-m_j\), and \(L_j=\lceil2^{m_js}\rceil-1\). Apply the partition inequality to an optimal full code at each \(n_j\). This proves \(E_-(W,R)\le \lambda E_-(W,s)+(1-\lambda)(a-t)\) and hence the stated excess bound. Below \(s\) use the distance comparison, and at or above \(t\) the sphere-packing converse.

For output-symmetric \(W_0\) the uniform input optimizes \(E_0\) for every \(\rho>0\) by symmetry and convexity of the minimized power sum. Its function \(A_{W_0}\) is strictly concave. For fixed positive input weights the second derivative of the log power sum is an average of the second derivatives of the log-sum-exp perspectives at each output plus a variance term. At an output where the two row entries differ the perspective second derivative is strictly positive, giving \(A_{W_0}''(\rho)<0\). Near \(\rho=1\), the optimal input remains unique, interior and smooth in \(\rho\) and the channel entries by the implicit function theorem. The uniform strictly negative second-derivative bound in a small \(\rho\)-interval persists in a neighborhood of \(W_0\). On a compact \(\rho\)-interval away from 1 the strict tangent gap persists by continuity. For large \(\rho\), the Gallager function is bounded above uniformly over nearby channels: if all entries are at least \(\tau>0\), then \(A_W(\rho)\le-\log_2(|\mathcal Y|\tau)\). The slope \(t\) stays positive near \(W_0\), so the supporting-line condition persists on this last range as well.

### 3. Fixed and growing message counts at rate zero

For two specific words, write \(d\) for their relative Hamming distance and \(v\) for their difference in relative weights. Their normalized Chernoff information is
\[
 B(d,v)=\max_{0\le u\le1}\left\{\tfrac12(d+v)f(u)+\tfrac12(d-v)f(1-u)\right\}.
\]
It is even and convex in \(v\) on \([-d,d]\), with \(B(d,0)=bd\) and \(B(d,d)=cd\). Thus \(B(d,v)\le bd+(c-b)|v|\). Concavity of \(f\), \(f(0)=f(1)=0\), and the strict interior maximum give \(b\le c<2b\). The overlap of a pair of product laws of length \(n\) is at most \(2^{-nB(d,v)}\) and at least \(2^{-nB(d,v)-O_W(\sqrt n)}\), uniformly in the words. The upper bound is Chernoff's inequality. For the lower bound tilt at a minimizing parameter of \(\sum P^{1-u}Q^u\); for distinct product laws this parameter is interior, so the tilted log-likelihood ratio has zero mean and variance \(O_W(n)\). Chebyshev on the tilted law and comparison to the pointwise minimum give the lower bound. Identical laws have overlap one. The optimum average error of a fixed code is bounded below by its maximum pair overlap divided by \(M\), and above by the sum of pair overlaps divided by \(M\), by ordering the likelihoods at each output. Therefore for fixed \(M\) its exponent is the minimum pair Chernoff quantity up to \(o(1)\) uniformly in the code.

For three words, let \(s_i\) be the fraction of columns in which word \(i\) is the singleton bit, and \(r_i\) the singleton-one fraction minus the singleton-zero fraction for that word. Then \(\sum_i s_i\le1\), and the pair distances and relative weight differences are \(s_i+s_j\) and \(r_i-r_j\), respectively. Order them by \(r_1\le r_2\le r_3\). In the linear upper bounds for the pairs one may replace \(r_1\) by \(-s_1\) and \(r_3\) by \(s_3\), increasing all absolute differences. The average upper bound for adjacent pairs is at most \(c(1-s_2)/2+b s_2\), and the outer pair upper bound is at most \(c(1-s_2)\). The maximum over \(s_2\in[0,1]\) of the smaller of these two quantities is \(2bc/(2b+c)\), since the first is increasing and the second decreasing. To attain it use columns \((0,1,1),(1,0,1),(0,0,1)\) in proportions \(c/(2b+c),c/(2b+c),(2b-c)/(2b+c)\), respectively. The first two words differ in equal orientations, and each differs from the third in just one orientation. Their three \(B\) values therefore equal the bound, with rounding giving the same limit. Maximal error differs in the optimized value from average error by at most a factor three.

For any fixed \(M\ge2\), let \(\theta\) range over the simplex of the \(2^M\) binary column patterns. The exact exponent is \(\max_\theta\min_{i<j}B(d_{ij}(\theta),v_{ij}(\theta))\), with the pair quantities determined linearly by the column frequencies. This follows from the uniform pair estimates and approximation of the simplex by integer column counts for every large \(n\). The optimization is computable for computable positive channel entries: \(f\) and its derivative have uniform bounds from the finite single-letter likelihood ratios, so grids on the Chernoff parameter and simplex give upper and lower enclosures with an explicit discretization error. This is a claim about approximation of the exponent, not deciding whether an arbitrary real equals it exactly.

For \(M_n\to\infty\) and \(\log_2 M_n=o(n)\), divide the weights into \(\lceil\sqrt {M_n}\rceil\) bins of equal relative width. One bin contains a number \(\ell_n\to\infty\) of codewords. The binary Plotkin average bounds its minimum relative distance by \(\ell_n/(2(\ell_n-1))\), and the selected pair has relative weight difference \(o(1)\). The uniform overlap bound and \(M_n=2^{o(n)}\) give exponent at most \(b/2+o(1)\). Conversely, random independent uniform words have all pair distances at least \(n(1/2-o(1))\) with positive probability by a binomial tail bound and the union bound over pairs. The upper overlap estimate with tilt \(1/2\) and the union bound then give exponent at least \(b/2-o(1)\). The right limit at positive rates equals \(b/2\) by the Bhattacharyya–distance bounds and the convergence of the Plotkin and Gilbert–Varshamov bounds to \(1/2\) as \(R\downarrow0\). Substituting \(R=0\) directly into the frozen definition would give one message, zero error and an unbounded set of real exponents before taking the supremum. Neither the fixed-three-message case nor the growing-message right limit uses that convention.

## Verification

The analytic arguments preserve exact message counts in the frozen statement. Intermediate expurgations and type selections lose only polynomial factors, and the ceiling in the suffix message count is retained. Claim 1 concerns the limsup and Claim 2 the conditional liminf. The following code passed 4,242 exact rational checks of the auxiliary three-message bound, checked the attaining frequencies for the same test parameters, and certified one asymmetric witness.

~~~python
from fractions import Fraction as Q

checks = 0
for b in range(1, 7):
    for j in range(7):
        c = b * (1 + Q(j, 7))
        t = c / (2*b + c)
        optimum = 2*b*t
        assert optimum == c*(1-t)
        assert 2*t - 1 <= 0
        for k in range(101):
            s = Q(k, 100)
            assert min(c*(1-s)/2 + b*s, c*(1-s)) <= optimum
            checks += 1
assert Q(3, 13) + Q(48, 65) == Q(63, 65)
assert Q(39, 25)**15 * Q(13, 15)**48 != 1
print(checks, "exact linear converse checks and one asymmetric witness")
~~~

The witness rows are \((9/25,16/25)\) and \((25/169,144/169)\). The final rational comparison gives \(f'(1/2)\ne0\), so \(c>b\) for this positive channel, while \(c=b\) for the BSC with the same coefficient \(63/65\).

## Dead ends

The constant-composition proof of Claim 1 uses the freedom to choose suffix lengths after finding a limiting optimizing type on a subsequence attaining the limsup. For the liminf, the subsequence attaining the suffix exponent and the low-rate split must be chosen compatibly. A type-dependent high endpoint can vary with that subsequence, so it gives no general same-branch liminf bound by itself. Claim 2 uses a common anchor to avoid that problem. I did not establish that the supporting line exists for every binary-input DMC. The positive-rate problem also retains the asymptotic binary distance obstruction from the BSC special case.

## References and novelty check

- Earlier attempts read: [Bhattacharyya comparison](2026-12-02-codex-cat-reliability.md), [equal-composition cycles](2026-12-02-codex-open-entropy.md), [Hamming-energy reduction](2026-12-02-codex-solve-wave2.md), and [sampled pair-sum comparison](2026-12-03-codex-scheduled.md). The [BSC liminf straight-line attempt](../bsc-reliability-function/2026-12-03-codex-attack-bsc.md) proves the corresponding BSC equivalence. The new step at positive rates is a limiting-type-dependent prefix anchor for arbitrary binary rows and an open asymmetric class for the same-branch liminf result.
- C. E. Shannon, R. G. Gallager, and E. R. Berlekamp, “Lower bounds to error probability for coding on discrete memoryless channels,” parts I and II, 1967. [Part II full text, especially Theorem 6](https://abcdocz.com/doc/326008/). I also checked [Gallager's book and paper bibliography](https://web.mit.edu/gallager/www/pages/pubs.html), [Dalai–Polyanskiy's typewriter counterexample](https://arxiv.org/abs/1702.07703), and [Somekh-Baruch's DMC converse](https://arxiv.org/abs/2209.00968). The original straight-line and distance implications for the BSC are classical.
- I searched for “fixed number messages three asymmetric Chernoff exponent no feedback,” “Gilbert–Varshamov bound binary-input asymmetric reliability straight line,” and “optimized Gallager E0 not concave binary input.” The finite-hypothesis testing reduction is classical. I did not find the three-message formula or this positive-rate arbitrary-binary type anchor in the sources checked. The published [Csiszár–Körner treatment](https://doi.org/10.1017/CBO9780511921889) distinguishes fixed-composition and optimized sphere packing, and [Zhong–Alajaji–Campbell](https://mast.queensu.ca/~communications/TR/TR05-jsc-exp.pdf) discuss nonconcavity of the optimized \(E_0\) with a larger input alphabet.
- The November 2026 [Moeini–Dalai–Guillén i Fàbregas revision](https://arxiv.org/abs/2603.01736v3) is about universality rather than channelwise tightness. [Burnashev's 2026 preprint](https://arxiv.org/abs/2605.19991) concerns a random BSC ensemble. I checked the model in [Boche et al.'s computability paper](https://www.mdpi.com/1999-4893/18/6/361), whose unrestricted DMC computability results do not settle the positive-rate conjecture in the strictly positive binary subclass.
