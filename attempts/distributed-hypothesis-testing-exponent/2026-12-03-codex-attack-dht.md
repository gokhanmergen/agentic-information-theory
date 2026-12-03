---
problem: distributed-hypothesis-testing-exponent
date: 2026-12-03
attempter: codex-attack-dht
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The first rate at which Han's projection objective reaches the centralized Stein exponent is determined by the equivalence classes of the row likelihood ratios. This works on arbitrary positive finite alphabets. In the binary problem the Wen–Gohari–Wigger formulas then identify the first operational rate attaining the centralized exponent. In all their unequal-odds regimes the gap immediately below this rate is asymptotic to an explicit constant times the rate deficit divided by its logarithm.

## Approach

I checked the two binary regimes left open by the earlier converse audit, following the posterior projection argument and the independent auxiliary receiver construction. For further progress, I asked when the original null law itself minimizes Han's coupling divergence. A two-by-two feasible direction detects every failure of additive separability of the row likelihood ratios. For binary inputs near full revelation, only one minority posterior per endpoint matters to first order. Its divergence loss is linear in its error mass while its rate saving has the entropy factor \(\log(1/\text{error mass})\).

## Claims

1. **[proved]** For positive finite laws \(P,Q\), partition the encoder alphabet by declaring \(x\sim x'\) when the difference of the two row vectors \(\log_2(P_{Y|x}/Q_{Y|x})\) and \(\log_2(P_{Y|x'}/Q_{Y|x'})\) is constant over \(y\). Let \(Z\) be the class of \(X\) under \(P\), and \(D=D(P_{XY}\|Q_{XY})\). A finite Han coding auxiliary \(U\) reaches \(E_0(U)=D\) exactly when \(H(Z\mid U)=0\). The infimal rates reaching \(D\) for the Han objectives under \(I(U;X)\) and \(I(U;X\mid Y)\) constraints are \(H(Z)\) and \(H(Z\mid Y)\), respectively. The operational critical rate is between these thresholds, using the universal conditional-rate Han upper bound of Wen–Gohari–Wigger.
2. **[proved]** Given the rate-exponent formulas of Wen–Gohari–Wigger, Theorem 4.1, let \(\ell_P,\ell_Q\) be the binary log odds ratios and \(R_c\) the infimum of positive rates at which \(E^*=D\). If \(\ell_P=\ell_Q\), \(R_c=0\). Otherwise
   \[
      R_c=\begin{cases}
         H_P(X\mid Y)+D-\Delta,& \ell_Q\text{ between }0\text{ and }\ell_P,\\
         H_P(X\mid Y),&\ell_P\text{ between }0\text{ and }\ell_Q,\\
         H_P(X),&\ell_P\ell_Q<0,
      \end{cases}
   \]
   where \(\Delta=\min_{A_X=P_X,A_Y=P_Y}D(A\|Q)\).
3. **[proved]** Under the same binary rate-exponent formulas and \(\ell_P\ne\ell_Q\), let \(P_i,Q_i\) denote the two output rows of \(P_{Y|X},Q_{Y|X}\). Let \(\widehat Q_{j|i}\) be the probability vector proportional to \(Q_j(y)P_i(y)/Q_i(y)\). Set
   \[
     a_*=\min\{D(P_1\|\widehat Q_{1|0}),D(P_0\|\widehat Q_{0|1})\}>0.
   \]
   Then the limit from below is
   \[
    \lim_{\delta\downarrow0}
    \frac{\log_2(1/\delta)}{\delta}
            [D-E^*(R_c-\delta,P,Q)]=a_* .
   \]
   The posterior calculations for the relevant Han objectives are unconditional. In testing against independence the operational consequence also follows from Ahlswede–Csiszár, with \(a_*=\min\{D(P_1\|P_0),D(P_0\|P_1)\}\).

## Details

### 1. The likelihood-ratio class

For any posterior input distribution \(r\), let \(r_Y=\sum_x r_xP_x\) and
\[
 f(r)=\min_{\pi_X=r,\ \pi_Y=r_Y}D(\pi\|r Q_{Y|X}),\qquad
 L(r)=\sum_x r_x D(P_x\|Q_x)-f(r).
\]
The null coupling \(rP_{Y|X}\) is feasible, so \(L\ge0\). The Han constraints fix the two pair marginals \((U,X)\) and \((U,Y)\), so
\[
 D-E_0(U)=\mathbb E_U L(P_{X\mid U}).
\]
If the active rows of the log likelihood ratio differ only by constants, this array is additive in \(x,y\) on those rows. The chain rule for the log ratio then gives
\[
 D(\pi\|rQ_{Y|X})=D(\pi\|rP_{Y|X})+
                         D(rP_{Y|X}\|rQ_{Y|X})
\]
for every coupling with the prescribed marginals. Conversely, if two active rows have a nonconstant difference, there is a pair of columns with nonzero alternating sum of the log likelihood ratio. Perturb the null coupling in the corresponding \(2\times2\) block by signed mass with zero row and column sums. Every active cell of the null coupling is positive, so both small perturbation signs are feasible. The derivative of divergence in one sign is strictly negative. Thus \(L(r)=0\) exactly when the active rows are in one class. This proves the equality criterion.

The two rates follow by data processing for \(Z\) determined by \(U\), with equality at \(U=Z\). There is no loss from optimizing over unbounded finite auxiliaries: posterior laws and their required finitely many continuous moments have compact convex hulls in finite-dimensional Euclidean space and each point has a finite Carathéodory representation. For continuity of \(f\), the entropy form of the objective on each coupling is \(-H(\pi)+H(r)-\sum_{xy}\pi_{xy}\log_2 Q_x(y)\). If \(r_n\to r\), couple old and new \(X\) and old and new desired \(Y\) maximally, applying the two conditional couplings separately to any feasible \(\pi\). This gives feasible \(\pi_n\) with total variation change bounded by the sum of marginal changes, proving upper semicontinuity of the minimum. Compactness proves lower semicontinuity. The operational lower bound on critical rate follows by the conditional-rate Han converse (Wen–Gohari–Wigger Theorem 2.2), and the upper bound by Han achievability with \(Z\) and arbitrarily small rate slack.

For binary \(X,Y\), unequal log odds make the two rows distinct classes, so equality in the Han term forces full revelation. In WGW case (i) the second term at such an auxiliary is \(R-H_P(X\mid Y)+\Delta\), giving the first threshold. In cases (ii) and (iii) the rates for full revelation are \(H_P(X\mid Y)\) and \(H_P(X)\) respectively. Compactness prevents equality if the required auxiliary does not exist. If the odds coincide, there is only one class and the constant auxiliary already gives \(D=\Delta\). In case (i) the alternative's information projection \(Q^\circ\) onto the two null marginals has the original alternative odds ratio and lies between \(P\) and its independent coupling, by monotonicity of the odds ratio on the interval of binary couplings. The Pythagorean identity gives \(D-\Delta=D(P\|Q^\circ)\le I_P(X;Y)\) by convexity in the second argument. Thus that threshold also lies in the general interval from Claim 1.

### 2. Expansion of the posterior loss

Write \(r=\Pr(X=1\mid U=u)\). Near \(r=0\) a coupling at this prior with second row \(V\) has first row \(P_0+\frac{r}{1-r}(P_1-V)\). For small \(r>0\), every probability vector \(V\) is feasible this way because \(P_0\) is strictly positive. Uniformly over these \(V\), differentiability of the first-row divergence in a compact positive neighborhood of \(P_0\) gives
\[
\begin{split}
 &D\bigl(\pi\|(1-r,r)Q_{Y|X}\bigr)\\
 &\quad=D(P_0\|Q_0)
    +r\bigl[-D(P_0\|Q_0)
      +\langle P_1-V,\log_2(P_0/Q_0)\rangle+D(V\|Q_1)\bigr]
    +O(r^2).
\end{split}
\]
When \(\pi=rP_{Y|X}\), \(V=P_1\). For the minimizing coupling the expression in brackets differs from \(D(V\|\widehat Q_{1|0})\) by a constant in \(V\), so the first-order minimizer is exactly that tilted row. The uniform remainder can be taken outside the minimization. Then
\[
 L(r)=r D(P_1\|\widehat Q_{1|0})+O(r^2),\qquad
 L(1-r)=r D(P_0\|\widehat Q_{0|1})+O(r^2).
\]
Both coefficients are strictly positive if the odds differ, by the criterion that the normalized tilted row coincide with the actual null row. Also, \(L(r)>0\) for \(0<r<1\).

### 3. Optimizing the rate saving

The two uncertainty functions needed below are \(k(r)=h_2(r)\) and \(k(r)=H_{rP_{Y|X}}(X\mid Y)\). In either case \(0\le k(r)\le h_2(r)\), and at both endpoints \(k(r)=u\log_2(1/u)+O(u)\) where \(u=\min(r,1-r)\). For the conditional version, the mutual information \(I(X;Y)\) is \(O(u)\) by the entropy formula and strict positivity of the output rows.

Let \(p=P_X(1)\). Among posterior distributions with mean \(p\) and \(\mathbb E k(r)\ge\eta\), the smallest possible \(\mathbb E L(r)\) is
\[
 (a_*+o(1))\,\frac{\eta}{\log_2(1/\eta)}\qquad(\eta\downarrow0).
 \tag{1}
\]
The same estimate holds with equality required in the uncertainty constraint. To get the upper bound, suppose the first endpoint has smaller coefficient. Put mass \((1-p)/(1-r)\) at \(r>0\) near zero and mass \((p-r)/(1-r)\) at \(1\). This is a valid posterior distribution with the correct prior. Its uncertainty is continuous in \(r\), is zero at zero, and has leading term \((1-p)r\log_2(1/r)\). For each sufficiently small \(\eta>0\), a choice \(r\to0\) has uncertainty exactly \(\eta\), by the intermediate value theorem. Its loss is asymptotic to \((1-p)a_*r\), giving the desired upper bound. Interchange endpoints if the other coefficient is smaller.

For the lower bound, choose endpoint neighborhoods so that \(L(r)\ge(a_*-\epsilon)u\) there, for any fixed \(0<\epsilon<a_*\). Off those neighborhoods \(L\) is bounded below by a positive constant. For any posterior distribution with small mean loss \(v\), split the expected uncertainty into these two parts. On the neighborhoods use \(k\le h_2(u)\), Jensen applied with \(u\) set to zero on the complement, and monotonicity of \(h_2\) near zero. Off the neighborhoods the probability and thus its uncertainty contribution are \(O_\epsilon(v)\). Hence
\[
 \mathbb E k(r)\le h_2\bigl(v/(a_*-\epsilon)\bigr)+O_\epsilon(v).
\]
If \(\mathbb E k\ge\eta\), this forces \(\liminf v\log_2(1/\eta)/\eta\ge a_*-\epsilon\). For example if \(v\le(a_*-\epsilon-\gamma)\eta/\log_2(1/\eta)\) along a sequence and some \(\gamma>0\), the right side of the last bound is at most \((1-\gamma/(a_*-\epsilon)+o(1))\eta\), a contradiction. Losses bounded below along a sequence already satisfy the liminf bound. Let \(\epsilon\downarrow0\) to prove (1).

At \(R=R_c-\delta\), cases (ii) and (iii) optimize the corresponding Han objective with \(\mathbb E k\ge\delta\), so (1) applies. For case (i), the loss is the infimum of \(\max\{\mathbb E L,\delta-\mathbb E k\}\), over posteriors satisfying the coding constraint. The equality-case construction in (1) with \(\mathbb E k=\delta\) is feasible since \(R_c\ge H_P(X\mid Y)\). It gives the matching upper bound on the loss. For the lower bound fix \(0<\zeta<1\). Uncertainty less than \((1-\zeta)\delta\) incurs loss at least \(\zeta\delta\). All other posteriors incur the lower bound from (1) with \(\eta=(1-\zeta)\delta\). Then let \(\zeta\downarrow0\).

### 4. Checks of the binary converse source

For case (ii), I re-derived the marginal-projection normalization and interpolation for binary auxiliaries in Lemma B.2(ii). Preserving the two source marginals shifts both divergence projections by the same constant. Binary fixed-marginal \(VY\) tables are an interval and their mutual information is strictly monotone away from the independent table on each side. Thus any comparison satisfying the SHA information constraint interpolates with the normalized alternative to the Han table, with no divergence increase. The posterior weight polytope at a fixed prior has extreme points with at most two active posteriors; taking the supported face of its rate-cost hull needs at most two such binary channels. The conditional-rate upper bound is attained on that boundary, by increasing rate through tagged time-sharing with full revelation, as in Proposition 2.5. These verify the steps that make the interpolation sufficient for the entire case.

For case (iii), I checked the difference-of-divergences telescoping and the independent-null auxiliary receiver step. The hybrid context containing the encoder message, past outputs and future auxiliary observations is conditionally independent of the current channel outputs given its input under both hypotheses. For the intermediate auxiliary \(U\), retaining past inputs instead of past outputs gives \(V-U-X\). The two telescoping bounds merge by convexity of the marginal-coupling minima and conditional product coupling given the receiver. The binary factorization in Appendix B.1.3 uses the two roots of \(h(q)=(b+dq)(1-b-dq)-cdq(1-q)\), with \(c<0<d\) denoting the null and alternative output slopes there. At \(q=0,1\) the \(cd\) term vanishes and \(h>0\); at \(-b/d,(1-b)/d\) it is negative. Thus the two roots give strictly positive factor channels. Bayes' rule yields a receiver posterior affine in \(y-cx\), so its expectation is fixed by the input and induced output marginals alone, exactly the condition for the additional receiver marginal to leave the Han minimum unchanged. This checks the two-telescope application in the binary case. I found no mathematical gap in these steps. The attempt still cites the preprint rate formulas and supplies neither a full independent operational proof from first principles nor a Lean formalization.

## Verification

I checked the endpoint Taylor expansions uniformly over comparison rows, the sign of the Pythagorean divergence difference, the rate slack for the bottleneck term, and the horizontal saturation thresholds when odds coincide. The prior attempts audited case (i), the precise scope of the frozen statement, and the local refinements theorem. The new asymptotic is a mathematical consequence of the indicated rate curves. The testing-against-independence specialization uses the published Ahlswede–Csiszár result. No finite experiment or kernel certificate is used.

## Dead ends

When the row likelihood differences are not additive, the centralized exponent cannot be reached by using a Han auxiliary that mixes two distinct classes. This does not identify the smallest operational rate on arbitrary finite alphabets, since the conditional-rate Han converse and the standard Han achievable rate can differ. Also, the expansion near the centralized endpoint does not determine the curve at intermediate rates outside the known regimes.

## References

- Earlier attempts [binary theorem survey](2026-11-28-claude-opus-5-5-binary-claim-survey.md), [converse scope audit](2026-11-28-claude-opus-5-5-second-opinion.md), and [local refinements](2026-12-02-codex-open-network.md).
- Z. Wen, A. Gohari, and M. Wigger, “Exact rate–exponent tradeoff for new classes of distributed hypothesis testing problems,” version 3, Oct. 2026. The formulas used here are Theorem 4.1, and the posterior representation is Appendix B. [Author text](https://arxiv.org/html/2608.23465v3)
- R. Ahlswede and I. Csiszár, “Hypothesis testing with communication constraints,” *IEEE Trans. Inf. Theory*, vol. 32, no. 4, pp. 533–542, 1986.
- T. S. Han, “Hypothesis testing with multiterminal data compression,” *IEEE Trans. Inf. Theory*, vol. 33, no. 6, pp. 759–772, 1987.

I searched for “distributed hypothesis testing centralized Stein exponent critical communication rate,” “binary hypothesis testing near saturation entropy rate,” and “information bottleneck near full information entropy constraint asymptotic.” The WGW paper gives the binary curves and the saturation sufficiency for case (ii). I found no statement in the cited sources of the full likelihood-class criterion or the coefficient of the near-saturation deficit derived here.
