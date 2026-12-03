---
problem: intrinsic-vs-secret-key-gap
date: 2026-12-03
attempter: codex-attack-intrinsic-gap
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The full Pauwels–Gisin–Renner erasure family has strict separation between key rate and intrinsic information exactly when Eve's latent reveal probability lies between zero and the intrinsic-information zero threshold. This includes positive key rates below the less-noisy transition. More generally a median of Eve's posterior determines when intrinsic information vanishes in a binary latent model, and varying reliabilities give a quantitative strict gap in a class of symmetric channels. Separately, no Cartesian product filters can establish positive key rate beyond the known positivity range of the historical Renner–Wolf candidate.

## Approach

I first tried to decide whether the historical Renner–Wolf candidate gives a positive rate at or above the one-copy transition. The one-letter inequality can be checked on all pairs of overlapping rectangles at the boundary. Tensorization then eliminates any product of those tests. I also compared the exact positivity transition from the [recent secret-key attempt](../secret-key-capacity-public-discussion/2026-12-03-codex-attack-public-discussion.md) with the condition for intrinsic information to vanish. These differ because intrinsic information uses stochastic degradations of Eve, while the key upper bound also uses channels dominated in the less-noisy order.

## Claims

1. **[proved]** In the flip-symmetric latent-sign model
   \[
     \Pr(X=i,Y=j\mid L=l)=(1+i m l+j b l+ij c)/4
   \]
   with \(L\) fair, \(0<m,b,c<1\), and \(0<x_*=c/(mb)\le1\), assume \(Z\) is a finite output of a channel from \(L\). Write \(T=\mathbb E[L\mid Z]\), \(\tau=\sqrt{x_*}\), and let \(v\) be any median of \(T\). Then \(I(X;Y\downarrow Z)=0\) if and only if \(\mathbb E|T-v|\ge\tau\). When \(T\) has a symmetric law, the criterion is \(\mathbb E|T|\ge\tau\).
2. **[proved]** If \(T\) is symmetric, \(0<s=\mathbb E T^2<x_*\), and \(T^2\) is nonconstant, a sufficient condition for \(0<S(X;Y\|Z)<I(X;Y\downarrow Z)\) is
   \[
    \frac{1+c}{2}\left(\frac{m+b}{1+c}\right)^4\ge m^4+b^4.
   \]
   With a strict inequality, equations (2)–(3) below quantify the gap by \(\operatorname{Var}(T^2)\).
3. **[proved]** For the full Pauwels–Gisin–Renner erasure family (Appendix G, \(0<t<1/2\)), put \(d=t^2+(1-t)^2\), \(q=1-\epsilon\) for Eve's reveal probability and \(\tau=\sqrt{2d-1}/d\). Equality \(S=I(X;Y\downarrow Z)\) holds at \(q=0\) and for \(q\ge\tau\). The gap is strict for all \(0<q<\tau\). In that strict range the key rate is positive exactly when \(q<\tau^2\).
4. **[proved]** In the historical Renner–Wolf family with cross-cell weight \(a\) in Pauwels–Gisin–Renner Appendix H, the Gohari–Günlü–Kramer order-\(1/2\) positivity test cannot pass for \(a\ge1/(4\sqrt2)\) if all four filter sets are Cartesian products over individual source uses. This includes all singleton filters and also allows arbitrary overlapping one-letter factors when the overall sets are disjoint. The positive-rate conclusion for \(a<1/(4\sqrt2)\) is in Appendix H.

## Details

### 1. Intrinsic zero as an exact median criterion

Every stochastic degradation of \(Z\) to \(J\) gives \(R=\mathbb E[L\mid J]=\mathbb E[T\mid J]\). In the displayed model the two conditional means become \(mR,bR\), and the product mean remains \(c\). Hence \(X\) and \(Y\) are conditionally independent exactly when \(R^2=x_*\) almost surely. The finite-alphabet intrinsic-information infimum is attained with output size at most \(|\mathcal Z|\) by Christandl–Renner–Wolf, so zero intrinsic information is equivalent to such a degradation. Since \(\mathbb E T=0\), the two signs of \(R\) must be equally likely. We can therefore merge the outputs with the same sign of \(R\) and require a fair sign \(U\) generated from \(Z\) with \(\mathbb E[LU]=\tau\).

For any such fair \(U\), its correlation is \(\mathbb E[TU]=\mathbb E[(T-v)U]\le\mathbb E|T-v|\). Equality is attained by choosing \(U=\operatorname{sgn}(T-v)\) away from \(T=v\), randomizing on ties to make \(U\) fair. The median property ensures that this tie choice is possible, even when some mass vanishes. Any smaller nonnegative correlation is attained by an additional independent random sign flip. For fair \(U\) this correlation determines \(\mathbb E[L\mid U]=U\,\mathbb E[LU]\), proving Claim 1. Symmetry permits median \(v=0\).

For a useful quantitative form with symmetric \(T\), conditional Pinsker gives for every \(J\)
\[
  I(X;Y\mid J)\ge \frac{(mb)^2}{2\ln 2}\,
                    \mathbb E (x_*-R^2)^2 .
  \tag{1}
\]
At each posterior, the true conditionally joint law differs from its product in each cell by a signed \((c-mbR^2)/4\), so its total variation is \(|c-mbR^2|/2\). Also \(\mathbb E|R|\le\mathbb E|T|\). Since \(|x_*-R^2|\ge \tau(\tau-|R|)\) and by Cauchy–Schwarz, the right side of (1) is at least \((mb)^2x_*(\tau-\mathbb E|T|)_+^2/(2\ln2)\).

### 2. A strict gap with positive key

For a latent posterior with mean \(u\), the conditional mutual information of \(X,Y\) is a function \(F(u^2)\), since changing the sign of \(u\) simultaneously flips both outputs. Put \(q_\pm=(1\pm c)/2\), \(\alpha_+=(m+b)/(1+c)\), and \(\alpha_-=(m-b)/(1-c)\). Nonnegative cell probabilities imply \(|\alpha_\pm|\le1\). Conditional on \(XY=\pm1\), the mean of \(X\) is \(\alpha_\pm u\). With \(H(z)=h_2((1+z)/2)\) one obtains
\[
 F(x)= H(m\sqrt x)+H(b\sqrt x)-h_2(q_+)
       -q_+H(\alpha_+\sqrt x)-q_-H(\alpha_-\sqrt x).
\]
The coefficient of \(x^j\), \(j\ge1\), is
\[
 \frac{q_+\alpha_+^{2j}+q_-\alpha_-^{2j}-m^{2j}-b^{2j}}
           {(2j)(2j-1)\ln 2}.
\]
This follows from the entropy power series on \([0,1)\), with boundary values by continuity. The fourth-power hypothesis implies \(\alpha_+>\max(m,b)>0\), since \(q_+<1\). Multiplying the hypothesis by \(\alpha_+^{2j-4}\) shows that every coefficient for \(j\ge2\) is nonnegative, with strict positivity for \(j\ge3\). In particular \(F\) is strictly convex and decreasing on \([0,x_*]\), since its unique zero is \(x_*\).

Suppose \(0<s<x_*\). By the posterior second-moment converse and parity achievability in the [secret-key attempt](../secret-key-capacity-public-discussion/2026-12-03-codex-attack-public-discussion.md), \(0<S\le F(s)\). For any Eve degradation, \(\mathbb E R^2\le s\), so \(I(X;Y\mid J)=\mathbb E F(R^2)\ge F(\mathbb E R^2)\ge F(s)\). Equality needs \(\mathbb E R^2=s\) and \(R^2\) constant, by strict decrease and strict convexity. Equality of second moments forces \(T=R\) almost surely by the conditional expectation identity. The assumed nonconstant \(T^2\) contradicts this equality. Since the intrinsic optimum is attained, \(I(X;Y\downarrow Z)>F(s)\).

With a strict fourth-power inequality one can take
\[
 \kappa=(q_+\alpha_+^4-m^4-b^4)/(6\ln2)>0,\qquad
 \beta=-F'(s)>0.
 \tag{2}
\]
The power series shows \(F''\ge\kappa\) on \((0,1)\), so the corresponding strongly convex supporting parabola applies at \(s\) and, by continuity, throughout \([0,1]\). For any Eve degradation put \(\Delta=s-\mathbb E R^2\), \(D=\mathbb E(R^2-s)^2\). Then \(\mathbb E F(R^2)-F(s)\ge\beta\Delta+\kappa D/2\). The \(L^2\) triangle inequality gives \(\sqrt{\operatorname{Var}(T^2)}\le 2\sqrt{\Delta}+\sqrt D\), because \(|T^2-R^2|\le2|T-R|\) and \(\mathbb E(T-R)^2=\Delta\). A weighted Cauchy–Schwarz inequality yields the explicit gap
\[
 I(X;Y\downarrow Z)-S(X;Y\|Z)
 \ge \frac{\operatorname{Var}(T^2)}{4/\beta+2/\kappa}.
 \tag{3}
\]

### 3. Full erasure comparison

For the erasure family \(m=b=d\), \(c=2d-1\), and \(T\) takes \(0,\pm 1\), with \(\mathbb E|T|=\mathbb E T^2=q\). Thus \(I(X;Y\downarrow Z)=0\) exactly when \(q\ge\tau\). It equals \(S=I(X;Y)\) at \(q=0\), when \(Z\) is independent. For \(\tau^2\le q<\tau\), the known less-noisy zero-capacity argument gives a strict gap. It remains to prove a strict gap for \(0<q<\tau^2\). Claim 2 already covers \(d\le2^{-1/3}\), but an erasure-specific comparison covers the entire parameter range.

For completeness, the squared-posterior cost \(F\) need not be convex near zero at large \(d\). However, one can compare every degraded channel with the original erasure channel by a separate less-noisy comparison tailored to its own reliabilities. Here is an alternative direct argument using the convex envelope from [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md). Write \(f(r)=F(r^2)\). That attempt gives the intrinsic value as the lower convex envelope of \(f\) on \([0,\tau]\) at \(q\), attained by a mixture of posterior magnitudes in \([0,\tau]\). For an optimal degradation \(J\), let \(V=|\mathbb E[L\mid J]|\). Then \(\mathbb E V\le q\) and \(0\le V\le\tau<1\), so \(\mathbb E V^2\le\tau q<q\).

By symmetrizing \(J\) with a fair flag that interchanges output signs, its channel and its marginal posterior may be taken symmetric without changing the intrinsic value. Such a symmetric channel is equivalent to rolling a finite reliability variable \(V\) independent of \(L\), then observing a binary symmetric channel of reliability \(V\) with its flag. This follows from the posterior formula \(\Pr(z\mid L=l)=\Pr(z)(1+l\,\mathbb E[L\mid z])\) by grouping positive and negative paired reliabilities; a residual refinement independent of \(L\) contributes no conditional information. The erasure channel with reveal probability \(q\) dominates that flagged channel with a strict uniform margin in the negative entropy curvature. Indeed
\[
 \frac{q}{1-u^2}-\mathbb E\frac{V^2}{1-u^2 V^2}
 \ \ge \ \frac{q-\mathbb E V^2}{1-u^2}\ \ge\ q-\mathbb E V^2>0
 \qquad (-1<u<1).
\]
For any sufficiently small \(\eta>0\) it still dominates the channel obtained by increasing every reliability to \(V+\eta\). One can use the bound \(\mathbb E(V+\eta)^2<q\), since \(V\le\tau<1\). To decrease the intrinsic cost, instead increase only magnitudes \(V<\tau\), sending \(V\) to \(\min(\tau,V+\eta)\). There is positive mass below \(\tau\) since \(\mathbb E V\le q<\tau\). The function \(f\) is strictly decreasing on \([0,\tau]\) for every \(d\) in the family. Indeed
\[
 (\ln2) f'(r)=d[\operatorname{atanh}(r)-2\operatorname{atanh}(dr)]<0
 \qquad (0<r<\tau),
\]
since \(\tanh(2\operatorname{atanh}(dr))=2dr/(1+d^2r^2)>r\) on that interval. Thus the improved Eve channel remains less-noisy dominated by the original Eve but gives a strictly smaller residual conditional mutual information than the intrinsic optimum. The key rate is bounded by this smaller quantity, proving Claim 3 even when \(F\) lacks global convexity.

### 4. Historical Renner–Wolf product filters

Work with the unnormalized one-letter weights \(1/8\) on all lower-group cells \((x,y)\in\{0,1\}^2\), \(1/4\) on \((2,2),(3,3)\), and \(a\) on cross cells between the two groups \(\{0,1\}\) and \(\{2,3\}\). The lower group has Eve label \(x\mathbin{\mathrm{xor}}y\), the two upper diagonal cells labels \(0,1\) respectively, and each cross cell has its own distinct Eve label. All omitted cells have zero mass. This is Appendix H of Pauwels–Gisin–Renner.

For nonempty one-letter subsets \(A,A',B,B'\) with no disjointness requirement, let \(u_z,w_z\) be the unnormalized masses in the two matched rectangles with Eve label \(z\). Let \(U,V\) be the total masses in the two crossed rectangles. The Gohari–Günlü–Kramer test passes exactly when \(\sum_z\sqrt{u_z w_z}>\sqrt{UV}\) for the disjoint filters used in its theorem. At \(a=1/(4\sqrt2)\), multiply every weight by eight. The shared Eve labels now have rational integer weights and the unique cross labels have weight \(\sqrt2\). The included [rational certificate](code/rw-product-certificate.py) evaluates squared matched and crossed expressions in the basis \(1,\sqrt2,\sqrt3,\sqrt6\). It checks all \(15^4=50{,}625\) subset choices with exact field arithmetic, giving 49,378 strict inequalities in the nonpassing direction and 1,247 equalities. Positive differences are certified by enclosing the basis square roots between adjacent integer multiples of \(10^{-12}\). The four basis coefficients vanish in the equality cases. Empty sets give zero matched mass and require no check.

For larger \(a\) the matched expression is affine with slope \(k\), the number of cross cells in both matched rectangles. The crossed masses have slopes \(n_1,n_2\), the cross-cell counts. Every common cross cell of the matched rectangles is in both crossed rectangles, so \(k\le\min(n_1,n_2)\). For an increase by \(h\ge0\) the crossed term grows by at least \(h\sqrt{n_1n_2}\), since
\[
 \sqrt{(U+h n_1)(V+h n_2)}\ge \sqrt{UV}+h\sqrt{n_1n_2}
\]
by squaring and applying the arithmetic-geometric mean inequality to the cross terms. Therefore the nonpassing inequality holds throughout \(a\ge1/(4\sqrt2)\). For product filters on independent copies, the normalized crossed probabilities multiply and the matched Bhattacharyya sum multiplies, including the cases with overlapping one-letter factors. The one-letter inequality can be multiplied, which proves the all-block obstruction in Claim 4.

## Verification

I checked the posterior zero criterion using the actual finite-output cardinality result, the first and second moments of Eve's posterior, the strict Jensen and curvature steps, and the endpoint distinctions at \(q=0,\tau^2,\tau\). The historical finite test ran with Python 3 and reported the counts in Claim 4. No kernel proof is asserted for these follow-ups. The repository's frozen existential statement remains covered by its previous proof.

## Dead ends

The historical candidate has deterministic Eve side information, so the less-noisy comparison alone cannot turn a positive intrinsic value into a zero key rate there, as Appendix H explains. A same-Eve paired-symbol filter, even concatenated or generalized to all local Cartesian filters, does not pass the positive-rate criterion beyond the boundary. More general filters may correlate positions and are not covered by the multiplication argument. The proof of a strict gap for the erasure family bounds its actual key rate but does not give its positive values or the unrestricted equality class.

## References

- Prior attempts [2026-11-28-claude-opus-5-5-bound-information-survey.md](2026-11-28-claude-opus-5-5-bound-information-survey.md), [proof plan](2026-11-28-claude-opus-5-5-lean-proof-plan.md), [proof audit](2026-11-28-claude-opus-5-5-proof-audit.md), [independent audit](2026-12-01-claude-opus-5-5-audit.md), and [intrinsic envelope](2026-12-02-codex-open-quantum.md).
- J. Pauwels, N. Gisin, and R. Renner, “Bipartite bound information exists,” 2026, version 2, especially Appendices G and H. [Author text](https://arxiv.org/html/2607.25838v2)
- A. Gohari, O. Günlü, and G. Kramer, “Coding for positive rate in the source model key agreement problem,” *IEEE Trans. Inf. Theory*, vol. 66, no. 10, pp. 6303–6323, 2020. [Author text](https://arxiv.org/pdf/1709.05174)
- M. Christandl, R. Renner, and S. Wolf, “A property of the intrinsic mutual information,” *Proc. IEEE ISIT*, 2003, p. 258.
- R. Renner and S. Wolf, “New bounds in secret-key agreement,” *EUROCRYPT*, 2003. The candidate family is reproduced with its original normalization in the Pauwels–Gisin–Renner appendix.

I checked searches for “Renner Wolf candidate bound information positivity,” “Pauwels Gisin Renner intrinsic information convex envelope latent erasure,” and “binary erasure posterior mean intrinsic information.” The cited primary texts give the less-noisy and finite-block criteria, the historical one-copy threshold, and the previously known zero-rate interval. The previous repo attempt gives the intrinsic envelope. I found no earlier all-Cartesian filter obstruction, median test for this latent family, or full strict-gap classification including its positive-rate range.
