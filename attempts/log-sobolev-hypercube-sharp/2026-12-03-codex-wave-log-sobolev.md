---
problem: log-sobolev-hypercube-sharp
date: 2026-12-03
attempter: codex-wave-log-sobolev
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

A weighted antichain estimate improves the Fourier entropy–influence
constant for regular Boolean functions, including every linear threshold
function, from Shmalo's \(8.937\) to \(8.5\). The estimate also gives a
dimension-free product-measure FEI+ bound for weighted thresholds with
biases bounded away from zero and one, with logarithmic dependence on
that separation and a sharper form depending on prefix variances.

## Approach

I first tried to bound the entropy contribution of each Walsh
valuation class using its algebraic degree, following Potapov's
plateaued-function argument. Carries in integer Walsh expansions
prevent that bound on general classes. The obstruction is described
below. For functions ordered by coordinate desirability, the
pivotal events are antichains and Shmalo bounds their survival
under noise by first conditioning on a resampling mask. Working
directly with the heterogeneous product distribution after noise
gives a sharper estimate. A second application to the nonconstant
spectrum of each derivative controls the product-measure FEI+
entropy by charging only interactions of at least two coordinates.

## Claims

Write \(P(S)=\widehat f(S)^2\) on the uniform cube, \(H(f)\) for its
entropy in bits, \(I(f)=\sum_S |S|P(S)\), and
\(D(f)=\sum_i\min\{\mathrm{Inf}_i(f),1-\mathrm{Inf}_i(f)\}\).
Following Shmalo, a Boolean function is regular if a sign change
of its input coordinates makes it monotone and its variables
have one common desirability order. Variable \(j\) precedes \(i\)
in this order when for every fixed assignment to the remaining
coordinates, assigning \(j=1,i=0\) gives at least the output of
assigning \(j=0,i=1\). Every linear threshold function is regular
after orienting its weights and ordering them by decreasing magnitude.

1. **[proved]** For every regular Boolean function on the uniform cube,
   \[
   H(f)\le
   \left(\log_2(4+e)+\frac{1539}{500\ln 2}
                     +\log_2\frac{\pi^2}{4}\right)D(f)
   < 8.5 D(f)\quad\text{if }D(f)>0.
   \]
   At \(D(f)=0\) the entropy vanishes. This bounds the entropy by
   \(8.5 I(g)\) for every coordinate-character multiple \(g\) of \(f\).
2. **[proved]** For a regular Boolean function under a product
   measure with coordinate probabilities in \([\eta,1-\eta]\),
   \(0<\eta\le1/2\), put \(\Delta_\mu=I_\mu(f)-\operatorname{Var}_\mu(f)\)
   for the biased Fourier degree minus the variance. In the O'Donnell–Tan
   convention,
   \[
   H_\mu^+(f)\le
      \left(14+\frac{30}{\ln 2}
               +8\log_2\frac{1}{\eta(1-\eta)}\right)\Delta_\mu.
   \]
   The bound is independent of arity and applies to every weighted
   linear threshold function. The proof gives a more precise estimate
   with each logarithm weighted by the nonlinear spectral contribution
   of one coordinate and computed using its prefix variance.

## Details

### 1. Antichains under independent, unequally biased bits

Let \(X\) have independent coordinate probabilities \(p_j\in(0,1)\)
on \(M\) coordinates, and let \(\mathcal A\) be an antichain. Then
\[
\Pr(X\in\mathcal A)\le \max_k\Pr(|X|=k).
\]
To prove this, write \(w_j=p_j/(1-p_j)\). At each size \(k\), the
conditional law on subsets is proportional to \(\prod_{j\in S}w_j\).
Two consecutive size levels admit a nested coupling, by induction on
\(M\). To see this, let \(e_k\) be the \(k\)-th elementary symmetric
polynomial on the first \(M-1\) odds \(w_j\). The probability that
the last coordinate belongs to a subset at size \(k\) is
\(w_M e_{k-1}/(e_k+w_M e_{k-1})\), which is nondecreasing in \(k\)
by Newton's inequalities \(e_k^2\ge e_{k-1}e_{k+1}\), including
endpoint probabilities zero and one. Couple those inclusion indicators
monotonically. If the indicators agree, couple the two consecutive
remaining sizes using induction. If they disagree, the two remaining
sizes coincide and can use the same sample. The conditional laws at
each size and last indicator are the required weighted laws, so the
couplings preserve both marginals. Joining the consecutive couplings
as transitions gives a random chain with the conditional law at every
size. The chain can meet \(\mathcal A\) at most once, so the sum of
the conditional probabilities of \(\mathcal A\) over the levels is
at most one. The displayed bound follows by weighting with the size law.

Suppose \(d\) takes values in \(\{0,\pm1\}\) and its support is an
antichain on each fiber of \(M\) coordinates \(U\), with the same
orientation on those fibers. Refresh each coordinate in \(U\)
independently with probability \(t\), leaving other coordinates fixed.
If \(X\) is the original input and \(Y\) the refreshed input, let
\(\alpha=\mathbb E d^2>0\) and \(\nu(T)=\widehat d(T)^2/\alpha\);
here the Fourier basis is that of the product distribution.
The product noise operator and Parseval give, with \(K=|T\cap U|\),
\[
\alpha\mathbb E_\nu(1-t)^K=\mathbb E[d(X)d(Y)].
\]
Conditional on \(X\), the bits of \(Y\) in \(U\) are independent.
Thus the antichain bound controls the conditional probability that
\(d(Y)\ne0\) by the largest point mass of their cardinality. This
probability bound also controls \(\mathbb E_\nu(1-t)^K\) whenever the
bound is uniform in \(X\), by taking absolute values in the product
\(d(X)d(Y)\) and averaging over \(X\).

For uniform original bits, the conditional probabilities of the refreshed
bits are \(t/2\) or \(1-t/2\) depending on \(X\). Put
\(u=t(1-t/2)\) and let \(\theta\) be uniform on \([0,\pi]\), with
\(y=\sin^2(\theta/2)\). Fourier inversion for the cardinality bounds
each of its point masses by
\[
\mathbb E_\theta(1-2u y)^{M/2}\le
\mathbb E_\theta(1-u y)^M=F_M(u).
\]
Indeed each Bernoulli characteristic function has squared modulus
\(1-4(t/2)(1-t/2)y=1-2u y\), regardless of its original bit value.
The inequality follows from \(\sqrt{1-2u y}\le1-u y\).

### 2. Improved mean logarithmic rank on the uniform cube

Put \(r=M+1\). I claim
\(\mathbb E_\nu \ln(r/(K+1))\le1539/1000\).
For all \(M\) the harmonic-number comparison
\(\ln((M+1)/(K+1))\le \sum_{j=K+1}^M1/j\) gives the bound
\[
\mathbb E_\nu\ln\frac{M+1}{K+1}
\le\int_0^1\frac{\mathbb E_\nu(1-t)^K-(1-t)^M}{t}\,dt.
\]
For \(M\le105\), use the original uniform-mask estimate: conditional on a
refresh mask of size \(q\), the probability of a pivotal output is at
most \(c_q=2^{-q}\binom q{\lfloor q/2\rfloor}\) by Sperner's theorem.
The mask size is \(\operatorname{Bin}(M,t)\). Integrating each of its
nonzero-size terms in the last display gives at most
\(\sum_{q=1}^{M} c_q/q\le\sum_{q=1}^{105} c_q/q<1539/1000\),
by the exact check below.

For \(M\ge106\), first compare the integral using \(F_M(t)\) in the
place of \(F_M(t(1-t/2))\). For \(0<y\le1\),
\[
\int_0^1\frac{(1-ty)^M-(1-t)^M}{t}\,dt
=\int_y^1\frac{1-(1-v)^M}{v}\,dv\le-\ln y.
\]
Averaging over \(\theta\) gives at most \(2\ln 2\), by the
log-sine integral \(\int_0^{\pi/2}\ln\sin x\,dx=-(\pi/2)\ln2\),
which follows by adding its cosine counterpart and using the double-angle
identity. The remaining difference has the estimate
\[
\int_0^1\frac{F_M(t(1-t/2))-F_M(t)}{t}\,dt
\le \int_0^1\frac{F_M(t(1-t/2))}{2-t}\,dt.
\]
For this step change variables \(v=t(1-t/2)\) in the first integral,
starting at a positive lower cutoff. Subtracting \(dv/v\) from
\(dt/t\) leaves \(dt/(2-t)\). The upper-limit term at
\(v\in[1/2,1]\) is nonpositive, and the difference between the
lower cutoffs tends to zero. This proves the estimate.

Using \(1-z\le e^{-z}\), \(t(1-t/2)\ge t/2\), and
\(\sin(\theta/2)\ge\theta/\pi\) on \([0,\pi]\) gives
\(F_M(t(1-t/2))\le\sqrt{\pi/(2Mt)}\) by the Gaussian integral.
Consequently the additional term is at most
\[
\sqrt{\frac{\pi}{2M}}\int_0^1\frac{dt}{\sqrt t(2-t)}
=\sqrt{\frac{\pi}{M}}\operatorname{atanh}(1/\sqrt 2).
\]
The total is bounded by \(2\ln 2+\sqrt{\pi/106}\operatorname{atanh}
(1/\sqrt2)<1539/1000\). The scalar certificate below proves strictness.

### 3. Applying the rank estimate to regular functions

After orienting a regular function and labeling its coordinates by
desirability, the pivotal support of its \(i\)-th derivative is an
antichain on every fiber of its \(i-1\) predecessors. For completeness,
if two predecessor assignments \(a<b\) were both pivotal, increase
any one predecessor in \(a\) that differs from \(b\). Desirability
and pivotality at \(a\) force value \(+1\) at the resulting assignment
with \(i=0\). Monotonicity forces value \(+1\) at \(b\) with \(i=0\),
contradicting pivotality there. For \(i>1\) even a single predecessor
fiber thus gives \(\mathrm{Inf}_i\le1/2\). Multiplication by the
character on coordinates of influence above \(1/2\) changes this
influence to \(1-\mathrm{Inf}_i\) on the selected coordinates, leaves
the others unchanged, and preserves squared-spectral entropy.
The selected coordinates can only have rank 1. For all other
coordinates the derivative is the old derivative times a character,
so the signed antichain estimate applies. The rank-1 contribution
is zero regardless of its derivative. Denote the resulting function
by \(g\), so \(I(g)=D(f)\).

The Fourier law of the derivative at \(i\), normalized by its
squared norm, is the law of \(S\setminus\{i\}\) conditioned on
\(i\in S\) under the spectral distribution of \(g\). Section 2
therefore bounds the expected sum
\(\sum_{j=1}^{k}\ln(i_j/j)\) by
\((1539/1000)I(g)\), where \(S=\{i_1<\cdots<i_k\}\) is spectral.

Use Shmalo's subprobability reference
\[
Q_k(S)=\frac{(2k+1)!}{\pi^{2k}}\prod_{i\in S}i^{-2}
\quad (|S|=k).
\]
The normalization follows by comparing coefficients in Euler's
product \(\prod_{i\ge1}(1+z/i^2)=\sinh(\pi\sqrt z)/(\pi\sqrt z)\).
Its natural-log cost is at most
\(2\sum_j\ln(i_j/j)+k\ln(\pi^2/4)\), since
\((2k+1)!\ge4^k(k!)^2\). Gibbs' inequality conditional on \(k\)
gives that expected bound for the entropy within the levels.

For the level entropy, Shmalo's Lemma 2.1 gives
\(H(|S|)\le\log_2(4+e) I(g)\). One way to verify it is to put
\(v=\Pr(|S|>0)=\mathrm{Var}(g)\). The edge-isoperimetric bound
\(I(g)\ge2p\log_2(1/p)\), \(p=\min\{\Pr(g=1),\Pr(g=-1)\}\),
implies \(I(g)\ge v+(v/2)\log_2(1/v)\).
Indeed, after putting \(z=1-2p\), that comparison is equivalent
to nonnegativity of
\((z-1)\log_2(1-z)+(z+1)\log_2(1+z)-2z\), a concave function
with endpoints zero. It follows that
\(h_2(v)\le2 I(g)+(\log_2 e-2)v\).
On positive sizes use the geometric reference with ratio
\(4/(4+e)\); its entropy cost plus this last bound cancels the
coefficient of \(v\) and gives \(H(|S|)\le\log_2(4+e)I(g)\).
Adding the within-level estimate proves Claim 1, including
character multipliers since \(D(f)=\min_U I(\chi_U f)\).

### 4. Product-bias bound with the variance deficit

Write \(q_j=\Pr(X_j=1)\), \(\sigma_j^2=4q_j(1-q_j)\),
\(\sigma_S^2=\prod_{j\in S}\sigma_j^2\), and \(P(S)=\widehat f_\mu(S)^2\)
in the orthonormal, centered product basis. Set
\(W=\sum_{|S|\ge2}P(S)\),
\(J_i=\sum_{|S|\ge2,\ i\in S}P(S)\) and \(J=\sum_i J_i=\Delta_\mu+W\).
Below, entropy costs are in nats until the final division by \(\ln 2\).

Let \(\alpha_i=\mathbb E d_i\) for the monotone \(0/1\) pivotal
derivative \(d_i\). Then
\(P(\{i\})=\sigma_i^2\alpha_i^2\) and
\(J_i=\sigma_i^2\alpha_i(1-\alpha_i)\).
So the singleton costs in the corrected entropy sum are at most \(2J\),
using \(\alpha_i\ln(1/\alpha_i)\le1-\alpha_i\).
For \(J_i>0\), let \(\nu_i^*\) be the spectral law of the derivative
restricted to nonempty indices and normalized by its variance.
Define \(L_1=0\) and, for \(i\ge2\), put
\[
c_i=\frac{2}{i}\sum_{j<i}q_j(1-q_j),\qquad
L_i=3+\ln(1/c_i).
\]
I next show
\(\mathbb E_{\nu_i^*}\ln(i/(|T\cap[i-1]|+1))\le L_i\).

Conditional on the original input, a refreshed predecessor \(j\)
has probability \(b_j=(1-t)X_j+t q_j\). Its variance is at least
\(t q_j(1-q_j)\) by concavity of binary variance, so the total
variance of the predecessor count is at least \(t i c_i/2\).
For independent Bernoulli probabilities \(b_j\) with total
variance \(v\), Fourier inversion as in Section 1 gives a maximum
rank mass at most
\(\mathbb E_\theta e^{-2v\sin^2(\theta/2)}
\le\sqrt{\pi/(8v)}\). Thus the full normalized derivative law
has noise moment at most \(B(t)=\min\{1,(t i c_i)^{-1/2}\}\).
Subtracting the constant spectral mass leaves the restricted law
with moment at most
\((B(t)-\alpha_i)/(1-\alpha_i)\le B(t)\).
Write \(Z=(|T\cap[i-1]|+1)/i\in(0,1]\). Substituting
\(t=1-e^{-u/i}\) yields
\(\mathbb E_{\nu_i^*}e^{-uZ}\le\min\{1,(u c_i)^{-1/2}\}\),
using \(1-e^{-x}\ge xe^{-x}\).
Frullani's identity bounds \(\mathbb E\ln(1/Z)\) by
\[
\int_0^\infty\frac{\min(1,(u c_i)^{-1/2})-e^{-u}}{u}\,du
=\ln(1/c_i)+\gamma+2\le L_i.
\]
Here \(\gamma\le1\) is Euler's constant. This proves the rank bound,
including rank 1 where the cost is zero.

For the entropy estimate, set
\(a_i=\sigma_i^2\min(\alpha_i,1-\alpha_i)\le2J_i\).
Center \(d_i\) at its closer endpoint \(0\) or \(1\); the
\(L^1\) norm of the centered derivative is \(a_i/\sigma_i^2\).
The nonconstant coefficients do not change under this centering.
Using \(|\sigma_j\psi_j|\le 2\) for the normalized biased
coordinate character \(\psi_j\) gives, for \(S=T\cup\{i\}\) with
\(T\ne\varnothing\) and \(P(S)>0\),
\[
\ln\frac{\sigma_S^2}{P(S)}\le
2\ln\frac{a_i}{P(S)}+2|T|\ln 2.
\]
Indeed \(\widehat f_\mu(S)=\sigma_i\widehat d_i(T)\), so
\(\sigma_T|\widehat d_i(T)|\le2^{|T|}a_i/\sigma_i^2\), which
gives the displayed inequality after taking logarithms.

Use the split weights \(r_{i,T}=P(S)/|S|\) as in the previous
[partner-entropy attempt](2026-12-02-codex-scheduled.md). Set
\(\vartheta_b(j)=\min(1,(b/j)^2)\) for \(b=|T|\ge1\), and take
\[
\lambda_{i,T}=\frac{a_i}{|S|(4e)^{|T|}}\prod_{j\in T}\vartheta_{|T|}(j).
\]
For each \(b\), \(\sum_j \vartheta_b(j)\le2b\) by comparison of
the tail sum with an integral. Therefore
\(\sum_{|T|=b}\prod_{j\in T}\vartheta_b(j)\le(2b)^b/b!\le(2e)^b\),
and summing over \(b\ge1\) gives \(\sum_T\lambda_{i,T}\le a_i\).
The split weights sum to \(W\) and their mean unnormalized size
cost \(\sum r_{i,T}|T|\) is \(\Delta_\mu\).
For \(W>0\), log-sum gives
\[
\sum_{i,T} r_{i,T}\ln(\lambda_{i,T}/r_{i,T})
\le W\ln(2J/W)\le J\ln 2,
\]
where \(W/J\le1/2\) and \(x\ln(2/x)\) is increasing on
\((0,1/2]\).

For a partner \(j\in T\), with \(\kappa_j=|S\cap[j-1]|\),
\(\ln^+(j/|T|)\le\ln(j/(\kappa_j+1))+\ln 2\), since
\(\kappa_j+1\le|S|\le2|T|\). Each fixed \(S,j\in S\) occurs
in the partner costs for \(|S|-1\) choices of root \(i\), each
with weight \(P(S)/|S|\). This means that under the split law
the sum of the partner log-rank costs is at most
\(\sum_j J_j L_j+\Delta_\mu\ln 2\), by the restricted derivative
rank bound. Substituting \(\lambda_{i,T}/r_{i,T}\) into the
bound on \(\ln(\sigma_S^2/P(S))\), then summing, yields
\[
(\ln 2)H_\mu^+(f)\le
(2+2\ln 2)J+(2+10\ln 2)\Delta_\mu+4\sum_i J_i L_i .
\]
If \(W=0\), there are no higher-degree terms and all singleton
costs vanish by the preceding singleton bound. Finally
\(J\le2\Delta_\mu\) and \(c_i\ge\eta(1-\eta)\) for \(i\ge2\)
prove Claim 2.

## Verification

I checked the dimension-one rank case, the signs in the derivative
noise expansion, the change of cutoff in the integral, and the
variance normalization after removing the constant coefficient.
The exact comparisons for the uniform constant are reproducible
with Python 3 below. They use the classical bound \(\pi<22/7\),
the positive series for \(\operatorname{atanh}\), and the
exponential series for \(e\).

```python
from fractions import Fraction as Q
from math import comb, factorial

def atanh_bounds(x, terms=24):
    lo = sum(x**(2*j+1) / (2*j+1) for j in range(terms))
    tail = x**(2*terms+1) / ((2*terms+1) * (1-x*x))
    return lo, lo + tail

def log_bounds(x):
    shift = 0
    while x > 2:
        x /= 2
        shift += 1
    low, high = atanh_bounds((x-1)/(x+1))
    low2, high2 = atanh_bounds(Q(1,3))
    return 2*(low+shift*low2), 2*(high+shift*high2)

rank_cost = Q(1539,1000)
assert sum(Q(comb(j,j//2),j*2**j) for j in range(1,106)) < rank_cost
assert Q(22,7)/106 < Q(173,1000)**2
assert Q(1,2) < Q(707107,10**6)**2
assert atanh_bounds(Q(707107,10**6))[1] < Q(882,1000)
ln2_low, ln2_high = log_bounds(Q(2))
assert 2*ln2_high + Q(173,1000)*Q(882,1000) < rank_cost

e_upper = sum(Q(1,factorial(j)) for j in range(7)) + Q(1,4410)
assert e_upper < Q(87,32)
log_upper = log_bounds((4+e_upper)*Q(22,7)**2/4)[1]
assert log_upper + 2*rank_cost < Q(17,2)*ln2_low
```

All comparisons passed. Both the conditional rank estimate and
the entropy bounds are analytic and await independent review.

## Dead ends

The minimum 2-adic valuation class of the integer Walsh spectrum
has a low-degree indicator: dividing the Walsh polynomial by its
common power of two and reducing modulo two leaves exactly the
odd quotients. Trying to assign the same degree bound to all
higher valuation classes overlooks binary carries. For example,
take \(f=1-2\mathbf1_{\{e_1,\ldots,e_{10}\}}\) on the ten-dimensional
cube. Away from the empty Fourier index the unnormalized Walsh
coefficient is \(-4(5-|S|)\). Its valuation-four class is exactly
the two levels \(|S|=1,9\), and the empty index has valuation two.
The coefficient of every degree-seven monomial in the Boolean
indicator of this class is \(\binom71=1\pmod2\), by the Boolean
Möbius formula. Thus that class has algebraic degree at least seven,
and the proposed degree-four estimate fails.

The biased rank argument still has a logarithmic cost when many
early coordinates have very small variances. It settles the
bounded-bias case of Shmalo's Section 9.2 and does not establish a
constant uniform over all product biases. The unrestricted
uniform-cube FEI statement remains open.

## References and novelty check

- Prior attempts: [2026-11-30-claude-opus-5-5-fei-constant-search.md](2026-11-30-claude-opus-5-5-fei-constant-search.md), [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md), and [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md).
- Y. Shmalo, “Fourier entropy of threshold functions and their compositions,” October 2026, Theorem A and Sections 2–4, 6 and 9.2. The prior uniform estimate uses the refresh-mask bound. The product-measure theorem covers symmetric thresholds with arbitrary biases and asks for arbitrary weighted thresholds under arbitrary biases. [arXiv:2610.16069v1](https://arxiv.org/html/2610.16069v1).
- V. N. Potapov, “On the Fourier Entropy-Influence Conjecture for Boolean Plateaued Functions,” September 2026, Theorems 1–2. [arXiv:2609.21563](https://arxiv.org/html/2609.21563).
- M. J. González, P. MacManus, and M. C. Pereyra, “Further evidence towards the Fourier Entropy-Influence conjecture,” 2026. [arXiv:2606.00246v2](https://arxiv.org/html/2606.00246v2).
- A. Paraashar and M. Saurabh, “Fourier Entropy Bounds via Approximations,” 2026. [arXiv:2611.06451v1](https://arxiv.org/html/2611.06451v1).
- I searched for “Fourier entropy influence weighted thresholds product biased,” “pivotal antichain product measure Fourier entropy,” and “Fourier entropy Walsh valuation classes plateaued.” The sources checked establish the uniform regular-function argument, symmetric biased thresholds, and the plateaued bounds. I did not find the refined conditional antichain step, the resulting sub-8.5 bound, or the bounded-bias bound for all weighted thresholds in those sources.
