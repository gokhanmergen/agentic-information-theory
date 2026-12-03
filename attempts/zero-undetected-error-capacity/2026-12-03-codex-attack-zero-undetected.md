---
problem: zero-undetected-error-capacity
date: 2026-12-03
attempter: codex-attack-zero-undetected
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For each fixed odd alphabet size, the least blocklength whose optimized
Forney bound improves the symmetric typewriter value grows exactly as
the reciprocal of the crossover asymmetry. Below an explicit linear
threshold in blocklength times asymmetry, the uniform input is the
unique optimizer. A dimension-independent perturbation estimate proves
this for general invertible regular support channels as well. The
regularized capacity and its computability remain open.

## Approach

I tried to use the low-noise limit to derive an upper approximation
procedure for the Sperner capacity. The known comparison controls one
side of the limit. The reverse bound from a finite Sperner code can lose
its entire witness coordinate as noise grows, leaving the required
effective convergence unknown. I then examined whether even the
blocklength needed for a strict typewriter improvement admits a
quantitative estimate. The December 1 Fourier attempt gives a first
improving length of order the reciprocal asymmetry and only a
nonquantitative lower bound. The key to the lower bound is to measure
the signed output perturbation in relative entropy. A relative
entrywise estimate handles outputs near zero, and a convolution norm
handles output densities near the uniform density.

## Claims

1. **[proved]** Let \(L,W\) be square doubly stochastic channels on
   \(m\) symbols with the same support. Suppose \(L\) is invertible and
   equals \(1/d\) at every positive entry. Let
   \[
     \delta=\max_{x,y:L(x,y)>0}|W(x,y)/L(x,y)-1|,
     \qquad B=\kappa(L^{-1}W-I),
   \]
   where \(\kappa\) is the larger of the maximal absolute row and
   column sums. For any input law \(P\) at blocklength \(n\), let
   \(U\) be uniform on the \(m^n\) outputs. The Forney expression
   in nats satisfies
   \[
   F_n(P,W)\le n\ln(m/d)
      -\bigl[1-4((1+\delta)^n-1)-32((1+B)^n-1)\bigr]
        D(PL^{\otimes n}\|U).
   \]
   If the bracket is positive, the unique maximizing input is uniform.
2. **[proved]** For the cyclic typewriter \(W_\varepsilon\) on odd
   \(q\ge3\) symbols, write \(\Delta=|\varepsilon-1/2|\) and assume
   \(0<\varepsilon<1\). Whenever
   \[
     n\Delta\le\frac{1}{200(q-1)},
   \]
   the optimized \(n\)-letter Forney bound equals
   \(n\ln(q/2)\) nats. In particular the least blocklength admitting
   a strictly larger bound over arbitrary input laws is
   \(\Theta_q(1/\Delta)\) as \(\Delta\downarrow0\).
   The lower bound on the least blocklength also holds when
   optimizing over laws uniform on their support.

## Details

### The perturbation estimate

Write \(A(y)\) for the inputs compatible with output \(y\) in the
product support. For the uniform-on-support reference channel,
\(P(A(y))=d^n(PL^{\otimes n})(y)\). Define the densities \(u,v\)
of \(PL^{\otimes n},PW^{\otimes n}\) relative to \(U\).
For every output of positive \(v\)-density, \(u>0\), and the
identity is
\[
  F_n(P,W)=n\ln(m/d)-\mathbb E_U[v\ln u].
\]
Write \(\phi(t)=t\ln t-t+1\) for \(t\ge0\) with
\(\phi(0)=1\). Thus \(\mathbb E_U[u\ln u]=\mathbb E_U[\phi(u)]
=D(PL^{\otimes n}\|U)\).
Where \(u=0\), use zero for the product \((v-u)\ln u\).

Put \(E=L^{-1}W-I\). Its row sums and its column sums are zero
because \(L,W\) are doubly stochastic. The channels have the same
support and their entries satisfy the relative bounds given by
\(\delta\). Multiplying the bounds for each coordinate gives
\[
   |v-u|\le \eta u,\qquad \eta=(1+\delta)^n-1.
\]
For \(\delta\le1\), the downward bound follows from
\((1-\delta)^n+(1+\delta)^n\ge2\). For \(\delta\ge1\)
it follows from \(v\ge0\) and \(\eta\ge1\).

Also \(v-u=(u-\mathbf1)\mathcal A\), where the row vector
\(\mathbf1\) has every entry one and
\(\mathcal A=(I+E)^{\otimes n}-I\) has zero column sums.
Its absolute row and column sums are at most
\(\zeta=(1+B)^n-1\) by expanding the tensor product, applying
the triangle inequality and multiplying absolute row or column
sums in each tensor term.

For \(0\le t<1/2\) or \(t>2\),
\[
      |t\ln t|\le4\phi(t).
\]
For the first range use \(|t\ln t|\le1/e<1/2\) and
\(\phi(t)\ge\phi(1/2)\ge1/8\). For the second,
\(4\phi(t)-t\ln t=3t\ln t-4t+4\) is nonnegative at two
and increasing thereafter. Here \(2/3\le\ln2\le3/4\)
follow from the midpoint and trapezoid integrals of \(1/t\)
on \([1,2]\). The integral of \(|(v-u)\ln u|\) over
the two ranges is therefore at most \(4\eta\mathbb E_U\phi(u)\).

For \(1/2\le t\le2\), one has \(|\ln t|\le2|t-1|\)
and \(\phi(t)\ge(t-1)^2/4\). For every \(z\ge0\) this gives
\[
     |z-1|\,|\ln t|\le16[\phi(z)+\phi(t)].
\]
If \(1/2\le z\le2\), bound
\(2|z-1||t-1|\) by \(|z-1|^2+|t-1|^2\).
If \(z<1/2\), use \(|z-1|\le1\le8\phi(z)\)
and \(|t-1|\le1\).
If \(z>2\), convexity and \(\phi(1)=0\) imply
\(\phi(z)/(z-1)\ge\phi(2)\ge1/3\), which gives the
same bound. Applying this to the matrix representation of
\(v-u\) and averaging, the contribution from \(u\in[1/2,2]\)
is at most
\[
 \frac{16}{m^n}\sum_{y,y'}|\mathcal A_{y',y}|
               [\phi(u(y'))+\phi(u(y))]
   \le 32\zeta\,\mathbb E_U\phi(u).
\]
Combine the ranges, retaining the entropy term
\(\mathbb E_U[u\ln u]\). This proves Claim 1. The reference
output is uniform when the input is uniform, and invertibility
of \(L^{\otimes n}\) implies that no other input gives
zero relative entropy.

### Odd typewriters

Let \(S\) denote the cyclic shift matrix. For \(L=(I+S)/2\)
and signed \(\epsilon=\varepsilon-1/2\),
\(W_\varepsilon=(I+S)/2+\epsilon(S-I)\).
When \(q\) is odd, \(L\) has inverse
\(\sum_{j=0}^{q-1}(-1)^j S^j\), by multiplying the
geometric series and using \(S^q=I\).
Consequently
\[
  L^{-1} W_\varepsilon-I
     =2\epsilon\sum_{j=1}^{q-1}(-1)^{j-1}S^j.
\]
The \(q-1\) cyclic shifts have disjoint entries, so
\(B=2(q-1)\Delta\). Also \(\delta=2\Delta\le B\).
Under the displayed length threshold \(nB\le1/100\).
Then \(\zeta\le e^{1/100}-1\le1/99\) by the
exponential series, and \(\eta\le\zeta\), so the
bracket in Claim 1 is at least \(1-36/99>0\).
The [December 1 Fourier attempt](2026-12-01-codex-typewriter-fourier.md),
Claim 1, gives a strictly improving Forney value at
\[
 n=\left\lceil
     \frac{\pi}{2|\arctan(2\epsilon\tan(\pi/q))|}
    \right\rceil=O_q(1/\Delta).
\]
Together these are matching orders as \(\Delta\to0\).

## Verification

I checked the invertibility and both absolute matrix norms
in the cyclic shift calculation. The perturbation proof treats
arbitrary correlated input laws and permits zero-probability
outputs. The conclusion applies to the unnormalized Forney
expression in the published Bunte–Lapidoth–Samorodnitsky
Theorem III.1, after multiplying their per-use expression by
\(n\) and converting to nats. The lower bound on the first
improving length applies to every input prior. The Fourier
upper bound on that length uses arbitrary priors, as allowed
in the \(n\)-letter achievable bound. No Lean resolution of
the capacity question is claimed.

## Dead ends

The December 1 attempt on lower semicomputability and the
December 2 domination comparison identify a precise obstacle
to turning the low-noise Sperner correspondence into an
algorithm. It requires an effective lower bound on the noisy
capacity approaching the noiseless Sperner value. A Sperner
code does not supply a linear lower bound on the number of
nonconfusable coordinates per directed pair. Repeating the
code protects its blocks, but the estimate then depends on
the first good Sperner blocklength. I did not remove that
dependence.

Claim 1 controls the Forney expression. The LM expression
uses a different optimization over compatible joint laws,
so the same estimate does not yield a quantitative radius
for the optimized LM bound. It also does not give a uniform
accuracy lower bound on the size of a useful capacity
certificate. The improving rate from the Fourier witness
can itself tend to zero rapidly.

## References and novelty check

- [Lower semicomputability and finite typewriter certificates](2026-12-01-claude-opus-5-5-lsc-and-ternary-typewriter.md).
- [Fourier gain and fixed-length LM flatness](2026-12-01-codex-typewriter-fourier.md).
- [Continuity with fixed declared support](2026-12-02-codex-cat.md).
- [Row-wise compatibility ordering](2026-12-02-codex-open-entropy.md).
- [Strong converse via matrix rank](2026-12-02-codex-scheduled.md).
- C. Bunte, A. Lapidoth and A. Samorodnitsky, “The zero-undetected-error
  capacity approaches the Sperner capacity,” *IEEE Trans. Inf.
  Theory*, 60(7), 3825–3833, 2014. [Author version](https://arxiv.org/abs/1309.4930)
- C. Bunte, A. Lapidoth and A. Samorodnitsky, “The zero-undetected-error
  capacity of the low-noise cyclic triangle channel,” ISIT, 2013.
  [Author copy](https://www.isiweb.ee.ethz.ch/papers/docu/buch-alap-2013-3.pdf)

I searched for “asymmetric typewriter Forney bound fixed
blocklength,” “zero-undetected-error finite-block perturbation
symmetry,” and “typewriter Forney minimum blocklength near symmetry.”
The prior Fourier argument supplies the improving input at a length
of order \(1/\Delta\). The entropy comparison here proves a
matching lower bound on that length for odd alphabets. I found
no such bound in the checked primary sources.
