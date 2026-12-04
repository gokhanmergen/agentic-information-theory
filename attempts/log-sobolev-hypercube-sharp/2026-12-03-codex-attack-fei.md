---
problem: log-sobolev-hypercube-sharp
date: 2026-12-03
attempter: codex-attack-fei
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

On the uniform cube, every sign of a Boolean polynomial of algebraic
degree at most three over \(\mathbb F_2\) satisfies the Fourier
entropy–influence inequality with constant \(3.181\). This improves
the coordinate-entropy constant \(4h_2(1/4)=3.245112\ldots\) for the
whole class, including cubic polynomials with nonflat spectra. The
same method identifies an obstruction to a dimension-free argument
that uses only the vanishing pattern of the mixed derivatives.

## Approach

The frozen proposition asks for a constant uniform over all sign
functions and dimensions, with entropy measured in bits. I tried
to replace the sum of marginal entropies of the Fourier sample by
a correlated bound based on mixed Boolean derivatives. For a pair
with a large mixed derivative the Fourier inclusion indicators save
entropy. If many minimum-influence coordinates have no mixed
derivatives with one another, their collective Fourier law is a
deterministic function of the remaining coordinates under uniform
input. Cubic algebraic degree makes the two estimates quantitatively
complementary.

## Claims

1. **[proved]** Let \(f=(-1)^F\), where \(F:\mathbb F_2^n\to\mathbb F_2\)
   has algebraic degree at most three. Write \(H\) for the Shannon entropy
   of the squared normalized Walsh coefficients, \(I_i\) for the uniform
   influence of coordinate \(i\), and \(I=\sum_i I_i\). Set \(a=h_2(1/4)\),
   \(\delta=2a-H_2(1/8,1/8,1/8,5/8)\), and
   \(\theta=\delta/(2a+2+\delta)\). Then
   \[
   H\le 4(1-\theta)a\sum_{i:I_i=1/4}I_i
        +\frac{h_2(3/8)+\theta}{3/8}\sum_{i:I_i\ge 3/8}I_i
     \le \frac{3181}{1000} I.
   \]
2. **[proved]** Over unrestricted algebraic degrees, a nonzero mixed
   derivative \(D_iD_jF\) alone supplies no uniform positive lower bound
   on the mutual information of the two Fourier inclusion indicators,
   even when the two influences tend to \(1/4\).

## Details

**Claim 1.** Write \(D_iF(x)=F(x)+F(x+e_i)\), with addition in
\(\mathbb F_2\). Regard it as a function on all coordinates other than
\(i\). Its support fraction is \(I_i\). For a quadratic polynomial
\(Q\) on \(r\) bits, define the alternating bilinear form
\(B(x,u)=Q(x+u)+Q(x)+Q(u)+Q(0)\) and its radical \(K\). By squaring
the bias of \((-1)^Q\) and averaging over the difference \(u\) of two
independent inputs,
\[
\bigl(\mathbb E_x(-1)^{Q(x)}\bigr)^2
 =\mathbb E_u\mathbf 1_{u\in K}(-1)^{Q(u)+Q(0)}.
\]
On \(K\) the exponent is linear, so the right side is zero or
\(|K|/2^r\). An alternating form has even rank, as is seen by removing
a nondegenerate two-dimensional summand until only its radical
remains. The bias magnitude is therefore zero or a power \(2^{-k}\)
for an integer \(k\ge0\). Applied to \(Q=D_iF\), this shows
\(I_i\in\{0,1/4\}\cup[3/8,1]\). Coordinates with zero influence can
be discarded because their inclusion indicators are almost surely
zero and \(F\) is independent of them.

Let \(\mathcal S\) have law \(\Pr(\mathcal S=S)=\widehat f(S)^2\).
Put \(L=\{i:I_i=1/4\}\), \(J=\{i:I_i\ge3/8\}\), and
\(I_J=\sum_{j\in J}I_j\). Make a graph on \(L\) by joining distinct
\(i,j\) when \(D_iD_jF\) is nonzero. This derivative is affine
because \(F\) has degree at most three. It cannot be identically one:
that would force \(D_iF\) to flip whenever bit \(j\) flips and would
give \(I_i=1/2\). It is thus one with probability \(1/2\).
For each fixed outside assignment where it is one, the four signs
\(f_{00},f_{01},f_{10},f_{11}\) have odd parity of minus signs, and
the absolute value of
\((f_{00}-f_{01}-f_{10}+f_{11})/4\) is \(1/2\).
Parseval on the outside coordinates gives
\[
\Pr(i,j\in\mathcal S)
 =\mathbb E\left[((f_{00}-f_{01}-f_{10}+f_{11})/4)^2\right]
 \ge 1/8.
\]
Each inclusion marginal is Bernoulli \(1/4\), again by Parseval.
At fixed equal marginals \(p\), the mutual information is
increasing in the joint inclusion probability \(z\ge p^2\):
its derivative at interior \(z\) is
\(\log_2(z(1-2p+z)/(p-z)^2)\), and endpoints follow by continuity.
At \(p=1/4,z=1/8\), this mutual information is \(\delta>0\).

Take any maximal matching of size \(m\) and let \(U\) be the
unmatched vertices of \(L\). Shannon subadditivity across the
matched pairs and remaining single coordinates gives
\[
H\le a|L|+bI_J-\delta m,\qquad b=h_2(3/8)/(3/8).
\]
Here \(h_2(t)/t\) decreases on \((0,1]\), since the sign of its
derivative is the sign of \(\ln(1-t)\) on the interior.

The set \(U\) is independent. In the unique multilinear
representation of \(F\), a monomial containing distinct \(i,j\)
would give a nonzero monomial in \(D_iD_jF\) because each resulting
monomial has a unique preimage. Thus when the variables outside \(U\)
are fixed to \(y\), one has \(f(x_U,y)=(-1)^{G(y)}\chi_{\phi(y)}(x_U)\)
for a subset \(\phi(y)\subseteq U\). Taking first the Walsh
coefficients on \(U\) and then using Parseval in \(y\) gives
\[
\Pr(\mathcal S\cap U=T)
 = \mathbb E_y\left[\bigl(\mathbb E_{x_U} f(x_U,y)\chi_T(x_U)\bigr)^2\right]
 = \Pr_y(\phi(y)=T).
\]
The entropic cost of the unmatched group is at most \(2m+|J|\),
the entropy of its outside assignment. Adding the single-coordinate
cost on \(L\setminus U\) and \(J\) now gives the second bound
\[
H\le (2a+2)m+|J|+bI_J.
\]
Average the two bounds with weight \(\theta\) on the second to
cancel the coefficient of \(m\). Then use \(|J|\le I_J/(3/8)\).
The coefficients are about \(3.1803551\) and \(2.5983716\), as
certified below. The bound also includes \(I=0\), since then the
Fourier law is a point mass. The degree-three monomial on three
coordinates gives \(H/I=(4-\tfrac{9}{16}\log_2 9)/(3/4)
=2.955889\ldots\), so the exact supremum for the degree-three class
still lies in a nontrivial interval.

**Claim 2.** On disjoint triples take \(F_0=x_i x_a x_b+x_j x_c x_d\).
Multiply-splitting the corresponding sign function across the two
triples gives independent Fourier inclusion indicators at \(i,j\),
each Bernoulli \(1/4\). Add \(x_ix_j\prod_{\ell=1}^M y_\ell\), where
the \(y_\ell\) are fresh bits. Then \(D_iD_jF=\prod_\ell y_\ell\) is
nonzero, but \(f=(-1)^F\) and \(f_0=(-1)^{F_0}\) differ on at most a
\(2^{-M}\) fraction of the cube. The total variation distance of
their Fourier laws is at most \(\|\widehat f-\widehat f_0\|_2\),
by Cauchy–Schwarz applied to the difference of squared coefficients
and \(\|\widehat f+\widehat f_0\|_2\le2\). By Parseval it therefore
tends to zero. Their two-coordinate Fourier marginals converge, so
continuity of entropy on a four-element alphabet proves the claim.

## Verification

The proofs above use the normalization in
`InfoTheory.Problems.LogSobolevHypercubeSharp`. Here is the
rational certificate for the constants in Claim 1. It uses the
positive odd series for the logarithm on \([1,2]\) and bounds its
tail by a geometric series, then reduces inputs by powers of two.
The inequalities apply to the scalar constants in the analytic
proof. There is no Lean resolution of the unrestricted proposition
in this attempt.

```python
from fractions import Fraction as F

def unit_log(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**(2*j + 1) / (2*j + 1) for j in range(16))
    return lo, lo + 2 * z**33 / (33 * (1 - z*z))

def log2(x):
    offset = 0
    while x > 2:
        x /= 2
        offset += 1
    lo, hi = unit_log(x)
    lo2, hi2 = unit_log(F(2))
    return offset + lo / hi2, offset + hi / lo2

def entropy(*probabilities):
    terms = [(p, log2(1 / p)) for p in probabilities]
    return (sum(p * bounds[0] for p, bounds in terms),
            sum(p * bounds[1] for p, bounds in terms))

a_lo, a_hi = entropy(F(1, 4), F(3, 4))
pair_lo, pair_hi = entropy(F(1, 8), F(1, 8), F(1, 8), F(5, 8))
d_lo, d_hi = 2*a_lo - pair_hi, 2*a_hi - pair_lo
assert d_lo > 0
theta_lo = d_lo / (2*a_hi + 2 + d_hi)
theta_hi = d_hi / (2*a_lo + 2 + d_lo)
_, h_hi = entropy(F(3, 8), F(5, 8))

assert 4*(1-theta_lo)*a_hi < F(3181, 1000)
assert (h_hi + theta_hi) / F(3, 8) < F(2599, 1000)
assert 4*a_lo > F(3245, 1000)
print("Cubic FEI constants certified")
```

## Dead ends

The unrestricted argument needs a quantitative dependence estimate,
since Claim 2 rules out any fixed saving for edges defined solely by
nonvanishing. Screening edges by their mixed-derivative probabilities
breaks the independent-set step: an unmatched vertex set under
that screening can still contain monomials with multiple vertices,
and the conditional character representation then fails. This is
distinct from the local restriction obstruction in
[2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md).
The frozen FEI conjecture remains open.

## References and novelty check

- S. Gangopadhyay and P. Stănică, “Fourier Entropy-Influence Conjecture for
  Cryptographic Boolean Functions,” 2016, especially the monomial and
  plateaued sections. V. N. Potapov, “On the Fourier Entropy–Influence
  Conjecture for Boolean Plateaued Functions,” September 2026, Theorems
  1–2, gives sharp constants 4 and 2 in the plateaued and partially bent
  classes. [Gangopadhyay–Stănică](https://ipsitransactions.org/journals/papers/tar/2016july/fullPaper.pdf#page=10),
  [Potapov](https://arxiv.org/html/2609.21563v1).
- X. Han's bound tracks marginal influences. The recent
  González–MacManus–Pereyra and Paraashar–Saurabh preprints use
  restriction and approximation arguments, respectively. I searched
  “Fourier entropy influence bounded algebraic degree,” “Fourier entropy
  influence cubic Boolean functions,” and “Fourier entropy influence
  quadratic derivatives.” The sources checked did not provide the
  matching-and-independent-set saving or the indicated cubic constant.
  Coordinate subadditivity and the quadratic bias calculation are
  standard ingredients. [Han](https://link.springer.com/article/10.1007/s00493-024-00133-z),
  [restriction argument](https://arxiv.org/html/2606.00246v2),
  [approximation argument](https://arxiv.org/html/2611.06451v1).
- Prior attempts read. They treat the lower record, one-coordinate
  entropy increments, conditional entropy of a partner coordinate, and
  ordered regular functions and weighted thresholds.
  [2026-11-30-claude-opus-5-5-fei-constant-search.md](2026-11-30-claude-opus-5-5-fei-constant-search.md),
  [2026-12-02-codex-open-entropy.md](2026-12-02-codex-open-entropy.md),
  [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md),
  [2026-12-03-codex-wave-log-sobolev.md](2026-12-03-codex-wave-log-sobolev.md).
