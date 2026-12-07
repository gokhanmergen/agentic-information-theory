---
problem: list-decoding-zero-error-capacity
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

Trifferent codes with subexponential inverse density in their affine span have rate at most \(0.348222\) bits per coordinate, improving the previous upper bound of about \(0.37843\). A finite Fourier inequality gives a first linear-programming bound for sets that may have pairs at short distances, provided each short difference has small overlap relative to the affine density. This also gives a strict rate gap when the inverse affine density is as large as \(e^{n/20}\). The unrestricted rate comparison remains open.

## Approach

I started from the binary-box count for the unrestricted problem. Each word belongs to \(2^n\) boxes, and each box contains at most two codewords. Normalizing by the box count gives the Elias rate \(\log_2(3/2)\). The unrefereed Bhandari–Khetan refinement counts incidences involving pairs of codewords and saves a polynomial factor. I tried to obtain an exponential gain by controlling the contribution of short pairs using the polynomial rank bound from the [December 5 attempt](2026-12-05-codex-scheduled.md). Its direct use in the whole ternary cube runs into the density obstruction below.

For a dense subset of an affine space, the December 5 argument used balls in the space of codewords. I instead use an adjacency eigenvector supported on a ball in the frequency space. The key inequality compares the Fourier coefficients of the first linear-programming witness to those of a nonnegative function. This controls the positive contribution of short pairs with a single pointwise overlap bound. The trifference condition is exactly the three-word predicate of the frozen Lean statement.

## Claims

Translate the code into a subspace \(V\le\mathbb F_3^n\), and call the translated set \(C\). Let \(k=\dim V\), \(\rho=|C|/3^k>0\), and \(p(u)=|C\cap(C-u)|/3^k\). All entropy exponents below use natural logarithms. Put
\[
H_3(t)=\frac{t\ln(2/t)-(1-t)\ln(1-t)}{\ln 3},
\qquad
M_3(\delta)=H_3\!\left(\frac{2-\delta-2\sqrt{2\delta(1-\delta)}}{3}\right)
\quad(0\le\delta\le 2/3)
\]
with continuous endpoint values.

1. **[proved]** Let \(\mathcal A h(\xi)=\sum_{\mathrm{wt}(e)=1}h(\xi-e)\) be the ternary Hamming adjacency operator. Suppose \(h\ge 0\) is nonzero and \(\mathcal A h\ge \lambda h\) pointwise. For \(d>0\) put \(c=(\lambda-2n+3d)/3\). If \(p(u)\le\eta\) for all \(u\in V\) with \(0<\mathrm{wt}(u)<d\), and \(c\rho^2>d\eta\), then
   \[
   |C|\le \frac{d\rho^2}{c\rho^2-d\eta}\,|\operatorname{supp} h|.
   \]
   The statement holds for every nonempty subset of \(V\).
2. **[proved]** Suppose a sequence of trifferent codes has limits \(R=\lim n^{-1}\log_3|C|\) and \(\sigma=\lim n^{-1}\ln(1/\rho)\). Set \(\kappa=R+\sigma/\ln 3\). For any \(0<\delta<2/3\) and \(0<t<1\), one has
   \[
   \kappa\ln\frac{3}{1+t+t^2}+\frac{\delta}{2}\ln t>2\sigma
   \quad\Longrightarrow\quad R\le M_3(\delta).
   \]
3. **[proved]** If \(\ln(1/\rho)=o(n)\), the upper rate in ternary units is at most the unique \(R_0\in(0,1/3)\) with \(R_0=M_3(2R_0)\). Its bit-rate value is between \(0.348220\) and \(0.348222\). This upper bound also applies under the sublinear sum or difference entropy growth or the subexponential inverse normalized additive energy conditions of the [December 5 attempt](2026-12-05-codex-scheduled.md). If instead \(\rho\ge e^{-n/20}\), the upper rate is at most \((9/25)\log_2 3<0.571\) bits per coordinate. If \(\rho\ge e^{-n/100}\), it is at most \((7/25)\log_2 3<0.444\) bits per coordinate.

## Details

### 1. A Fourier inequality with short differences

For \(\xi,x\in\mathbb F_3^n\) let \(\chi_\xi(x)=e^{2\pi i\,\xi\cdot x/3}\). Use unnormalized convolution on the frequency group. Write \(\widetilde h(\xi)=h(-\xi)\), \(q=h*\widetilde h\), and
\[
g(x)=\left|\sum_\xi h(\xi)\chi_\xi(x)\right|^2=\sum_\xi q(\xi)\chi_\xi(x),
\qquad f(x)=(d-\operatorname{wt}(x))g(x).
\]
Thus \(g,q\) are nonnegative. Since \(\sum_{\operatorname{wt}(e)=1}\chi_e(x)=2n-3\operatorname{wt}(x)\), the Fourier expansion coefficients \(a(\xi)\) of \(f\) are
\[
a(\xi)=\frac{(\mathcal A q)(\xi)+(3d-2n)q(\xi)}{3}\ge c q(\xi).
\]
Indeed, \(\mathcal A q=(\mathcal A h)*\widetilde h\ge\lambda q\). The hypothesis gives \(c>0\), so all the coefficients of \(f\) are nonnegative.

For every \(\xi\),
\[
\sum_{u\in V} p(u)\chi_\xi(u)
=\frac1{|V|}\left|\sum_{x\in C}\chi_\xi(x)\right|^2.
\]
For \(\xi\) in the annihilator \(V^\perp\), this equals \(\rho^2|V|\). Keeping those coefficients in the expansion of \(f\), then using \(a\ge c q\), gives
\[
\sum_{u\in V}p(u)f(u)\ge \rho^2\sum_{u\in V}f(u)
\ge c\rho^2\sum_{u\in V}g(u).
\]
For the reverse estimate, the zero difference contributes \(d\rho g(0)\). On short nonzero differences use \(p(u)f(u)\le d\eta g(u)\). All other terms are nonpositive. Therefore
\[
(c\rho^2-d\eta)\sum_{u\in V}g(u)\le d\rho g(0).
\]
By orthogonality, \(\sum_{u\in V}g(u)=|V|\sum_{\xi\in V^\perp}q(\xi)\ge|V|\sum_\xi h(\xi)^2\). Cauchy–Schwarz gives \(g(0)\le|\operatorname{supp}h|\sum_\xi h(\xi)^2\). Substitution and multiplication by \(\rho\) prove Claim 1. Coefficientwise domination by \(c q\) is what allows comparison to the sum of the *same* nonnegative weight \(g\) in both estimates.

### 2. Spectral and polynomial estimates

Fix \(0<b<2/3\). The Hamming graph induced on the frequency ball of radius \(r=\lfloor bn\rfloor\) has an eigenvector \(h\ge 0\) for its largest eigenvalue \(\lambda\). For example, a maximizing unit vector for the adjacency Rayleigh quotient can be replaced by its coordinatewise absolute value, which still maximizes. Extending by zero gives \(\mathcal A h\ge\lambda h\) on the whole group.

The normalized layer indicators \(e_j=\mathbf{1}_{\{\mathrm{wt}=j\}}/\sqrt{\binom{n}{j}2^j}\) give diagonal Rayleigh matrix entries \(\langle e_j,\mathcal A e_j\rangle=j\) and adjacent-layer entries \(\langle e_{j+1},\mathcal A e_j\rangle=\sqrt{2(n-j)(j+1)}\). Edges within a layer change a nonzero symbol to the other nonzero symbol, and upward edges change one zero to either nonzero symbol. Take a unit test vector equal to the sum of the last \(\lfloor\sqrt n\rfloor\) normalized layer indicators divided by \(\sqrt{\lfloor\sqrt n\rfloor}\), for \(n\) large enough that these layers exist. The diagonal entries divided by \(n\) converge uniformly on these layers to \(b\), and the off-diagonal entries divided by \(n\) converge uniformly to \(\sqrt{2b(1-b)}\). The Rayleigh quotient gives
\[
\liminf_n \lambda/n\ge b+2\sqrt{2b(1-b)}.
\]
For \(d=\delta n\), choose \(b\) just above \(b_\delta=(2-\delta-2\sqrt{2\delta(1-\delta)})/3\). This gives \(c\ge c_0 n\) for a constant \(c_0>0\) and all large \(n\). Indeed \(0<b_\delta<2/3\), it solves \(b+2\sqrt{2b(1-b)}=2-3\delta\), and the left side strictly increases on \([0,2/3]\). Also, \(|\operatorname{supp}h|\le 3^{nH_3(b)+o(n)}\) by Stirling's formula and the monotonic increase of \(\binom{n}{j}2^j\) up to the ball radius for large \(n\).

For trifferent \(C\), Claim 1 of the [December 5 attempt](2026-12-05-codex-scheduled.md) gives \(p(u)\le 3^{1-k}m(k,\lfloor w/2\rfloor)\) for \(w=\operatorname{wt}(u)>0\), where \(m(k,j)\) counts exponent vectors in \(\{0,1,2\}^k\) of total degree at most \(j\). The proof fixes \(u\) and uses the matrix indexed by \(C\cap(C-u)\) with entry
\[
\prod_{i:u_i\ne0}\left(1+\frac{z_i-x_i}{u_i}\right)
\quad\text{in row }x,\text{ column }z .
\]
Trifference permits nonzero entries only at \(z=x,x+u\). A parallel line with two codewords contributes one unit diagonal, and one with three contributes an invertible two-by-two principal submatrix. This yields rank at least \(2|C\cap(C-u)|/3\). In linear coordinates on \(V\), the polynomial has degree \(w\). Reduce exponents using \(X^3=X\) and group terms by the block of variables with degree at most \(\lfloor w/2\rfloor\). This gives rank at most \(2m(k,\lfloor w/2\rfloor)\).

For \(0<t<1\), weighting exponent vectors by \(t^{\deg}\) shows \(m(k,\lfloor w/2\rfloor)\le (1+t+t^2)^kt^{-w/2}\). Thus for \(0<w<d\) we can use
\[
\eta=3\left(\frac{1+t+t^2}{3}\right)^kt^{-d/2}.
\]
Under Claim 2's strict inequality, \(\eta/\rho^2\) decays exponentially, since \(k/n\to\kappa\). Consequently the prefactor in Claim 1 stays bounded as \(c\ge c_0 n\). Take the limsup of \(n^{-1}\log_3|C|\) and send \(b\) down to \(b_\delta\) to get \(R\le M_3(\delta)\).

### 3. Rate comparisons and density ranges

For \(\sigma=0\), use any \(0<\delta<\min(2R,2/3)\). The left side of the strict inequality in Claim 2 vanishes at \(t=1\) and has derivative \(-R+\delta/2<0\) there, so it is positive for \(t<1\) sufficiently close to one. Let \(\delta\) increase to \(\min(2R,2/3)\). If \(R\ge1/3\) this would give \(R\le M_3(2/3)=0\). For \(0<R<1/3\) it gives \(R\le M_3(2R)\). The function \(M_3(\delta)\) is strictly decreasing on \([0,2/3]\), since \(b_\delta\) is the inverse of the increasing spectral expression at \(2-3\delta\), and \(H_3\) increases on \([0,2/3]\). Also \(M_3(0)=1\). Continuity and the endpoint signs yield the unique intersection. Apply this argument along a subsequence realizing the upper rate. The zero-rate case is immediate.

For the additive extension, the localization in Claim 3 of the December 5 attempt finds a coset restriction with a loss \(o(n)\) in log size and subexponential inverse density in its affine span under either entropy condition. Its normalized-energy argument first passes to a subset with sublinear difference entropy growth and the same \(o(n)\) loss. Applying the bound to that restriction gives the claimed extension.

For the two fixed density defects, use the following rational parameters. Here \(s_*\) bounds \(n^{-1}\ln(1/\rho)\), and \(R_*\) is the proposed upper rate in ternary units.

| \(s_*\) | \(R_*\) | \(\delta\) | \(t\) |
|---|---|---|---|
| \(1/20\) | \(9/25\) | \(7/20\) | \(3/8\) |
| \(1/100\) | \(7/25\) | \(2/5\) | \(5/8\) |

With \(A_t=\ln(3/(1+t+t^2))\), the left side of the condition of Claim 2 minus \(2\sigma\) is \(R A_t+(\delta/2)\ln t+\sigma(A_t/\ln3-2)\). It increases with \(R\) and decreases with \(\sigma\), since \(0<A_t<\ln3\). At \(R=R_*,\sigma=s_*\) it is strictly positive in both rows, and \(M_3(\delta)<R_*\). These are certified by rational logarithm enclosures in the verifier. If the upper rate were at least \(R_*\), take a subsequence realizing it and a further subsequence with convergent density defect \(\sigma\le s_*\). The implication in Claim 2 would contradict \(M_3(\delta)<R_*\).

The distinction between the two hypotheses is substantial even for high-density examples. If \(L\) is a positive-dimensional linear trifferent code and \(v\mapsto F(v)\) is a nonaffine ternary function on \(L\), the code \(\{(v,F(v)):v\in L\}\) is trifferent. Its affine span projects onto \(L\) and has dimension \(\dim L+1\), since an affine span of dimension \(\dim L\) would make \(F\) affine. The span has a word of weight one in its direction subspace and the code has density \(1/3\). Taking \(F(v)\) to be the square of a nonzero linear form supplies such a function on any positive-dimensional \(L\).

## Verification

Run the exact verifier from the repository root.

~~~sh
python3 attempts/list-decoding-zero-error-capacity/code/verify_fourier_overlap.py
~~~

The verifier runs 21,462 integer and rational comparisons on the ternary square, the tetracode, and the length-five parent with one coordinate repeated four times. It checks the adjacency-to-Fourier identity, coefficient domination, and 10,124 applicable size bounds, including 72 trifferent cases with positive short overlap and frequency support smaller than the whole group. It certifies the two parameter rows, the dense-case rate enclosure, and the comparison to the previous dense-code bound with rational enclosures of logarithms and square roots. The finite checks supplement the analytic proof. The result awaits independent review and Lean formalization.

## Dead ends

To look for an unrestricted gain, I used the full ambient space as \(V\) in the Fourier inequality. At rate \(\log_2(3/2)-o(1)\), this makes \(\rho^2=4^{-n+o(n)}\). Even the constant monomial in the repeated-difference estimate makes its upper estimate for \(\eta\) at least \(3^{1-n}\) for any cutoff with short nonzero directions. Also \(c\le d\), since summing \(\mathcal A h\ge\lambda h\) gives \(\lambda\le2n\). The sufficient condition \(c\rho^2>d\eta\) therefore fails with this estimate. The same density loss prevented the unrestricted use of the earlier ball argument. The Fourier method improves the converse in the dense case by changing the geometric bound; removing the density loss would require a stronger estimate of overlaps, or a way to locate dense affine restrictions without losing an exponential fraction of the code.

## References and novelty check

- M. Navon and A. Samorodnitsky, [Linear programming bounds for codes via a covering argument](https://arxiv.org/abs/math/0702425), *Discrete Comput. Geom.* 41 (2009), §§2–3. Y. Yehezkeally, H. Al Kim, S. Puchinger and A. Wachter-Zeh, [Bounds on mixed codes with finite alphabets](https://arxiv.org/abs/2212.09314), §V.B of the author version and [ITW paper](https://www.ce.cit.tum.de/fileadmin/w00cgn/lnt/staff/yehezkeally/YYconf10.pdf). These give spectral first-LP witnesses for codes with a minimum-distance hypothesis. The estimate here uses overlap bounds in a parent subspace and retains the Fourier coefficient inequality relative to the nonnegative weight.
- A. Bishnoi, J. D'haeseleer, D. Gijswijt and A. Potukuchi, [Blocking sets, minimal codes and trifferent codes](https://doi.org/10.1112/jlms.12938), Theorems 2.10 and 6.1 and §6.2. Their \(3^{n/4.55+O(1)}\) consequence uses minimum distance for linear trifferent codes. The density regime here includes codes with weight-one directions in the parent.
- S. Bhandari and A. Khetan, [Improved upper bound for the size of a trifferent code](https://doi.org/10.1007/s00493-024-00130-2), [author version §§1–2](https://arxiv.org/html/2402.02390), and [Constructions and upper bounds for trifferent codes](https://arxiv.org/html/2611.33212v1), November 2026 preprint, §§3.1 and 3.6. Their unconditional converses preserve the exponential base \(3/2\). S. Kurz, [Trifferent codes with small lengths](https://arxiv.org/html/2310.13563v1), §2.1, restricts by actual minimum Hamming distance in finite searches.
- I read the ten earlier attempts. The closest are [the December 2 affine-density argument](2026-12-02-codex-scheduled.md), the [December 3 weighted box argument](2026-12-03-codex-scheduled.md), and the [December 5 short-difference converse](2026-12-05-codex-scheduled.md). The last gives the polynomial estimate and the additive localization used here and bounds dense codes at \(0.37843\) bits using the Elias–Bassalygo argument. Its first-LP consequence requires density above \(1/3\) with subexponential inverse excess. I searched for trifferent-code distance distribution bounds, q-ary Fourier first-LP proofs, and first-LP inequalities with rare short differences or autocorrelations. I did not find the finite comparison of Claim 1 or its affine-density consequences in the primary sources checked.
