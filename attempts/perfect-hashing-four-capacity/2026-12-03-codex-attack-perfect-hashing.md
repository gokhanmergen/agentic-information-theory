---
problem: perfect-hashing-four-capacity
date: 2026-12-03
attempter: codex-attack-perfect-hashing
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

The fixed-pair Hansel inequality gives a weighted Hamming distance that embeds as squared Euclidean distance. Keeping these weights yields \(R_4<0.292516\) by the classical Kabatiansky–Levenshtein bound, improving the repository's \(0.309011\) and the published \(0.31478\) of Dalai, Guruswami, and Radhakrishnan. The spherical-code bound of OpenAI (2026) and the quaternary first linear programming bound further give \(R_4<0.292365\). The exact value of \(R_4\) remains open.

## Approach

A direct converse should use the per-pair information supplied by the four-hash property. I first tried to sharpen the minimum-distance reduction by accounting for which symbols a pair uses. Replacing symbol-specific Hansel contributions by a worst-case Hamming weight loses information exactly at biased coordinates. The weighted distance admits a centered Euclidean embedding with a uniform bound on its mean squared radius. The same embedding applies to \((b,4)\)-hashing, for which \((4,4)\) is the special case in the frozen statement.

## Claims

1. **[proved]** For \(b\ge4\), let \(R_{(b,4)}\) be the limsup of the maximal rate of a \(b\)-ary code in which any four distinct codewords are separated by a coordinate. Define
   \[
   L_b=\log_2(b-2),\quad B_b=\frac{(b-1)(b-2)}{b^2},\quad
   K(s)=H_{\rm sph}\!\left(\frac{(1-s^2)^{-1/2}-1}{2}\right),\quad
   H_{\rm sph}(u)=(1+u)\log_2(1+u)-u\log_2u.
   \]
   Use the continuous value \(H_{\rm sph}(0)=0\). Then \(R_{(b,4)}\le r_b\), where \(r_b\) is the unique solution in \((0,L_b B_b)\) of
   \[
   r_b=(b-1)K\!\left(1-\frac{r_b}{L_b B_b}\right).
   \]
   In particular \(R_4<0.292516\) and \(R_{(5,4)}<0.554729\).

2. **[proved]** Using the spherical-code hierarchy in OpenAI, Chapter 2, Theorem 1.2, and the quaternary first linear programming bound in Chailloux–Debris-Alazard, Theorem 4, gives \(R_4<0.292365\).

## Details

### 1. From fixed-pair covers to a spherical code

Let \(C\subseteq[b]^n\) have size \(M\ge4\), and put \(p_{i,a}=M^{-1}|\{z\in C:z_i=a\}|\). Fix distinct \(x,y\in C\). When \(x_i\ne y_i\), choose one of the other \(b-2\) symbols uniformly at random, independently for every such \(i\). A word \(z\in C\setminus\{x,y\}\) survives if, on each of those coordinates, it uses \(x_i\), \(y_i\), or the chosen symbol. Two words \(z,w\) cannot survive together. Some coordinate separates \(x,y,z,w\) and would require choosing two distinct remaining symbols. The survival probability for \(z\) is \((b-2)^{-\tau_z}\), with \(\tau_z=|\{i:x_i\ne y_i,\ z_i\notin\{x_i,y_i\}\}|\). The sum of these probabilities is at most one. Jensen's inequality for the exponential, followed by a count of \(\sum_z\tau_z\), gives
\[
 h_M:=\frac{M-2}{M}\log_2(M-2)
 \ \le\ L_b \sum_{i:x_i\ne y_i}(1-p_{i,x_i}-p_{i,y_i}).
 \tag{1}
\]
This form of the Hansel bound also appears in the existing four-hashing proofs.

For each coordinate set \(w_{i,a}=(1/2-p_{i,a})_+\) and
\[
 v_i(a)=\sqrt{w_{i,a}}\,e_a-\sum_c p_{i,c}\sqrt{w_{i,c}}\,e_c
 \quad\text{in }\mathbb R^b,
 \qquad V(x)=\bigoplus_{i=1}^n v_i(x_i),
\]
where \(e_a\) are the standard basis vectors. The vectors \(v_i(a)\) span a space of dimension at most \(b-1\) because \(\sum_a p_{i,a}v_i(a)=0\) is a nontrivial dependence. The square distance at a coordinate with symbols \(a\ne c\) equals \(w_{i,a}+w_{i,c}\ge 1-p_{i,a}-p_{i,c}\), and at equal symbols it is zero. Equation (1) therefore gives
\[
 \|V(x)-V(y)\|^2\ge h_M/L_b. \tag{2}
\]
For \(X\) uniform on \(C\), each coordinate block has expected squared norm
\[
 A(p_i)=\sum_a p_{i,a}(1-p_{i,a})(1/2-p_{i,a})_+
 =\frac12\sum_{a:p_{i,a}\le1/2}\phi(p_{i,a}),
 \qquad \phi(u)=u(1-u)(1-2u).
 \tag{3}
\]
In fact \(A(p)\le B_b/2\). The polynomial \(\phi\) is concave on \([0,1/2]\), so Jensen gives this bound if every \(p_a\le1/2\). If \(p_{a_0}>1/2\), Jensen over the \(b-1\) other symbols and monotonicity of \(\phi\) on \([0,1/6]\) give
\(\sum_{a\ne a_0}\phi(p_a)\le(b-1)\phi(1/[2(b-1)])\).
Apply concavity to the vector with one entry \(1/2\) and \(b-1\) entries \(1/[2(b-1)]\) to bound the latter by \(b\phi(1/b)=B_b\).

Here is the spherical conversion in a form that will also use a smaller variance bound in Claim 2. Suppose along a sequence of codes with lengths tending to infinity and rates tending to \(R>0\) we have \(\mathbb E\|V(X)\|^2\le An\) for a constant \(A>0\). For any fixed \(\eta>0\), Markov's inequality keeps at least an \(\eta/(A+\eta)\) fraction of the words with \(\|V(x)\|^2\le(A+\eta)n\). Map their images to unit vectors by
\[
 x\ \longmapsto\
 \frac{\bigl(V(x),\sqrt{(A+\eta)n-\|V(x)\|^2}\bigr)}
 {\sqrt{(A+\eta)n}}.
\]
The added coordinate can only increase unnormalized pairwise squared distances. By (2), the maximum pairwise inner product is at most \(1-h_M/(2L_b(A+\eta)n)\). The lift lies in dimension at most \((b-1)n+1\), which may be reached by zero padding. It is injective by (2). For any fixed \(s\) with \(0<s<1\) and \(s>1-R/(2L_b A)\), first choose \(\eta\) small, then take \(n\) large, so the pairwise inner products are at most \(s\). Consequently any asymptotic spherical-code upper bound \(F(s)\) in bits per dimension gives
\[
 R\le (b-1)F(s). \tag{4}
\]
The fixed surviving fraction costs \(o(n)\) bits, and \(h_M/n\) tends to \(R\).

The classical Kabatiansky–Levenshtein bound gives \(F(s)=K(s)\) for \(0<s<1\) (see Cohn–Zhao, Eq. (2.6), with \(\sin\theta=\sqrt{1-s^2}\)). With \(A=B_b/2\), (4) contradicts the existence of a sequence tending to any \(R>r_b\): take \(s\) slightly larger than \(1-r_b/(L_bB_b)\) so that \((b-1)K(s)<R\). Such an \(r_b\) exists and is unique since \(K(s)\) is continuous and strictly increasing on \((0,1)\) with limits 0 and \(+\infty\). The numerical certificate below bounds \(r_b\) strictly from above for \(b=4,5\).

### 2. Use the excess and a stronger spherical bound

For \(b=4\) define the coordinate excess \(e(p)=p_{(1)}+p_{(2)}-1/2\), where subscripts in parentheses denote decreasing order, and put \(\Delta(C)=n^{-1}\sum_i e(p_i)\). If \(x_i\ne y_i\), then \(1-p_{i,x_i}-p_{i,y_i}\le 1/2+e(p_i)\), since the least possible sum of their masses is the sum of the two smallest entries. Equation (1) gives the usual relative minimum-distance bound
\[
 \delta(C)\ge 2(h_M/n-\Delta(C)). \tag{5}
\]

A useful refinement of (3) is
\[
 A(p)\le\frac3{16}-\frac{11}{20}e(p)^2. \tag{6}
\]
If every entry is at most \(1/2\), apply concavity of \(\phi\) within the pair of largest entries and within the pair of smallest entries. This yields \(2A(p)\le 2\phi(1/4+e(p)/2)+2\phi(1/4-e(p)/2)=3/8-(3/2)e(p)^2\). If an entry exceeds \(1/2\), write the other entries as \(y,z,t\) with \(y\) largest among the three and set \(u=z+t\). Then \(e(p)=1/2-u\) and \(0\le u\le1/2\). On \([0,1/2]\) one has \(\phi\le 1/(6\sqrt 3)<1/10\) by differentiation and, by concavity,
\[
 \phi(z)+\phi(t)\le 2\phi(u/2)=u-\frac32u^2+\frac12u^3.
\]
Subtracting \(1/10+u-\frac32u^2+\frac12u^3\) from \(3/8-(11/10)(1/2-u)^2\) gives \(u(1/10+2u/5-u^2/2)\ge0\). This proves (6) in both cases. Averaging and using Jensen's inequality for the square shows
\[
 \frac1n\mathbb E\|V(X)\|^2\le\frac3{16}-\frac{11}{20}\Delta(C)^2. \tag{7}
\]

Set \(r=0.292365\), \(e_0=0.00946\) and assume \(R_4\ge r\). Choose a sequence of four-hash codes with rates tending to \(R_4\). Infinitely many of them must lie in one of two cases.

If \(\Delta(C)\le e_0\) along a subsequence, (5) ensures relative minimum distance at least the fixed \(\delta_0=0.565809 < 2(r-e_0)\) for all sufficiently large lengths. The first quaternary linear programming bound gives asymptotic rate at most \(h_2(\theta)+\theta\log_2 3\), where
\[
 \theta=\frac34-\frac{\delta_0}{2}
             -\frac12\sqrt{3\delta_0(1-\delta_0)}.
\]
The certificate verifies this upper bound is strictly below \(r\).

If \(\Delta(C)\ge e_0\) along a subsequence, apply (4) with \(A=3/16-(11/20)e_0^2\) by (7). Choose
\[
 a_1=0.0128983,\qquad a_2=0.000001974,\qquad d_1=0.000162,\qquad s=0.220156.
\]
Write \(P(u)=u(1+u)\), \(Q(u)=\sqrt{P(u)}/(1+2u)\), and \(w=(P(d_1)-P(a_2))/(P(a_1)-P(a_2))\). These are the level-one parameters of the spherical-code bound in OpenAI, Chapter 2, Theorem 1.2. The parameters satisfy \(a_1>d_1>a_2>0\), and the certificate verifies
\[
 1-\frac r{2A} < s < 2\big((1-w)Q(a_1)+wQ(a_2)\big),
 \qquad
 3\bigl(H_{\rm sph}(a_1)+H_{\rm sph}(a_2)-H_{\rm sph}(d_1)\bigr) < r .
\]
The first pair of inequalities permits the spherical conversion and the cited spherical bound at the fixed threshold \(s\). The second contradicts \(R_4\ge r\) by (4). Both cases are impossible.

## Verification

The proof uses the published Kabatiansky–Levenshtein bound for Claim 1 and the cited coding and spherical theorems for Claim 2. The arithmetic below uses rational interval endpoints throughout. For \(1\le z\le2\), the partial atanh series for \(\ln z\) at \(t=(z-1)/(z+1)\) is a lower bound. Its omitted tail, beginning at index \(N\), is at most \(2t^{2N+1}/((2N+1)(1-t^2))\) by a geometric series comparison. For other positive rationals scale by a power of two. A square root is enclosed by consecutive multiples of \(10^{-20}\) via an integer square root. The fixed inequalities, including all strict margins, are reproduced by running the following with Python 3.


```python
from fractions import Fraction as F
from math import isqrt


def ln_unit(z, terms=36):
    assert 1 <= z <= 2
    t = (z - 1) / (z + 1)
    lower = 2 * sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    remainder = 2 * t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return lower, lower + remainder


ln2_lower, ln2_upper = ln_unit(F(2))


def log2_interval(z):
    assert z > 0
    power = 0
    while z < 1:
        z *= 2
        power -= 1
    while z > 2:
        z /= 2
        power += 1
    lower, upper = ln_unit(z)
    return power + lower / ln2_upper, power + upper / ln2_lower


def sqrt_lower(z):
    scale = 10 ** 20
    return F(isqrt((z.numerator * scale ** 2) // z.denominator), scale)


def sph_entropy_interval(u):
    lo1, hi1 = log2_interval(1 + u)
    lo0, hi0 = log2_interval(u)
    return (1 + u) * lo1 - u * hi0, (1 + u) * hi1 - u * lo0


for b, rate in [(4, F("0.292516")), (5, F("0.554729"))]:
    budget_upper = F((b - 1) * (b - 2), b ** 2) * log2_interval(F(b - 2))[1]
    s_upper = 1 - rate / budget_upper
    assert 0 < s_upper < 1
    degree_upper = (1 / sqrt_lower(1 - s_upper ** 2) - 1) / 2
    upper = (b - 1) * sph_entropy_interval(degree_upper)[1]
    assert upper < rate
    print(b, "classical spherical upper at test rate", float(upper))

r, e0, delta0 = map(F, ("0.292365", "0.00946", "0.565809"))
assert delta0 < 2 * (r - e0)
theta_upper = F(3, 4) - (delta0 + sqrt_lower(3 * delta0 * (1 - delta0))) / 2
assert 0 < theta_upper < F(3, 4)
mrrw_upper = (
    -theta_upper * log2_interval(theta_upper)[0]
    - (1 - theta_upper) * log2_interval(1 - theta_upper)[0]
    + theta_upper * log2_interval(F(3))[1]
)
assert mrrw_upper < r
print("quaternary MRRW1 upper at fixed distance", float(mrrw_upper))

a1, a2, d1, s = map(F, ("0.0128983", "0.000001974", "0.000162", "0.220156"))
assert a1 > d1 > a2 > 0
A = F(3, 16) - F(11, 20) * e0 ** 2
assert 1 - r / (2 * A) < s


def quadratic(u):
    return u * (1 + u)


def q_lower(u):
    return sqrt_lower(quadratic(u)) / (1 + 2 * u)


w = (quadratic(d1) - quadratic(a2)) / (quadratic(a1) - quadratic(a2))
correlation_lower = 2 * ((1 - w) * q_lower(a1) + w * q_lower(a2))
assert s < correlation_lower
spherical_upper = 3 * (
    sph_entropy_interval(a1)[1]
    + sph_entropy_interval(a2)[1]
    - sph_entropy_interval(d1)[0]
)
assert spherical_upper < r
print("level-one spherical upper at fixed threshold", float(spherical_upper))
```

The displayed decimal rates in the claims are verified by the strict rational comparisons. The printed floating-point values are diagnostics. The frozen Lean statement \(R_4<6/19\) already has a kernel-checked proof in this repository. This attempt uses external theorems and has no new Lean formalization.

## Dead ends

The scalar Hamming-distance route (5) leaves the entire excess available to the closest pair even when the geometric radius decreases. The effect is large enough that the previously certified \(0.309011\) bound needs a separate posterior-coupling estimate. The weighted embedding avoids this scalar majorization for the spherical step. For an exactly uniform marginal, it specializes to the regular simplex embedding with \(A=3/16\) and squared distance \(d_H/2\). The spherical constraint then approaches equality at the root \(r_4\), so an improvement uniformly below that root from this reduction needs a stronger spherical theorem or another property of the code. Claim 2 uses both. Neither reduction closes the gap to the repository's best lower bound \(0.0509081\).

## Novelty check

I read the DGR accepted journal manuscript and checked the fixed-pair cover and minimum-Hamming-distance approach. Its Theorem 6 gives the outward-rounded upper bound \(0.31478\), while the abstract and the numerical discussion following Eq. (24) quote \(0.31477\) to nearest. The problem entry and the 2026-12-01 audit focus on \(6/19\). The manuscript in this repository cites DGR's abstract value. Della Fiore–Costa–Dalai generalize DGR to \((b,k)\) and show non-sharpness for \((b,4)\) with \(b>4\). The repository's noisy posterior proof explicitly uses the maximum complement mass to reduce to Hamming distance and gives the upper bounds \(0.309011\) at \(b=4\) and \(0.560794\) at \(b=5\). It does not take the pair-dependent Euclidean distance in (2). I searched for perfect hashing and the 4/3 channel with “spherical codes,” “Kabatiansky–Levenshtein,” and “weighted distance,” and found the coding-theory bounds used here without a source applying this embedding to the four-hash converse. The improvement over the published and repository bounds appears new given these searches.

On the lower-bound side, Xing–Yuan, Corollary 3.6, and Li–Shi, Table 3, give \(0.0495860874\) at \(q=4\). The latter's structural obstruction concerns the growth of the alphabet and the improvement achievable by short pairwise-uniform codes. Yuan–Zhu's November 2026 preprint additionally uses list-recovery concatenation for trifference. I found no corresponding improvement of the four-symbol value over the earlier repository partial-spread construction. For the spherical component, I checked OpenAI's explicit finite-level parameters against Chapter 2, Theorem 1.2. Salmon's later Theorem 1.1 gives the exact asymptotic spherical Delsarte exponent, with a small further possible refinement near the angle used here. Claim 2 uses the explicit rational parameters above.

## References

- M. Dalai, V. Guruswami, and J. Radhakrishnan, [An improved bound on the zero-error list-decoding capacity of the 4/3 channel](https://iris.unibs.it/bitstream/11379/527862/7/DGR-TIT-accepted.pdf), accepted journal manuscript, *IEEE Trans. Inf. Theory* 66(2), 749–756, 2020.
- S. Della Fiore, S. Costa, and M. Dalai, [Improved bounds for \((b,k)\)-hashing](https://arxiv.org/abs/2012.00620), *IEEE Trans. Inf. Theory* 68(8), 4983–4997, 2022.
- G. A. Kabatiansky and V. I. Levenshtein, [On bounds for packings on a sphere and in space](https://www.mathnet.ru/eng/ppi1518), Theorem 4, *Problems Inform. Transmission* 14(1), 1–17, 1978. See also H. Cohn and Y. Zhao, [Sphere packing bounds via spherical codes](https://arxiv.org/pdf/1212.5966), Eq. (2.6).
- A. Chailloux and T. Debris-Alazard, [New solutions to Delsarte's dual linear programs](https://arxiv.org/abs/2405.07666), Theorem 4, *IEEE Trans. Inf. Theory* 71(1), 297–316, 2025.
- OpenAI, [Ten advances in mathematics and theoretical computer science](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 2, Theorem 1.2, 2026.
- A. Salmon, [The rate of the Delsarte bound for binary codes and spheres](https://arxiv.org/abs/2610.21263), Theorem 1.1, 2026 preprint.
- C. Xing and C. Yuan, [Beating the probabilistic lower bound on \(q\)-perfect hashing](https://arxiv.org/abs/1908.08792), *Combinatorica* 43, 347–366, 2023.
- S. Li and M. Shi, [The probabilistic bound for perfect hashing is sharp only for binary alphabets](https://arxiv.org/abs/2611.08230), 2026 preprint.
- C. Yuan and R. Zhu, [Improving the trifference lower bound via non-perfect hashing](https://arxiv.org/abs/2611.11262v2), 2026 preprint.
- Earlier attempts: [posterior coupling and constructions](2026-12-01-gemini-4-neon-bounds-and-constructions.md), [audit](2026-12-01-claude-audit.md), [additive inner codes](2026-12-01-claude-opus-5-5-additive-inner-codes.md), and [partial-spread enumeration](2026-12-02-codex-open-codes.md).
