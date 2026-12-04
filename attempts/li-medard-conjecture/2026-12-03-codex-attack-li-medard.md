---
problem: li-medard-conjecture
date: 2026-12-03
attempter: codex-attack-li-medard
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I independently certified the high-correlation scalar comparison in Lei
Yu's proof of one-sided $7/8$-stability. This supplies the remaining
replayable finite comparisons needed in the paper alongside the earlier
low-correlation audit and the Hellinger input. The same comparison gives
a quantitative concave-moment deficit at every fixed high correlation.

## Approach

The frozen statement is the one-sided inequality with exponents in
$(1,2]$. I followed the direct proof chain in Yu's arXiv v1. The earlier
attempt independently checked the necessary scalar inequalities at low
correlation. At high correlation, I started with Yu's three kernel
polynomials and reconstructed the sign checks in Appendices E and F
without the Mathematica supplement. I also replayed the earlier audit of
OpenAI's asymmetric Hellinger input against the pinned source.

## Claims

1. **[proved]** The positivity and shape inequalities used in Lemmas 5
   and 6 of Yu's arXiv:2611.00868v1 hold on the three stated kernel bands.
   In combination with the previous independent checks of the cited
   asymmetric Hellinger input and the low-correlation proof, the audited
   argument yields the mathematical inequality in the frozen statement.
   No Lean proof is supplied here.
2. **[proved]** Let $\rho_{\mathrm H}=\sqrt{184}/25$ and let
   $J\subseteq[\rho_{\mathrm H},1)$ be any compact interval. There is a
   constant $C_J>0$ independent of dimension such that every balanced
   Boolean $f$ and $\rho\in J$ obey
   $$\mathbb E (T_\rho f)^{7/8}-M_{7/8}(\rho)
    \ge C_J\rho^2(1-\rho^2)^2
            \left(\sum_{|S|\ge2}\widehat{(2f-1)}(S)^2\right)^2.$$

## Details

### High-correlation verification

The checker below verifies enough exact identities and signs to prove
the high-correlation comparison. In Appendix E it reconstructs the
symmetric substitution using $z=(p/(1-p))^{1/8}$ and $w=z+z^{-1}$, the
positive expansion in $w-2$, and the quintic endpoint and derivative
checks. These certify $0<d_\rho<c_\rho$. The contact equations can be
checked directly by differentiating $K(t)=(2t-1)M(t)$. At the reflected
contacts the derivatives of $K$ coincide, and
$K(1-p)-K(p)-(1-2p)K'(p)=(1-2p)^2M'(p)$. The symmetric and
antisymmetric value and derivative equations then give the four
coefficients of the minorant. Strict concavity of $H'$ gives positivity
of the numerator of $d_\rho$ by the trapezoid inequality.

In Appendix F I constructed the numerator of $T_j(h)$ from the
denominator $D(h)=1+h\lambda_j(h)$. Positive coefficients in the basis
$h^k(1-h)^{10-k}$ prove $R_j'>0$. For the left-half derivative sign,
put $h=2y/(1+y^2)$ and write $R_j(y)=N_R/D_y^3$. The code constructs
the unreduced numerator of $f_{1,j}$ over the positive denominator
$4y(1+y^2)D_y^4$ and divides out its factor $y^2$. The resulting degree
24 polynomials have strictly positive coefficients in the basis
$y^k(1-y)^{24-k}$. This verifies the needed inequality directly, with
no use of a CAS for expression reduction or of the paper's coefficient
vectors. Finally the checker reconstructs the curvature polynomial
$D_j^5(3-T_j')$, verifies the normalized bounds on all 48 coefficients,
and checks the central cubic identity. These give the sign changes of
$W_\vartheta'$ in Lemma 6. The exact band overlap is
$(543/1000)^2>184/625$.

For clarity, strict unimodality and the two double contacts yield two
distinct zeros of the residual's second derivative inside $(p,1-p)$,
with signs $+,-,+$. The residual is positive outside the contacts by
strict convexity on the outer intervals. Between the two zeros its
concavity places it above the chord of its positive values at those
zeros. This gives the asserted global minorant. Since $|R|<1$, both
oriented kernels are concave, so coordinate sorting applies to the
cited Hellinger inequality in each orientation. Averaging the minorant
then proves the one-sided lower bound for $7/8$ over the high band.
The exact low-correlation replay and overlap give the base exponent at
every $0<\rho<1$. The two-contact power transfer in the December 2
attempt then gives every $1<q<2$. Parseval treats $q=2$.

### Quantitative deficit

For each fixed correlation, the residual $E(t)$ of Yu's minorant is
strictly positive away from $\{p,1-p\}$ and its second derivative is
positive at both contacts. Hence
$$E(t)\ge c(\rho)\operatorname{dist}(t,\{p,1-p\})^2$$
on the whole closed interval. Indeed, the quotient extends by the
positive second-order coefficient at the contacts and has positive
minimum. On any compact $J$ as in Claim 2 this minimum is uniformly
positive. Apply continuity in $t,\rho$ separately on the closed part of
each kernel band intersecting $J$. At a shared band endpoint either
kernel has double contacts and positive curvature. Taking the minimum
over these finitely many compact pieces gives a constant $c_J>0$.

In the average of the minorant, the two oriented Hellinger gaps are
nonnegative. With $U=T_\rho(2f-1)$ and $W_{\ge2}$ the Fourier weight
in Claim 2, the squared-distance term satisfies
$$\begin{aligned}
\mathbb E\operatorname{dist}(1-T_\rho f,\{p,1-p\})^2
 &=\tfrac14\mathbb E(|U|-\rho)^2\\
 &\ge\tfrac14(\rho-\sqrt{\mathbb E U^2})^2\\
 &\ge\rho^2(1-\rho^2)^2W_{\ge2}^2/16.
\end{aligned}$$
The last step uses $\rho^2-\mathbb E U^2\ge
\rho^2(1-\rho^2)W_{\ge2}$ from Parseval and divides by
$\rho+\sqrt{\mathbb E U^2}\le2\rho$. The kernel $H$ is the normalized
power residual with prefactor $8$, so Claim 2 follows with $C_J=c_J/128$.

## Verification

The independent high-correlation checker uses Python's standard library and
exact rational polynomial coefficients. Its positive-coefficient checks are
on whole intervals. The Hellinger checkers
`identity_checks.py`, `run_pair_all.py`, and
`profile_base_certificate.py` under `code/oai_prop35/` also passed on replay.
They use NumPy and mpmath for the interval and spot checks and certify all 21
pair regions with 651,295 leaf boxes, all 17 profiles and all base-case
intervals used by Proposition 3.5. The cited OpenAI PDF at the pinned revision
matches SHA-256
`cc0bdb9cca4c6ab467288c435beeab2e3ff69a851d45a125998c38f96785029b`.
The earlier exact low-correlation Python block passed on replay as well.

```python
from fractions import Fraction as Q
from math import comb

class P:
    def __init__(self, *coeff):
        self.c = tuple(map(Q, coeff))
        while len(self.c) > 1 and self.c[-1] == 0:
            self.c = self.c[:-1]

    def __getitem__(self, i):
        return self.c[i] if i < len(self.c) else Q(0)

    @staticmethod
    def cast(x):
        return x if isinstance(x, P) else P(x)

    def __add__(self, x):
        x = P.cast(x)
        return P(*(self[i] + x[i] for i in range(max(len(self.c),len(x.c)))))

    __radd__ = __add__

    def __neg__(self):
        return P(*(-i for i in self.c))

    def __sub__(self, x):
        return self + (-P.cast(x))

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        x = P.cast(x)
        result = [Q(0)]*(len(self.c)+len(x.c)-1)
        for i,a in enumerate(self.c):
            for j,b in enumerate(x.c):
                result[i+j] += a*b
        return P(*result)

    __rmul__ = __mul__

    def __pow__(self, n):
        result = P(1)
        for i in range(n):
            result *= self
        return result

    def derivative(self):
        return P(*(i*x for i,x in enumerate(self.c) if i), 0)

    def __call__(self, x):
        return sum(a*x**i for i,a in enumerate(self.c))

    def divide_x(self, n=1):
        assert not any(self.c[:n])
        return P(*self.c[n:])

def bernstein_unnormalized(poly, n=None):
    n = len(poly.c)-1 if n is None else n
    assert n >= len(poly.c)-1
    return [sum(poly[j]*comb(n-j,k-j) for j in range(k+1)) for k in range(n+1)]

h=P(0,1)
z=2+h
H=z**4-4*z**2+2
J=7*z**3+12*z**2-6*z-8
K=7*(z+2)*z**2*(z*z-2)**2
difference=6*H*(K-H*J)-23*H*J+6*J
assert difference.c == (0,0,29808,103592,148396,115322,53774,15571,2760,276,12)

# Independent reciprocity identities underlying Xi = H J/K.
z=h
S=1+z**2
assert (S**4-4*z*z*S**2+2*z**4).c == (z**8+1).c
J_z=7*S**3+12*z*S**2-6*z*z*S-8*z**3
assert J_z.c == (7,12,15,16,15,12,7)
assert (J_z*(1-z)**3).c == (7*(1-z**8)*(1+z)+16*(z**8-z)).c
K_z=7*(S+2*z)*S**2*(S**2-2*z*z)**2
assert K_z.c == (7*(z+1)**2*S**2*(z**4+1)**2).c

# Central-interval derivative comparison with x = 3u/5.
x=Q(3,5)*h
left=39-66*x-105*x*x+192*x**3
right=39*(1-h)**3+Q(387,5)*h*(1-h)**2+Q(384,125)*h**3
assert left.c == right.c
assert (48*(1-h)**2-15*(1+h)**2-72*(1-h*h)).c == (-39,-126,105)

rows=[
    (Q(47,50),-Q(11,25),Q(3,10),Q(4,25)),
    (Q(443,500),-Q(199,500),Q(1,4),Q(3,10)),
    (Q(421,500),-Q(67,200),Q(9,50),Q(21,25)),
]
bounds=list(map(Q,(1,-7,14,-16,-13,0,-13,0,0,'-11/10',0,'-3/100',0,'-1/500',0,'-1/20000')))
assert bounds[2]+sum(bounds[i]/5**(i-2) for i in range(3,16)) > Q(41,4)
assert Q(-7)+Q(41,2)/5<0 and 1-Q(7,5)+Q(41,100)==Q(1,100)
for l,u,v,end in rows:
    assert l+u>0 and u+2*v<=Q(4,25)
    kernel=P(l,u,v)
    D=1+h*kernel
    dD=D.derivative()
    E=((1+Q(23,12)*h-Q(1,4)*h*h)*(1-h*h*kernel.derivative())-D*D).divide_x()
    assert E[1] > 0 and 6*E[3]+24*E[4]<0 and E[5]<0
    assert min(E[0],E(end)) > 0

    A=D-h*dD
    B=(1+2*h*h)*A*D-(1-h*h)*h*(A.derivative()*D-2*A*dD)
    N=B*D-(1-h*h)*(B.derivative()*D-3*B*dD).divide_x()
    T_coeff=bernstein_unnormalized(N,10)
    assert min(T_coeff)>0
    assert B[0]==1

    # Substitute h=2y/(1+y^2); denominator sign stays positive.
    e=1+h*h
    Dy=e**3+2*l*h*e**2+4*u*h*h*e+8*v*h**3
    assert Dy.c == (1,2*l,3+4*u,4*l+8*v,3+4*u,2*l,1)
    assert min(Dy.c)>0
    assert len(B.c)<=9
    Rnum=(h*h-1)*sum(B[j]*(2*h)**j*e**(8-j) for j in range(len(B.c)))
    D3=Dy**3
    f1_num=3*(4-h*h)*(D3+Rnum)*Dy-4*h*e*(Rnum.derivative()*Dy-3*Rnum*Dy.derivative())
    f1_coeff=bernstein_unnormalized(f1_num.divide_x(2))
    print('E endpoints',E[0],E(end),'F1-degree', len(f1_coeff)-1, 'F1-min',min(f1_coeff))
    assert min(f1_coeff)>0

    Pc=3*D**5-D*N.derivative()+4*dD*N
    at_one=Pc(Q(1))
    assert at_one>70
    shifted=[(-1)**k*sum(Pc[j]*comb(j,k) for j in range(k,16))/at_one for k in range(16)]
    assert all(actual>=expected for actual,expected in zip(shifted,bounds))

assert (Q(543,1000))**2 > Q(184,625)
```

## Dead ends

A direct $7/8$ proof from the second moment alone does not apply:
the interpolating remainder has two contact values and its curvature
changes sign twice. The averaged minorant needs both asymmetric Hellinger
inequalities, which the scalar audit cannot replace. The argument here does
not lower Yu's base exponent toward the $1/2$-stability conjecture, and the
quantitative constant is stated on compact correlation intervals.

## References and novelty check

- J. Li and M. Médard, *Boolean Functions: Noise Stability, Non-Interactive
  Correlation Distillation, and Mutual Information*, IEEE Trans. Inf.
  Theory 67(2), 778–789 (2021), Conjecture 4.4. [Author's version](https://arxiv.org/html/1801.04462).
- L. Yu, *Noise Stability on the Hypercube: Order $7/8$* (2026), the
  original source for the full proof and for the scalar checks.
  [arXiv v1](https://arxiv.org/html/2611.00868v1).
- OpenAI, *Hellinger Contraction with Arbitrary Boolean Output Bias*,
  September 24, 2026, Proposition 3.5. I compared the kernel values,
  ranges, and balance normalization with the pinned PDF.
  [Pinned author PDF](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Hellinger-contraction-with-arbitrary-Boolean-output-bias-September-24-2026/main.pdf).
- Prior attempts [status survey](2026-11-27-antigravity-resolution-survey.md),
  [proof and exponent-transfer review](2026-11-28-claude-opus-5-5-yu-verification.md),
  [Hellinger check](2026-11-28-claude-opus-5-5-hellinger-prop35-recheck.md),
  [quantitative exponent transfer](2026-12-02-codex-open-entropy.md), and
  [low-correlation recheck](2026-12-03-codex-wave-li-medard.md).

I searched for an independent high-correlation certificate and updates to
Yu's preprint. The high-correlation theorem is Yu's. The independent
rational reconstruction and the quantitative high-correlation deficit are
the additions here.
