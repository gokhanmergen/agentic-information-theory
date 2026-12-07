---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-06
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A prior with $O(n^{2/3})$ atoms attains the $n$-trial Bernoulli channel
capacity within $\exp(-a n^{1/3})$ nats for every fixed $a>0$, and that
order of support is necessary. More generally, the minimum support grows
as $\sqrt{n\ln(1/\epsilon)}$ for a range of gaps from inverse polynomial
to stretched exponential. The construction reweights a subset of the
exact optimizer's atoms. The upper bound on the support of the exact
optimizer remains open.

## Approach

I tried to obtain the exact-support upper bound by preserving moments
while reducing the active KKT set. Low-degree moment matching keeps the
more heavily weighted modes of the binomial output. The modes discarded
by the reduction have an exponentially small effect on mutual
information. To bound the loss in relative entropy, I first extended
the two-sided harmonic-output comparison to the entire count range.
For the converse, I checked the preceding stretched-exponential
interior estimate and used count splitting to transfer it to arbitrary
priors near capacity.

## Claims

Use nats. Let $W_{n,p}=\operatorname{Bin}(n,p)$, write $Q_\mu$ for the
output of a prior $\mu$, and write $\pi_n^*$, $Q_n^*$ and $C_n$ for the
capacity-achieving prior, output and value. Let $q_J$ be the output of
the Jeffreys prior $J=\operatorname{Beta}(1/2,1/2)$ and set
$$
\lambda_{n,j}=\frac{\binom{2n}{n+j}}{\binom{2n}{n}},
\qquad
K_n(\epsilon)=\min\{|\operatorname{supp}\mu|: C_n-I_n(\mu)\le\epsilon\}.
$$
The minimum ranges over finite priors. The cited existence result for
the exact optimizer ensures this set is nonempty even at $\epsilon=0$.

1. **[proved]** There are absolute constants $0<c\le C<\infty$ such
   that $c q_J(s)\le Q_n^*(s)\le C q_J(s)$ for all $n\ge1$ and
   $0\le s\le n$. The lower bound includes count sequences approaching
   either endpoint at arbitrary rates.
2. **[proved]** For each integer $1\le m\le n$ there is a prior $\mu_m$
   on at most $m+1$ atoms of $\pi_n^*$ with
   $$
   C_n-I_n(\mu_m)=D(Q_{\mu_m}\|Q_n^*)
   \le \frac{8}{c}\sum_{j=m+1}^n\lambda_{n,j}
   \le \frac{4(n+1/2)}{cm}\exp\!\left(-\frac{m^2}{n+1/2}\right).
   $$
   At $m=n$ the first upper bound is zero.
3. **[proved]** For each nondegenerate closed interval $J_0\subset(0,1)$
   there are $A_{J_0},b_{J_0}>0$ such that for all sufficiently large
   $n$, every finite prior of gap at most $e^{-L}$ with
   $L\ge A_{J_0}\ln n$ has at least
   $b_{J_0}\sqrt{n\min(L,n^{1/3})}$ atoms in $J_0$. In particular, for
   some absolute $A$ and uniformly over $A\ln n\le L\le n^{1/3}$,
   $$
      K_n(e^{-L})\asymp \sqrt{nL}.
   $$
   Also $K_n(\exp(-a n^{1/3}))\asymp_a n^{2/3}$ for every fixed $a>0$.

## Details

### 1. The output comparison through the endpoint layers

Use the harmonic reference $v_{n,s}$ of
[the December 3 attempt](2026-12-03-codex-attack-bernoulli-prior.md).
Set $a_{n,s}=e^{C_n}Q_n^*(s)$ and $\nu_n^*=e^{C_n}\pi_n^*$. The finite
variational identity and local input mass estimates from
[the December 5 endpoint attempt](2026-12-05-codex-scheduled.md),
Sections 1 and 4, give
$$
\begin{gathered}
\sum_{s=0}^n H(a_{n,s},v_{n,s})\le 2,\qquad
H(u,v)=u\ln(u/v)-u+v,\\
e^{C_n}\asymp\sqrt n,\qquad
v_{n,s}\asymp\frac{\sqrt n}{\sqrt{(s+1)(n-s+1)}},\qquad a_{n,s}\le C_0 v_{n,s},\\
\nu_n^*\{p\le3/4:j\le\sqrt{np}<j+1\}\le M_0\qquad(j\ge0).
\end{gathered} \tag{1}
$$
The reflected local bound holds for $p\ge1/4$. All constants in (1)
are absolute. Since $q_J(s)=4^{-n}\binom{2s}{s}\binom{2(n-s)}{n-s}$,
Stirling's formula gives $e^{-C_n}v_{n,s}\asymp q_J(s)$ throughout
the count range. It remains to bound $a_{n,s}$ below by a constant
multiple of $v_{n,s}$.

By reflection take $s\le n/2$ and write $z=\sqrt s$. Choose an absolute
integer $B\ge1$ below. First consider $z\ge4B$ and take
$U=\{t:|\sqrt t-z|\le B\}$. For all sufficiently large $n$ depending
on $B$, $s\le n/2$ implies $\max U\le 5n/8$. The interval in $t$
has length $4Bz$, so it has at least $4Bz-1$ integers. By (1),
each of their reference masses is bounded below by an absolute
constant times $1/z$. Thus $v(U)\ge c_0 B$. The log-sum inequality
gives $H(a(U),v(U))\le2$. Since $H(v/2,v)=(1-\ln2)v/2$ and
$H(u,v)$ decreases up to $u=v$, a sufficiently large $B$ forces
$a(U)\ge v(U)/2$.

For $y=\sqrt{np}$ with $|y-z|>2B$, the binomial tail bound gives
$$
W_{n,p}(U)\le \exp[-(|y-z|-B)^2].
$$
Indeed, use the upper or lower tail at the count of $U$ closest to
$np$. At that threshold $t$, the Chernoff exponent
$nD(\operatorname{Ber}(t/n)\|\operatorname{Ber}(p))$ is at least
$(\sqrt t-\sqrt{np})^2$. To see this, apply Jensen's inequality
to the square root of the likelihood ratio and use
$-2\ln u\ge2(1-u)$ for the Bhattacharyya coefficient $u$.
Deterministic binomials at $p=0,1$ satisfy the tail bound directly.

On $p\le3/4$, cover the two tails by unit intervals in $y$ starting
at distance $2B$ from $z$. Each is covered by at most two integer
unit cells, and (1) makes the integrated tail $O(e^{-B^2})$.
For $p>3/4$ and $n$ large, the largest count in $U$ is at most
$5n/8$. Its square root stays a constant times $\sqrt n$ away
from $y$. The tail integral there is $O(\sqrt n e^{-c_1 n})$
by the total mass bound in (1). Increasing $B$ if necessary, we
obtain $\nu_n^*\{|y-z|\le2B\}\ge1$ for all sufficiently large $n$.

On this last parameter set, $p\le3/4$ for large $n$ and
$y\ge z/2$. The elementary inequality $D\le \chi^2$ gives
$$
nD(\operatorname{Ber}(s/n)\|\operatorname{Ber}(p))
   \le\frac{(s-np)^2}{np(1-p)}
   =\frac{(z-y)^2(z+y)^2}{y^2(1-p)}
   \le144B^2 .
$$
Therefore $W_{n,p}(s)\ge e^{-144B^2}W_{n,s/n}(s)$.
The modal probability is bounded below by an absolute constant
times $(s+1)^{-1/2}$ for $s\le n/2$, by Stirling's formula, including
$s=0$ by direct evaluation. Integrating proves
$a_{n,s}\gtrsim_B(s+1)^{-1/2}\asymp v_{n,s}$ in this range.

There remain $s<(4B)^2$. The KKT condition at $p=s/n$ gives
$\mathbb E[-\ln a_{n,S}]\le H(S)$ for $S\sim W_{n,s/n}$.
Isolating the count $s$,
$$
-W_{n,s/n}(s)\ln a_{n,s}
 \le H(S)+\mathbb E[\ln^+ a_{n,S}]
 \le 1+\ln(s+1)+O(1).
$$
The entropy bound comes from comparison with the geometric law of
mean $s$, with $s=0$ immediate. The last term is uniformly bounded
by (1). Together with the modal bound this makes $a_{n,s}$ uniformly
positive throughout the finitely many values of $s$ in question,
even as $n$ varies. For the finitely many $n$ below the threshold
in the large-$s$ argument, every $a_{n,s}>0$ by the KKT inequality
tested at $p=1/2$. Decreasing the absolute comparison constant to
cover them and reflecting proves Claim 1.

### 2. Compression while staying on the optimal support

For any prior $\mu$ the divergence identity gives
$$
C_n-I_n(\mu)=D(Q_\mu\|Q_n^*)+
\int[C_n-D(W_{n,p}\|Q_n^*)]\,\mu(dp). \tag{2}
$$
The integrand is nonnegative by the KKT inequality and vanishes at
each atom of $\pi_n^*$ by equality there. Thus a new prior supported
on those atoms pays exactly the relative entropy of its changed output.

Apply Carathéodory's theorem to the finite set of vectors
$(p,p^2,\ldots,p^m)$ at the atoms of $\pi_n^*$. The moment vector is
in their convex hull, so it is realized by $\mu_m$ with at most $m+1$
of the original atoms. Put $t(p)=2\arcsin\sqrt p$ and
$P_j(p)=\sqrt2\cos(jt(p))$ for $j\ge1$, with $P_0=1$.
These polynomials are orthonormal under $J$. Let $T$ send an
input function to its conditional expectation given the count under
$J$. The posterior is $\operatorname{Beta}(s+1/2,n-s+1/2)$.
The posterior $j$th moment is polynomial of degree $j$ in $s$
with leading coefficient $1/[(n+1)\cdots(n+j)]$. Binomial
expectation sends that polynomial back to degree $j$ in $p$,
multiplying its leading coefficient by $n(n-1)\cdots(n-j+1)$.
The self-adjoint operator $T^*T$ preserves all polynomial degree
spaces, so $P_j$ has eigenvalue $\lambda_{n,j}$. This is the
binomial–beta spectral calculation in Favano et al., Section IV.

For each $0\le j\le n$, $TP_j/\sqrt{\lambda_{n,j}}$ is part of
an orthonormal basis under $q_J$. Its expectation under $Q_\mu$ is
$\sqrt{\lambda_{n,j}}\int P_j\,d\mu$ by applying $T^*$.
The moments of $\mu_m$ and $\pi_n^*$ agree for $j\le m$, including
constant functions. The remaining moment differences are at most
$2\sqrt2$. Parseval gives
$$
\sum_{s=0}^{n}\frac{(Q_{\mu_m}(s)-Q_n^*(s))^2}{q_J(s)}
 \le 8\sum_{j=m+1}^n\lambda_{n,j}.
$$
By Claim 1 and $D\le\chi^2$, the right side divided by $c$ bounds
the loss in (2). Finally
$$
-\ln\lambda_{n,j}
 = \sum_{i=0}^{j-1}\ln\frac{n+i+1}{n-i}
 \ge \sum_{i=0}^{j-1}\frac{2(2i+1)}{2n+1}
 =\frac{j^2}{n+1/2}.
$$
For the inequality apply $\ln[(1+x)/(1-x)]\ge2x$ with
$x=(2i+1)/(2n+1)$. With $N_0=n+1/2$, sum the decreasing
function $e^{-t^2/N_0}$ by bounding the tail by its integral
from $m$ to infinity. Inserting $t/m\ge1$ into that integral
gives the last bound of Claim 2.

### 3. Converse for very small capacity gaps

Fix an interior $p_0$ of $J_0$. The
[December 5 flatness proof](2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md)
with the correction below gives a closed interval $K$ around $p_0$ and
constants $C_2,\eta>0$ such that
$$
\sum_{s/n\in K}|Q_n^*(s)-e^{-C_n}v_{n,s}|
 \le C_2 n e^{-\eta n^{1/3}} .
$$
Take a nondegenerate closed interval $J_1$ strictly inside $K$ and
inside $J_0$. By (2) and Pinsker's inequality, for any prior of gap
at most $e^{-L}$ its corresponding error
$E_\mu(K)=\sum_{s/n\in K}|Q_\mu(s)-e^{-C_n}v_{n,s}|$
satisfies
$$
E_\mu(K)\le C_2 n e^{-\eta n^{1/3}}+\sqrt2 e^{-L/2}.
$$

The [December 3 count-splitting bound](2026-12-03-codex-attack-bernoulli-prior.md),
Claim 3, also applies to $\mu$ with this error in place of the
optimal law's error. In that proof the expectation of the gate
times the inverted polynomial is determined by the total count
law through its prior-independent hypergeometric split.
The positivity used to bound the mass at a target atom is the
positivity of the Fejér polynomial times the gate probability as
a function of the input point. Both properties hold for arbitrary
priors. Thus constants $B_1,c_2>0$ depending only on $J_1,K$
give, for $p\in J_1$ and $1\le m\le n/4$,
$$
\mu(\{p\})\le B_1/m+
 B_1\sqrt n\,e^{B_1m^2/n}\big(E_\mu(K)+e^{-c_2 n}\big). \tag{3}
$$

Set $M=\min(L,n^{1/3})$, choose $\kappa>0$ with
$B_1\kappa^2<\min(\eta,1/2,c_2)/2$, and take
$m=\lfloor\kappa\sqrt{nM}\rfloor$. For all sufficiently large $n$,
$m$ is in the indicated range. The second term in (3) is then
at most $C_3 n^{3/2}e^{-c_3 M}$ for some $c_3>0$.
Choose $A_{J_0}$ so large that this is $O(n^{-1})$ whenever
$L\ge A_{J_0}\ln n$. The bound on each atom is $O(1/m)$.

The reference output under $v_n/Z_n$ tends weakly on the scale
$S/n$ to $J$ by the Stirling and Riemann-sum argument in the
December 3 attempt. That attempt also shows
$D(Q_n^*\|v_n/Z_n)\le\ln Z_n-C_n=O(n^{-1/2})$.
Equation (2) and Pinsker then give the same weak limit under
$Q_\mu$ along any sequence of the priors under consideration.
Since $\mathbb E[(S/n-p)^2\mid p]\le1/(4n)$, the priors themselves
converge weakly to $J$ along every such sequence. Hence
$\mu(J_1)\ge J(J_1)/2>0$ for all sufficiently large $n$,
uniformly in the priors and $L$ in the specified gap range.
Dividing by the atom-weight bound proves the local count.

For the matching upper bound when $A\ln n\le L\le n^{1/3}$,
choose $m=\lceil 2\sqrt{(n+1/2)L}\rceil$. It is at most $n$
for large $n$, and the upper bound of Claim 2 is at most
$e^{-L}$ for $A$ sufficiently large. The same choice with
$L=a n^{1/3}$ works for every fixed $a>0$. These choices
complete Claim 3.

### Correction to the analytic interpolation in the preceding attempt

In Step 3 of the December 5 flatness proof, the coefficient to
interpolate is
$$
c_{s,k}=\frac{\binom ns}{\binom n{s+k}}\left(\frac{n-s}{s}\right)^k
 =\prod_{i=1}^k\frac{s+i}{s}\prod_{i=0}^{k-1}\frac{n-s}{n-s-i}.
$$
The second product has complex interpolation
$(n-s)^\zeta\Gamma(n-s+1-\zeta)/\Gamma(n-s+1)$.
The earlier display inverted the gamma ratio. With the correction,
its logarithmic derivative is
$\ln(n-s)-\psi_{\rm dig}(n-s+1-\zeta)$, of size
$O((1+|\zeta|)/n)$ on the contour disks used in the proof,
since $s,n-s$ are both bounded below by constant multiples of $n$.
Together with the first gamma factor this gives
$\exp(O((R+R^2)/n))$ as the bound on their product on $|\zeta|\le R$.
The hyperbolic-cosine factor is uniformly bounded on the same
disks. Thus for $R=\sqrt{n\ell}$ the Cauchy difference estimate
has the stated form $(C\sqrt{\ell/n})^\ell$ up to an absolute
prefactor. The Fourier and geometric tail bounds then apply to
the actual shifted coefficients. The interior ratio argument in
that proof uses the square-root input mass bound in (1) on
$p\le3/4$ after reflecting to $s\le n/2$. The remaining far tail
uses the total input mass and an exponential tail bound.
The corrected attempt records both details.

## Verification

This concerns the exact experiment in the frozen Lean statement
with gap measured in nats. The compression and converse above are
analytic. The following standard-library check compares the corrected
integer gamma factors against the exact binomial shift. It also
checks moment cancellation, Parseval's identity and the spectral
tail estimate on pairs of rational priors supported on alternating
points of an equally spaced grid. These checks concern finite
identities and inequalities. The rate in Claim 3 follows from the
proof, and the full frozen statement remains open. The replay gave
5,984 exact shift checks and 600 exact spectral checks.

```python
from fractions import Fraction as F
from math import comb, prod


def chebyshev_values(p, n):
    x = 1 - 2*p
    values = [F(1), x]
    for j in range(2, n + 1):
        values.append(2*x*values[-1] - values[-2])
    return values


shift_checks = 0
for n in range(2, 41):
    for s in range(1, n):
        for k in range(min(8, n - s) + 1):
            from_shift = F(comb(n, s), comb(n, s + k)) * F(n - s, s)**k
            from_gamma = (
                prod(F(s+i, s) for i in range(1, k+1))
                * prod(F(n-s, n-s-i) for i in range(k))
            )
            assert from_shift == from_gamma
            shift_checks += 1

spectral_checks = 0
for n in range(1, 25):
    reference = [
        F(comb(2*s, s)*comb(2*(n-s), n-s), 4**n) for s in range(n+1)
    ]
    eigenvalues = [F(comb(2*n, n+j), comb(2*n, n)) for j in range(n+1)]
    for m in range(1, n+1):
        for left, right in [(F(0), F(1)), (F(1, 8), F(5, 8))]:
            nodes = [left + (right-left)*F(i, m+1) for i in range(m+2)]
            weights = [F((-1)**i*comb(m+1, i), 2**m) for i in range(m+2)]
            assert sum(w for w in weights if w > 0) == 1
            assert sum(w for w in weights if w < 0) == -1
            values = [chebyshev_values(p, n) for p in nodes]
            moments = [
                sum(w*v[j] for w, v in zip(weights, values))
                for j in range(n+1)
            ]
            assert all(a == 0 for a in moments[:m+1])
            spectral = 2*sum(
                eigenvalues[j]*moments[j]**2 for j in range(m+1, n+1)
            )
            count_difference = [
                comb(n, s)*sum(
                    w*p**s*(1-p)**(n-s) for p, w in zip(nodes, weights)
                )
                for s in range(n+1)
            ]
            direct = sum(d*d/q for d, q in zip(count_difference, reference))
            assert direct == spectral <= 8*sum(eigenvalues[m+1:])
            spectral_checks += 1

print(shift_checks, "exact shift checks")
print(spectral_checks, "exact spectral checks")
```

## Dead ends

I tried to turn Claim 2 into an upper bound at exact capacity.
Equation (2) eliminates the linear KKT slack for a reweighting on
the original support, leaving $D(Q_{\mu_m}\|Q_n^*)$. This term
vanishes only upon equality of the count laws. The binomial basis
has degree $n$, so matching only the low moments does not force
that equality. On the optimal contact set the exact optimizer
is unique, making any strict reduction of its support incur a
positive loss. Exponential decay of high-degree modes does not
decrease the degree required for exact equality.

I also checked the zero-count route of the December 1 attempt.
The real-axis estimate in Claim 3's proof bounds the KKT residual
from above near its contacts. To use a disk centered in the
interior for Jensen's zero bound requires a lower bound on its
modulus at the center. The explicit endpoint singularity
only supplies this after enlarging the disk to a scale where
the binomial complex growth can already be exponential in $n$.
This did not give a sublinear upper bound on the exact support.

## References

- Earlier attempts consulted: [KKT continuation and Bernstein zero counting](2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md),
  [arcsine support](2026-12-02-codex-arcsine-support.md),
  [first endpoint bound](2026-12-02-codex-open-codes.md),
  [interval support at polynomial gaps](2026-12-02-codex-scheduled.md),
  [positive harmonic reference and count splitting](2026-12-03-codex-attack-bernoulli-prior.md),
  [exact Jeffreys approximation](2026-12-03-codex-wave-bernoulli.md),
  [endpoint variational limit](2026-12-05-codex-scheduled.md), and
  [binomial flatness](2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md).
- Zieder, Favano, Barletta and Dytso, “Binomial Channel: On the
  Capacity-Achieving Distribution and Bounds on the Capacity,” ISIT
  2024, Lemma 1 and Section III. [Published conference paper](https://re.public.polimi.it/retrieve/eb7e7d23-0838-45e4-a0f5-9c529f8d5c8f/Binomial_Channel.pdf)
- Favano, Baniasadi, Zieder, Barletta and Dytso, “The Binomial Channel:
  On Capacity, Optimal Inputs, and Beta-Binomial Approximation,”
  Section IV. [Author preprint v2](https://arxiv.org/html/2607.02683v2)
- Baniasadi, Barletta and Dytso, “An Improved Lower Bound on Support
  Size of Capacity-Achieving Inputs for the Binomial Channel,”
  Theorems 4–5. [Author preprint v3](https://arxiv.org/html/2605.12472v3)
- Abbott and Machta, “A Scaling Law From Discrete to Continuous
  Solutions of Channel Capacity Problems in the Low-Noise Limit,”
  J. Stat. Phys., 2019. [Author's journal-version text](https://arxiv.org/pdf/1710.09351)
- Barletta and Dytso, “Support Size of $\varepsilon$-Capacity-Achieving
  Inputs for the Amplitude-Constrained AWGN Channel,” Entropy, 2026,
  Section 3.3. [Published full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC13205789/)
- Firdaus, Barletta and Dytso, “An $A^{4/3}$ Lower Bound on the
  Support Cardinality of the Amplitude-Constrained AWGN Channel,”
  Section III-A. [Author preprint](https://arxiv.org/html/2612.01667)

I searched for “binomial channel epsilon capacity achieving input
prior support size,” “approximating binomial mixtures moment matching
Chebyshev Gaussian quadrature information,” and the latest version
of the Favano et al. binomial-channel paper. Their Proposition 3 and
Theorem 1 give the spectral calculation and a mixture lower bound
against the Jeffreys output. The AWGN literature gives the analogous
approximation problem and uses Gaussian mixture moment matching.
The earlier binomial interval attempt gives matching counts down to
gaps of order $n^{-1/2}$. I found no version of the original-support
relative-entropy bound in Claim 2 or the two-sided count in Claim 3
at stretched-exponential gaps.
