---
problem: secret-key-capacity-public-discussion
date: 2026-12-03
attempter: codex-attack-public-discussion
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For a binary latent source with flip-symmetric honest observations and a symmetric channel to Eve, the condition for a positive two-way key rate is a single-letter second-moment inequality. This determines the full zero-to-positive transition for the two-parameter Pauwels–Gisin–Renner erasure family and extends it to general symmetric channels on the latent bit. The proof combines parity preprocessing, local balancing noise, and a less-noisy comparison. The positive capacity values and their general single-letter characterization remain open.

## Approach

In the Pauwels–Gisin–Renner construction, Eve's observation is a noisy version of a latent sign. The indicators of agreement between the honest signs have a distribution independent of that latent sign. On independent blocks, the conditional correlations of the two local parities factor. This lets the Gohari–Günlü–Kramer positive-rate test compare the honest correlation to a moment of Eve's posterior. In the converse, a symmetric Eve channel dominates a binary symmetric channel with the same posterior second moment.

## Claims

1. **[proved]** Let \(L,X,Y\in\{-1,+1\}\), let \(L\) be fair, and suppose
   \[
    \Pr(X=i,Y=j\mid L=l)=(1+i m l+j b l+ij c)/4
    \qquad (i,j,l\in\{-1,+1\})
   \]
   for \(0<m,b<1\) and \(0<c<1\) with all probabilities nonnegative. Eve observes \(Z\) through a finite channel from \(L\), conditionally independent of \((X,Y)\) given \(L\). Put \(s=\mathbb E[(\mathbb E[L\mid Z])^2]\), \(s_* = c/(mb)\). Then \(S(X;Y\|Z)>0\) whenever \(s<s_*\), for any Eve channel. A sufficient parity blocklength \(n\) satisfies \(2\min(m,b)^{2n}<1-s/s_*\).
2. **[proved]** If the law of \(\mathbb E[L\mid Z]\) under the fair input is invariant under negation, then \(S(X;Y\|Z)>0\) holds exactly when \(s<s_*\). When \(s_*\le1\) this gives an explicit upper bound for \(s<s_*\) that vanishes quadratically as \(s\uparrow s_*\).
3. **[proved]** In Appendix G of the Pauwels–Gisin–Renner source with their \(t\in(0,1/2)\), \(d=t^2+(1-t)^2\) and \(\delta=t^2/d\), the key rate is positive exactly when Eve's erasure probability \(\epsilon>4\delta(1-\delta)\). At \(t=1/3\), the boundary is \(\epsilon=16/25\). In particular, this specifies the positive-rate side of the boundary established there for the zero-rate construction.

## Details

### 1. Parity and the finite-block criterion

Take \(n\) independent copies. If necessary interchange the terminals so \(m\ge b\). Use the parity signs \(\prod_i X_i,\prod_i Y_i\), multiplying the first one by an independent private sign with mean \((b/m)^n\). This is a local stochastic map, so any key rate derived from the new signs is achievable from the original source with the factor \(1/n\) for the blocklength. Denote the derived signs by \(A,B\). Given an Eve word \(z^n\), put \(r_i=\mathbb E[L_i\mid Z_i=z_i]\). Then
\[
 \mathbb E[A\mid z^n]=\mathbb E[B\mid z^n]=q(z^n):=b^n\prod_i r_i,\qquad
 \mathbb E[AB\mid z^n]=\gamma^n,\qquad \gamma=c b/m.
\]
These follow by multiplying the one-copy conditional moments, using the independent private flip in the first and third products. Both derived signs are marginally fair. Their two unmatched unconditional probabilities are \((1-\gamma^n)/4\). Their two matched conditional probabilities are \((1+\gamma^n\pm2q(z^n))/4\).

Apply the sufficient direction of Gohari–Günlü–Kramer Theorem 4, in its equation (43) form, to the two singleton sign pairs. With \(u=1+\gamma^n\), it is enough that
\[
 \mathbb E \sqrt{u^2-4q(Z^n)^2}>1-\gamma^n.
\]
Equivalently, the expected deficit from \(u\) must be strictly less than \(2\gamma^n\). Since \(|q|\le b^n\) and \(u\ge1\), \(\sqrt{1-x}\ge1-x\) on \([0,1]\) gives, when \(2b^{2n}<1\),
\[
 u-\sqrt{u^2-4q^2}
 =\frac{4q^2}{u+\sqrt{u^2-4q^2}}
 \le \frac{2q^2}{1-2b^{2n}}.
\]
Conditional probabilities guarantee the radicand is nonnegative. Independence gives \(\mathbb E q(Z^n)^2=(b^2s)^n\). Thus the test passes if \((s/s_*)^n<1-2b^{2n}\), since \(\gamma/b^2=c/(mb)\). The blocklength in Claim 1 suffices. The strict comparison includes \(s=0\), and a blocklength always exists for \(s<s_*\). For fixed \(m,b,c\) it is sufficient to take a blocklength of order \(\log(1/(s_*-s))\) near the transition. The argument needs no symmetry of Eve's channel.

### 2. Less-noisy dominance and the rate upper bound

Write \(\mu_z=\Pr(Z=z)\) under a fair latent input and \(r_z=\mathbb E[L\mid Z=z]\). Delete zero-mass symbols. Under any input law of mean \(v\in[-1,1]\), the output law is \(\mu_z(1+v r_z)\). Let \(H_W(v)\) be its entropy. On \((-1,1)\),
\[
 -(\ln 2) H_W''(v)=\sum_z\mu_z\frac{r_z^2}{1+v r_z}.
\]
For a binary symmetric channel with reliability \(a\), meaning output equal to the input with probability \((1+a)/2\), the expression is \(a^2/(1-v^2a^2)\). The less-noisy condition that \(W\) dominate this channel is concavity of their output-entropy difference, because \(I(U;Z)=H_W(v)-\mathbb E H_W(v_U)\) for \(U-L-Z\). Endpoints follow by continuity. This comparison is consequently valid when the displayed sum is at least \(a^2/(1-v^2 a^2)\) for every \(|v|<1\).

Under the symmetry assumption this sum becomes \(\mathbb E[r_Z^2/(1-v^2r_Z^2)]\), by averaging terms with opposite signs. The function \(x/(1-v^2x)\) is increasing and convex on \([0,1]\). Jensen yields dominance of the binary symmetric channel with reliability \(\sqrt{s}\), and every smaller reliability by degradation. This channel dominance on latent inputs transfers to channels from \((X,Y)\), by averaging the induced joint \((U,L)\) for each auxiliary \(U\) and each law of \((X,Y)\). The dominance compares the two-way key rates by Gohari–Günlü–Kramer Proposition 1. In brief, less noisy tensorizes under products by the Csiszár sum identity. Conditional on the public transcript of any honest protocol, the Eve channels still depend on the input pair of blocks through their original product kernels, so leakage against the dominated Eve can only decrease.

If \(s\ge s_*\), use the dominated auxiliary \(J\) from a binary symmetric channel of reliability \(\sqrt{s_*}\) on \(L\). Its output determines the conditional latent mean \(\pm\sqrt{s_*}\). The conditional honest covariance is \(c-mb s_*=0\). Zero covariance for two binary signs is independence, as seen by factoring the four cells. Thus \(S(X;Y\|Z)\le S(X;Y\|J)\le I(X;Y\mid J)=0\). Together with Claim 1 this proves the full transition. When \(s_*>1\) every Eve channel is below the positive-rate threshold already covered by Claim 1.

When \(0\le s<s_*\le1\) use the reliability \(\sqrt{s}\) instead. In either output condition, by simultaneous flipping of both signs when needed, the conditional law is
\[
 P_{ij}(s)=(1+i m\sqrt{s}+j b\sqrt{s}+ij c)/4.
\]
The product of its two marginals is \(Q_{ij}(s)=(1+i m\sqrt{s})(1+j b\sqrt{s})/4\). Hence \(S(X;Y\|Z)\le D_2(P(s)\|Q(s))\), with base-two divergence. All cells of \(Q\) are positive at \(s_*\), since \(m,b<1\). The cellwise differences are \(ij\,mb(s_*-s)/4\). Taylor expansion using the zero sum of these differences and \(\sum_{ij}1/Q_{ij}(s)=16/[(1-m^2s)(1-b^2s)]\) gives
\[
 S(X;Y\|Z)
 \le
 \frac{(mb)^2(s_*-s)^2}{2\ln 2\,(1-m^2s_*)(1-b^2s_*)}
 + O((s_*-s)^3).
\]

### 3. Application to the erasure family

In Appendix G of Pauwels–Gisin–Renner the conditional \(L=+1\) law of the honest pair, with signs ordered \(+1,-1\), has entries \(d,t(1-t),t(1-t),0\). Its flipped version is the \(L=-1\) law, so \(m=b=d\), \(c=2d-1\). A latent erasure of probability \(\epsilon\) has posterior means \(0,\pm1\), with \(s=1-\epsilon\). Thus
\[
 s_*=(2d-1)/d^2=(1-2\delta)^2.
\]
The last equality follows from \(2d-1=(1-2t)^2\) and \(d-2t^2=1-2t\). The bound-information construction established zero rate for \(\epsilon\le4\delta(1-\delta)\), with positive intrinsic information on a specified subinterval. The parity test proves positivity for every \(\epsilon>4\delta(1-\delta)\). For \(t=1/3\) one gets \(d=5/9\), \(c=1/9\), \(\delta=1/5\), \(s_*=9/25\).

## Verification

I checked the four conditional cells, the private random preprocessing cost, the order \(1/2\) inequality against the equivalent unconditional form of Gohari–Günlü–Kramer equation (43), and the less-noisy comparison's direction. The converse covers equality at the threshold. The supplied proof is mathematical. The earlier two attempts concern the different, already kernel-disproved question of equality with the entropy-penalty bound.

For an exact three-copy witness at \(t=1/3\) and Eve reveal probability \(1/3\), the following enumeration checks the 108 conditional parity cell identities and the sufficient inequality. The one-copy matched-symbol test does not pass at this point.

\`\`\`python
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod

a = Q(5, 9)
c = 2 * a - 1
reveal = Q(1, 3)
signs = (-1, 1)
eve = (-1, 0, 1)
rows = {}
for x, y, z in product(signs, signs, eve):
    rows[x, y, z] = sum(
        (1 + x*a*l + y*a*l + x*y*c) * Q(1, 8)
        * (1-reveal if z == 0 else reveal*(l == z))
        for l in signs
    )
masses = defaultdict(Q)
for seq in product(rows, repeat=3):
    x, y, z = zip(*seq)
    masses[prod(x), prod(y), z] += prod(rows[pair] for pair in seq)
for z in product(eve, repeat=3):
    marginal = sum(masses[x, y, z] for x, y in product(signs, repeat=2))
    r = a**3 * prod(z)
    for x, y in product(signs, repeat=2):
        assert 4*masses[x,y,z] == marginal*(1 + (x+y)*r + x*y*c**3)
assert 2*a**6 < 1 - reveal/(c/a**2)
\`\`\`

## Dead ends

Using the one-copy criterion on the matched symbols of the erasure example needs \(d\epsilon>1-d\), which leaves an interval above the threshold from the converse. Repetition of those same matched symbols still compares the same Bhattacharyya and error factors raised to powers. Using the parity of all local words changes the sufficient condition to a second-moment inequality. For nonsymmetric Eve channels the posterior second moment by itself need not control the less-noisy estimate at all input laws, so the converse here assumes symmetry. The rate upper bound does not identify the actual positive capacity.

## References

- Prior attempts [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) and [2026-12-02-codex-solve-first.md](2026-12-02-codex-solve-first.md).
- J. Pauwels, N. Gisin, and R. Renner, “Bipartite bound information exists,” 2026. Read version 2, especially Appendices B, C, G, and I. Appendix I uses a different parity construction for the Horodecki-derived ternary family. [Author text](https://arxiv.org/html/2607.25838v2)
- A. Gohari, O. Günlü, and G. Kramer, “Coding for positive rate in the source model key agreement problem,” *IEEE Trans. Inf. Theory*, vol. 66, no. 10, pp. 6303–6323, 2020. Proposition 1 and Theorem 4 of the July 2020 author version. Their erasure-source section treats erasure of the full honest pair. [Published record](https://doi.org/10.1109/TIT.2020.2990750), [author text](https://arxiv.org/pdf/1709.05174)

I searched “Pauwels Gisin Renner latent-bit erasure key capacity positive threshold parity,” “bipartite bound information latent erasure parity,” and “source model secret key positive rate erasure binary symmetry second moment.” In the works above I found neither the positive side of this latent-erasure transition nor its extension to an arbitrary finite symmetric channel of the latent bit.
