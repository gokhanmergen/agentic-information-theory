---
problem: entropic-doubling-constant
date: 2026-12-02
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For a binary vector with sufficiently small entropic doubling, the largest possible distance to a uniform subspace is attained by a Bernoulli mixture of two parallel cosets. The proof gives the exact extremal curve and all equality laws in an explicit interval independent of the dimension. It also proves the proposed constant 2 on a wider interval.

## Approach

Write the distance to a subspace as half the sum of the quotient entropy and the average entropy deficit within its cosets. Under self-convolution the quotient can lose entropy through collisions, while the entropy deficit within the cosets contracts. The global theorem of Gowers, Green, Manners and Tao puts a law of sufficiently small doubling in the range where this comparison is sharp.

## Claims

All entropies and divergences are in bits. Let $X'$ be an independent copy of $X$ on $G=\mathbb F_2^n$. Write
$$
D=H(X+X')-H(X),\qquad m=\min_{V\le G} d[X;U_V],\qquad t=2m.
$$
Let $h$ be binary entropy, $p_z=h^{-1}(z)$ on its increasing branch, and
$$
g(z)=h(2p_z(1-p_z))-z,\qquad z_0=h(2^{-9}),\qquad d_0=g(z_0).
$$

1. **[proved]** If $0<t\le z_0$, then $D\ge g(t)$. Equality holds exactly for laws
   $X\stackrel{\mathrm d}=a+U_V+Bv$, where $v\notin V$, and $B\sim\mathrm{Bern}(p_t)$ is independent of $U_V$. At $t=0$, the laws are uniform on one affine subspace and have $D=0$.
2. **[proved]** At every prescribed $D=d\in(0,d_0]$, in every dimension $n\ge 1$, the maximum of $m$ is $M(d)=g^{-1}(d)/2$, with the equality laws of Claim 1. Here $d_0\approx 0.01642037$ bits. As $d\downarrow0$,
   $$
   M(d)=\frac d2\left(1+\frac{2+o(1)}{\log_2(1/d)}\right).
   $$
3. **[proved]** The proposed bound $m\le 2D$ holds whenever $m\le 1/5$ bit, and in particular whenever $D\le 2/55$ bit.

## Details

### Quotient entropy and conditional deficit

Fix $V\le G$ and identify $G$ with $(G/V)\oplus V$ using a linear complement. Write $X=(Q,Z)$ and $X'=(Q',Z')$, and put $S=X+X'$. Define
$$
s=H(Q),\qquad
\delta=\dim V-H(Z\mid Q),\qquad
\delta_S=\dim V-H(Z+Z'\mid Q+Q'),\qquad
t_V=2d[X;U_V].
$$
Adding $U_V$ makes the coset conditionals uniform and leaves $Q$ unchanged. Consequently
$$
t_V=s+\delta,\qquad
t_V-D=2s-H(Q+Q')+\delta_S. \tag{1}
$$
Both terms on the right are nonnegative, by subadditivity and the entropy bound on $V$.

For $0<z<1$, set $L(z)=2-h(2p_z(1-p_z))/z$, and set $L(0)=0$. This function is strictly increasing. To see this, let $q=2p(1-p)$ and $\psi(x)=xh'(x)/h(x)$. The identity
$$
\frac1{\psi(x)}=1+\frac{-\ln(1-x)/x}{\ln((1-x)/x)}
$$
shows $\psi$ is positive and strictly decreasing for $0<x<1/2$. The numerator of the fraction is increasing by the power series for $-\ln(1-x)$, while its denominator is positive and decreasing. Thus
$$
\frac{d}{dp}\ln\frac{h(q)}{h(p)}
=\frac{(1-2p)\psi(q)/(1-p)-\psi(p)}{p}<0.
$$
We use this scalar argument from `2026-11-27-gemini-4-neon.md`.

Suppose $0<t_V\le 2/5$. Since $s\le t_V<1$, a largest atom of $Q$ has mass greater than $1/2$ by the bound $H(Q)\ge -\log_2\max_a \mathbb P(Q=a)$. Translate that atom to zero, denote its mass by $1-p$, and note that $h(p)\le s$. In particular $p<1/8$, since $h(1/8)>1/2$ by $7^7<2^{20}$. For $p>0$ let $R$ be the law of $Q$ conditional on $Q\ne 0$, and put $w=2p(1-p)$. Exactly one of $Q,Q'$ is nonzero with probability $w$, and then their sum has law $R$. The probability $r$ that their sum is nonzero lies in $[w,w+p^2]\subset[0,1/2]$. On the event that the sum is nonzero its law contains a mixture component $R$ of weight $w/r$. The entropy chain rule and concavity therefore give
$$
H(Q+Q')\ge h(r)+wH(R)\ge h(w)+wH(R).
$$
Let $e=s-h(p)=pH(R)$. Since $w>p$, strict concavity of $h$ on $[0,w]$ gives $h(w)<(w/p)h(p)$. Hence $L(h(p))>2p$, and
$$
2s-H(Q+Q')\le L(h(p))h(p)+2p e\le L(s)s. \tag{2}
$$
The last bound is strict if $e>0$. If $e=0$, the quotient has two atoms and attains equality. If $p=0$, the quotient is constant and both sides of (2) vanish.

Let $P_a$ be the conditional law of $Z$ at a positive-mass value $Q=a$, $u$ the uniform law on $V$, and $\delta_a=D_{\rm KL}(P_a\Vert u)$. The conditional law of $Z+Z'$ at $(Q,Q')=(a,b)$ is $P_a*P_b$. Since $Q+Q'$ is determined by $(Q,Q')$, conditioning gives
$$
\delta_S\le \mathbb E_{a,b}D_{\rm KL}(P_a*P_b\Vert u).
$$
The channel that convolves with $P_0$ has rows that are translates of $P_0$, with pairwise total variation at most $2\|P_0-u\|_{\rm TV}$. Cohen et al., Theorem 3.1, bounds its KL contraction by this quantity. The channel preserves $u$, so convolution with $P_0$ contracts the deficit relative to $u$ by at most $2\|P_0-u\|_{\rm TV}$. The theorem extends from positive inputs to these finite laws by continuity with the uniform reference. Other convolutions preserve $u$ and obey ordinary data processing. Using the strong bound when $b=0$, averaging over the independent $a,b$, and applying Pinsker in bits gives
$$
\begin{aligned}
\delta_S &\le [(1-p)2\|P_0-u\|_{\rm TV}+p]\delta\\
&\le [\sqrt{2\ln 2\,(1-p)\delta}+p]\delta.
\end{aligned}
$$
Here $(1-p)\delta_0\le\delta$. Write $c=2\ln 2$. Since $h(p)\ge 2p$ by concavity, $p\le s/2$. Also $t_V\le 2/5<c$, so
$$
\sqrt{c t_V}-\sqrt{c(t_V-s)}\ge \frac{\sqrt c\,s}{2\sqrt{t_V}}\ge s/2.
$$
We obtain $\delta_S\le\sqrt{c t_V}\,\delta$. Together with (1), (2) and $s+\delta=t_V$, this gives
$$
D\ge \min\{g(t_V),\ t_V(1-\sqrt{c t_V})\}\qquad(0<t_V\le 2/5). \tag{3}
$$

### The sharp curve and equality

For $z=h(p)$ with $0<p\le 2^{-9}$ write $b=\log_2(1/p)\ge9$. Writing $h(p)=pb-(1-p)\log_2(1-p)$ gives $h(p)\le p(b+2)$, since the second term is at most $p/\ln 2$. That term is also concave and vanishes at zero. Applied at $2p$ and combined with monotonicity of $h$ up to $1/2$, this yields
$$
h(2p(1-p))\le h(2p)\le 2h(p)-2p.
$$
It follows that $L(z)\ge 2/(b+2)>\sqrt{c z}$. Indeed $c<3/2$ and $(3/2)2^{-b}(b+2)^3$ decreases for $b\ge9$, since its logarithmic derivative is $3/(b+2)-\ln 2<0$. Its value at $9$ is $3993/1024<4$. The bounds $1/2<\ln 2<3/4$ also follow by integrating $1/x$ on $[1,2]$ and comparing it with the constant $1/2$ and the secant through the endpoints.

Now take a minimizing $V$, which exists because $G$ has finitely many subspaces. For $0<t=t_V\le z_0$ the bound on the right of (1) is $L(t)s+\sqrt{ct}\,\delta\le L(t)t$, with strict inequality if $\delta>0$. This gives $D\ge g(t)$. Equality thus requires uniform coset conditionals and equality in (2), so the quotient has two atoms with smaller mass $p_t$. When $t=0$, (1) or $s+\delta=0$ gives the asserted single-coset law.

Conversely, let $X=a+U_V+Bv$ with $v\notin V$ and $B\sim\mathrm{Bern}(p_t)$. Write $Y=Q$ for the quotient law on $G/V$, after translating $a$ to zero, and let $K=(W+V)/V$ for any competing subspace $W$. The entropy of $X+U_W$ is $\dim V+H(Y+U_K)$, so
$$
d[X;U_W]=d[Y;U_K]+\tfrac12(\dim V-\dim(W\cap V)).
$$
If the nonzero quotient atom of $Y$ is in $K$, then $Y+U_K$ is uniform on $K$ and $d[Y;U_K]=(\dim K-t)/2\ge(1-t)/2>t/2$. Otherwise the sum is a mixture on two disjoint cosets of $K$ and $d[Y;U_K]=(\dim K+t)/2\ge t/2$. Taking $W=V$ attains $t/2$. Also $D=h(2p_t(1-p_t))-h(p_t)=g(t)$, proving Claim 1.

### Prescribing the doubling and widening the range

On $0<z\le 1/4$, $g$ is strictly increasing. In fact $p_z<1/16$ since $h(1/16)>1/4$, and for $q=2p_z(1-p_z)$ one has $h'(p_z)-h'(q)\le 1$ by
$$
\frac{(1-p_z)q}{p_z(1-q)}=\frac{2(1-p_z)^2}{(1-p_z)^2+p_z^2}\le2.
$$
Thus $h'(p_z)>3$ gives $g'(z)=2(1-2p_z)h'(q)/h'(p_z)-1>0$. The second function in (3) is strictly increasing up to $1/4$ by its derivative $1-\tfrac32\sqrt{cz}>0$, using $c<3/2$. Their minimum is therefore strictly increasing on this interval, and equals $g(z_0)$ at $z_0$.

Theorem 1.8 of Gowers, Green, Manners and Tao gives $t\le11D$ by using the same law in both arguments of its two-variable sum bound. If $D\le d_0$, then $t\le11d_0<11z_0\le121/512<1/4$. By (3) and strict monotonicity, $t>z_0$ would give $D>d_0$. Claim 1 now gives the bound on $M(d)$, with equality in dimension one and in every higher dimension by taking the same two-point law on a line. As $p\downarrow0$, with $b=\log_2(1/p)$, we have $h(p)=pb+O(p)$ and
$$
2h(p)-h(2p(1-p))=2p+O(p^2 b).
$$
The latter follows by expanding $-(1-p)\log_2(1-p)$ at zero and applying the mean-value theorem to $h$ between $2p(1-p)$ and $2p$. Hence $d/(pb)\to1$, $b/\log_2(1/d)\to1$, and $h(p)/d=1+(2+o(1))/b$. This gives the stated asymptotic.

For Claim 3, $t\le2/5$ gives $ct<14/25<9/16$ because $\ln 2<7/10$ (the first four terms in the exponential series at $7/10$ already sum to more than 2). Also $t<h(1/8)$ and monotonicity of $L$ gives
$$
L(t)<2-\frac{h(7/32)}{h(1/8)}<3/4.
$$
The last inequality is equivalent to $2^{40}7^{28}>25^{25}$ after multiplying the entropy comparison by 32 and exponentiating. Both terms in (3) are thus at least $t/4$, giving $m\le 2D$. The range $D\le 2/55$ implies $t\le2/5$ by the same diagonal application of Theorem 1.8.

## Verification

The proof is analytic. The scalar comparisons used for the explicit endpoints can be checked in exact arithmetic with Python 3.

```python
from fractions import Fraction

assert 7**7 < 2**20
assert Fraction(3993, 1024) < 4
assert Fraction(121, 512) < Fraction(1, 4)
assert Fraction(27, 32) < 1
assert sum(Fraction(7, 10)**k / f for k, f in enumerate((1, 1, 2, 6))) > 2
assert Fraction(14, 25) < Fraction(9, 16)
assert 2**40 * 7**28 > 25**25
```

These comparisons certify the stated numerical inequalities. The approximation for $d_0$ is for orientation. The frozen Lean statement concerns all laws, and this partial proof awaits formalization and independent review.

## Dead ends

For the unrestricted question, the quotient estimate alone leaves the output deficit $\delta_S$ uncontrolled. For example, if $Q$ is constant and $X$ inside $V$ is uniform on a proper subspace, $\delta_S=\delta$ and all of the purported within-coset entropy gain vanishes. When using a minimizing subspace, the unconditional entropic PFR theorem bounds $t$ by $11D$, but this bound by itself does not ensure a dominant quotient atom for arbitrary $D$. Even within the range of (3), $\sqrt{ct}$ can exceed $L(t)$, so the argument there gives a bound weaker than the exact Bernoulli curve. The conjectured constant 2 without the smallness condition remains open.

## References and novelty check

- `2026-11-27-gemini-4-neon.md` and its review `2026-11-28-claude-opus-5-5-review-gemini-bounds.md` derive the one-bit curve and optimize its ratio over all biases. `2026-12-02-codex-open-entropy.md` proves exact tensorization over independent blocks. The result here allows arbitrary dependent laws and fixes the value of the distance or doubling before optimizing.
- B. Green, F. Manners, and T. Tao, [Sumsets and entropy revisited](https://doi.org/10.1002/rsa.21252), published version, Proposition 1.3 and Section 5, give a dimension-free small-doubling inverse theorem with diagonal constant 6. Their Lemmas 5.1–5.2 treat a dominant quotient atom and a conditional law of high entropy. Equations (1)–(3) give an exact diagonal extremal profile in a specified interval by comparing the two contributions at the same distance budget.
- W. T. Gowers, B. Green, F. Manners, and T. Tao, [On a conjecture of Marton](https://annals.math.princeton.edu/2025/201-2/p05), published theorem and author-deposited text, Theorem 1.8. J.-J. Liao, [Improved Exponent for Marton's Conjecture in F₂ⁿ](https://arxiv.org/pdf/2404.09639), Theorem 4. Z. Song and S. Yue, [An Improvement to the Upper Bound for Marton's Covering Conjecture](https://arxiv.org/html/2608.30336v2), v2, Corollary 4.17. These are bounds at unrestricted doubling. Only the published Gowers–Green–Manners–Tao theorem is used here.
- J. E. Cohen et al., [Relative entropy under mappings by stochastic matrices](https://lab.rockefeller.edu/cohenje/PDFs/205CohenIwasaRautuRuskaiSenetaZbaganuLAA1993.pdf), published text, Theorem 3.1, gives the KL contraction bound used above. V. Jog and V. Anantharam, [The Entropy Power Inequality and Mrs. Gerber's Lemma for Groups of Order 2ⁿ](https://people.eecs.berkeley.edu/~ananth/2011%2B/JogAnantharam_ISIT2013_EPI_MGL.pdf), ISIT proceedings version, Theorem IV.1, gives the sharp sum-entropy bound underlying (2) in more generality. The elementary proof here also gives the equality case needed in this range.
- Searches for “small entropic doubling tends to zero closer uniform subgroup sharp asymptotic”, “sharp small entropic doubling Ruzsa local asymptotic uniform Bernoulli”, and “entropic Ruzsa distance closest uniform subspace” located the cited small-doubling and sum-entropy results. I did not find the exact distance-versus-doubling profile or its two-coset equality characterization in the sources checked.
