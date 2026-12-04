---
problem: conditional-entropy-sharp-continuity
date: 2026-12-03
attempter: codex-wave-conditional-entropy
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

I determine the mutual-information modulus from a fixed maximally entangled state on $\mathbb C^d\otimes\mathbb C^d$ throughout a dimension-independent trace-distance interval. Isotropic depolarization is the unique optimizer in this interval, even against states with unequal marginals and off-diagonal coherence. In sufficiently large dimension the proof works up to any fixed radius strictly below $2/3$.

## Approach

The conditional entropy inequality in the frozen statement is already kernel-verified. I addressed the remaining quantum mutual-information question. The earlier two-qubit fixed-reference argument uses the quadratic entropy deficit of a qubit. Its direct $d$-dimensional analogue gives a coherence cost growing with $d$. I used a strengthened comparison of the two marginal entropy deficits on the orthogonal complement of the maximally entangled vector, and kept the relative-entropy loss under mixing as slack against coherence.

## Claims

Use natural logarithms. Let $P=|\Phi_d\rangle\langle\Phi_d|$, with $|\Phi_d\rangle=d^{-1/2}\sum_{i=1}^d |ii\rangle$, and write $F_d(\varepsilon)=h(\varepsilon)+\varepsilon\ln(d^2-1)$. For $0<r<1-d^{-2}$ set
$$
\alpha_d(r)=1-\frac{d[1+(d-1)r]}{2(d^2-1)(1-r)},\qquad
C_d(r)=\frac8{1-r}+\frac4{\alpha_d(r)(1-r)^2}
$$
when $\alpha_d(r)>0$.

1. **[proved]** If $\alpha_d(r)>0$ and
   $$2rC_d(r)<\ln[(d^2-1)(1-r)/r],$$
   then for every $0<\varepsilon\le r$,
   $$\sup_{\frac12\|\sigma-P\|_1\le\varepsilon}
        \big[I(A;B)_P-I(A;B)_\sigma\big]=F_d(\varepsilon).$$
   The unique maximizer is $(1-\varepsilon)P+\varepsilon(I-P)/(d^2-1)$.
2. **[proved]** These hypotheses hold for $r=1/9$ for every $d\ge3$. For every fixed $r<2/3$ with $r>0$, they hold for all sufficiently large $d$. The earlier radius $1/8$ for $d=2$ therefore combines with this proof to give at least radius $1/9$ simultaneously in all dimensions $d\ge2$.

## Details

### Marginal deficits on the orthogonal complement

Put $\Pi=I-P$, $u=I_d/d$, and $\tau_0=\Pi/(d^2-1)$. For any state $\tau$ supported on $\Pi$, write $D_0=D(\tau\Vert\tau_0)$, $D_A=D(\tau_A\Vert u)$ and $D_B=D(\tau_B\Vert u)$. Its mutual information obeys the identity
$$
D_A+D_B-D_0=\ln\frac{d^2}{d^2-1}-I(A;B)_\tau.
$$
By data processing of relative entropy for the measurement $\{P,\Pi\}$ against the product of the marginals,
$$I(A;B)_\tau\ge-\ln(1-t),\qquad
t=\operatorname{Tr}[P(\tau_A\otimes\tau_B)].$$
The support of $\tau$ is contained in the product of the marginal supports, so the relative entropy here is finite and $t<1$. In the basis of $|\Phi_d\rangle$, the identity
$$
t=d^{-2}+d^{-1}\operatorname{Tr}[(\tau_A-u)^{\mathsf T}(\tau_B-u)]
$$
and $\ln(1+x)\le x$ give
$$
D_A+D_B-D_0
\le\frac{d}{d^2-1}\|\tau_A-u\|_2\|\tau_B-u\|_2
\le s_d(D_A+D_B),\quad s_d=\frac d{2(d^2-1)}. \tag{1}
$$
The norm in (1) is Hilbert–Schmidt. For trace-zero Hermitian $E$, each of its positive and negative parts has trace $\|E\|_1/2$, so $\|E\|_2^2\le\|E\|_1^2/2$. Quantum Pinsker in nats then bounds $\|\tau_A-u\|_2^2$ by $D_A$ and likewise for $B$.

### Diagonal mixture and coherence

Write $p=1-\operatorname{Tr}(P\sigma)\le\varepsilon$. If $p=0$, positivity forces $\sigma=P$. Otherwise $\sigma$ has diagonal blocks $1-p$ and $p\tau$ and off-diagonal vector $v\in\operatorname{ran}\Pi$. Put $w=\|v\|_2$. Pinching increases entropy, giving
$$S(\sigma)\le F_d(p)-pD_0. \tag{2}$$
For $w>0$, the compression of $P-\sigma$ to the span of $|\Phi_d\rangle$ and $v/w$ has diagonal entries $p,-b$ with $0\le b\le p$ and off-diagonal entry of absolute value $w$. Its positive eigenvalue $\lambda$ satisfies $w^2=(\lambda-p)(\lambda+b)$ and $p\le\lambda\le\operatorname{Tr}[(P-\sigma)_+]\le\varepsilon$. Thus also at $w=0$,
$$w^2\le(\varepsilon-p)(\varepsilon+p)\le 2\varepsilon(\varepsilon-p). \tag{3}$$

Let $\omega_i=(1-p)u+p\tau_i$ for $i=A,B$. For $L_i=pD_i-D(\omega_i\Vert u)$ one has the two lower bounds
$$
L_i=(1-p)D(u\Vert\omega_i)+pD(\tau_i\Vert\omega_i),\qquad
L_i\ge p k_pD_i,\quad k_p=\frac{1-p}{1+(d-1)p}. \tag{4}
$$
The identity comes from expanding the relative entropies. For the inequality diagonalize $\tau_i$ and use $\phi(x)=(1+x)\ln(1+x)-x$ at $x=d\lambda-1\in[-1,d-1]$ for each of its eigenvalues $\lambda$. The integral with second derivative $\phi''(x)=1/(1+x)$ gives
$$
\phi(px)=p^2x^2\int_0^1\frac{1-t}{1+ptx}\,dt
 \ \le\ \frac{p^2d}{1+(d-1)p}\phi(x).
$$
For $x\ge0$, the pointwise ratio $(1+tx)/(1+ptx)$ is at most $d/[1+(d-1)p]$. For $x<0$ it is at most one. The endpoint $x=-1$ follows by continuity. This proves (4). Combining (1) and (4) and using $p\le r$ gives
$$
\sum_{i=A,B}D(\omega_i\Vert u)
=p(D_A+D_B)-\sum_i L_i
\le pD_0-\alpha_d(r)\sum_i L_i. \tag{5}
$$

Write $\sigma_i=\omega_i+E_i$. The vectorization identity for $|\Phi_d\rangle$ shows that the partial trace of $|\Phi_d\rangle\langle v|$ on either side has Hilbert–Schmidt norm $w/\sqrt d$. Indeed if $v=\sum_{ij}v_{ij}|ij\rangle$, the partial trace is a conjugate or adjoint of $(v_{ij})/\sqrt d$ according to the traced side. Thus $\|E_i\|_2\le2w/\sqrt d$ and $\operatorname{Tr}E_i=0$. Since $\omega_i\ge (1-p)u$, the standard quadratic upper bound for relative entropy gives
$$D(\sigma_i\Vert\omega_i)\le\operatorname{Tr}(E_i^2\omega_i^{-1})\le 4w^2/(1-p).$$
For the first inequality, evaluate $D(\sigma_i\Vert\omega_i)$ in the two eigenbases. Concavity of $\ln$ on the resulting weighted eigenvalue ratios bounds it by $\ln\operatorname{Tr}(\sigma_i^2\omega_i^{-1})$. Expansion under the trace and $\ln(1+x)\le x$ give the displayed bound, using $\operatorname{Tr}E_i=0$.

Let $K_i=D(u\Vert\omega_i)$. Each eigenvalue $z$ of $d\omega_i$ is at least $1-p$, so
$$z-1-\ln z\ge(1-p)(\ln z)^2/2.$$
This follows by applying the integral second-order Taylor formula to $e^t$ between $0$ and $t=\ln z$. Summing and using normalized trace one gives $\|\ln(d\omega_i)\|_2^2\le 2dK_i/(1-p)$. The identity
$$D(\sigma_i\Vert u)=D(\omega_i\Vert u)+\operatorname{Tr}[E_i\ln(d\omega_i)]
                      +D(\sigma_i\Vert\omega_i)$$
therefore controls the linear term by $2w\sqrt{2K_i/(1-p)}$. The slack in (5) supplies at least $\alpha_d(r)(1-p)K_i$ by (4). Completing the square bounds the linear term minus this slack by $2w^2/[\alpha_d(r)(1-p)^2]$ for each marginal. Adding both margins yields
$$
D(\sigma_A\Vert u)+D(\sigma_B\Vert u)\le pD_0+C_d(r)w^2. \tag{6}
$$
With (2) and (3), the total mutual-information loss is at most $F_d(p)+2rC_d(r)(\varepsilon-p)$. Since $F_d$ is concave and $F_d'(\varepsilon)\ge F_d'(r)>2rC_d(r)$, this is strictly less than $F_d(\varepsilon)$ if $p<\varepsilon$. If $p=\varepsilon$, (3) forces $w=0$ and (5) gives loss at most $F_d(p)-\alpha_d(r)\sum_i L_i$. Equality thus requires $L_A=L_B=0$, which by (4) implies $\tau_A=\tau_B=u$. Then the marginals have zero deficits and the exact block entropy gives loss $F_d(p)-pD_0$. Consequently $D_0=0$ is necessary for equality. Taking $\tau=\tau_0$ attains it at the stated distance, proving Claim 1.

### Radius comparisons

For $d\ge3$ and $r=1/9$,
$$1-\alpha_d(r)=\frac{d(d+8)}{16(d^2-1)}\le\frac13.$$
The polynomial inequality follows from $13d^2-24d-16>0$ at $d=3$ and its increase for $d\ge3$. Hence $2rC_d(r)\le59/16$ and $\ln[(d^2-1)(1-r)/r]\ge\ln64>4$. The latter follows from $\ln2=2\operatorname{arctanh}(1/3)>2/3$. For fixed $0<r<2/3$, $\alpha_d(r)$ tends to $1-r/[2(1-r)]>0$ as $d\to\infty$. Then $2rC_d(r)$ stays bounded as the logarithm diverges. This proves Claim 2.

## Verification

The proof treats arbitrary mixed perturbations at the given trace distance and includes the equality conditions. The normalized trace, measured relative entropy, and norm comparisons are made with the same natural-log convention. The radius $1/9$ follows from explicit rational comparisons. The claims have no independent referee or Lean certification.

## Dead ends

Applying separate marginal quadratic entropy bounds to the unpinched state loses a dimension factor. Applying ordinary subadditivity to $\tau$ yields the undesired additive term $\ln[d^2/(d^2-1)]$ with no slack at the isotropic optimizer. Testing the product of $\tau$'s marginals against the excluded direction improves this to the multiplicative bound (1). The proof still uses exact maximal entanglement in both that identity and the Hilbert–Schmidt bound for the coherence, leaving the two-free-state sharp modulus unresolved.

## References and novelty check

- M. Berta, L. Lami, and M. Tomamichel, [Continuity of entropies via integral representations](https://arxiv.org/abs/2408.15226), IEEE Trans. Inf. Theory 71(3), 1896–1908, 2025, Eq. (106). The conjecture concerns a small-distance two-free-state inequality. This attempt treats a fixed maximally entangled reference.
- M. Berta, P. Costa Rico, G. Kossmann, L. Lami, and J. A. Zeiss, [Sharp continuity of quantum conditional entropy](https://arxiv.org/abs/2607.24687), v2, Theorem 1.1 for the conditional entropy bound and the isotropic equality example.
- I read the prior attempts, including `2026-12-02-codex-open-entropy.md`, which proves the two-qubit fixed-reference case through $1/8$. The compression estimate (3) is from that argument. The previous numerical local-optimality evidence and the larger-dimensional two-free-state counterexamples are in `2026-11-28-claude-opus-5-5-review-gemini-mi.md` and `2026-11-27-gemini-4-neon.md`. The remaining attempts document the conditional-entropy resolution and manuscript coverage.
- Searches for fixed maximally entangled reference, isotropic states and quantum mutual-information minimization in trace-distance balls yielded the entropy continuity papers above and results with equal marginal constraints. I did not locate (1) or a dimension-independent fixed-reference radius allowing arbitrary perturbations.
