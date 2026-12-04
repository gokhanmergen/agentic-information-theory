---
problem: deletion-channel-high-d-limit
date: 2026-12-03
attempter: codex-next-deletion
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The finite-duration Poisson waveform capacity has a sharp first correction to the constant-waveform rate. At mean sample count $t\downarrow0$, the gain is asymptotic to $t^2 2^{-4/t}/(4\ln 2)$. Four waveforms attain this correction asymptotically. Priors attaining the same correction must, after weighting by the probability of seeing both symbols, concentrate on midpoint switches.

## Approach

The operational normalized high-deletion limit is the infimum of the Poisson waveform block capacity divided by the time duration. I tried to optimize this bound directly by checking the first finite-duration regime and tracking the lowest counts beyond one. An input with both symbols loses information at count one but can create previously impossible mixed outputs at the higher counts. The entropy of their small probability produces a gain that can be optimized explicitly. The count-three term shifts the leading prefactor even though its probability is one order smaller than the count-two term.

## Claims

Use the [Poisson waveform definition](2026-12-02-codex-sync-highd.md). A waveform $F$ on $[0,t]$ is observed through the ordered binary labels at an independent rate-one Poisson process. Let $B_t$ be the supremum of mutual information in bits over finite priors, allowing the weak-star closure described in the [attainment attempt](2026-12-03-codex-attack-high-deletion.md). Write $A=t^{-1}\int_0^t F(s)\,ds$ and $b=\mathbb E[A(1-A)]$ under an input prior. For fractional waveforms each label is independently sampled conditional on its time with the indicated Bernoulli parameter.

1. **[proved]** As $t\downarrow0$,
   $$
   B_t=1-e^{-t}+\frac{t^2}{4\ln2}\,2^{-4/t}(1+O(t)).
   \tag{1}
   $$
   The lower asymptotic uses equal probabilities for the two constant waveforms and equal probabilities for the two midpoint switch waveforms, with total switch probability $2^{-4/t}$.
2. **[proved]** Suppose a family of waveform priors attains the excess in (1) up to a factor $1-o(1)$. Then $b\sim 2^{-4/t}/4$. Under each prior tilted by the density $A(1-A)/b$, the normalized waveform $s\mapsto F(ts)$ on $[0,1]$ converges in probability in $L^1$ distance to the set of the two pure midpoint switch waveforms.

## Details

### 1. Sharp exponential correction

Let $P_k=e^{-t}t^k/k!$ and $I_k=I(F;Y\mid |Y|=k)$. The output count is independent of the waveform, so the objective is $\sum_kP_k I_k$. The fair pair of constant waveforms achieves $B_0(t)=1-e^{-t}$, one bit for each nonempty count. Let $h=h_2$. For a general prior set
$$
\eta=\mathbb E h(A)-4b\ge0.
$$
The inequality $h(A)\ge4A(1-A)$ follows from the positive power series for $1-h((1+s)/2)$ in $s^2$ whose coefficients sum to 1. At count one, $I_1-1\le-4b-\eta$.

At count two, the mixed-output probability is $2b$. For a fixed waveform, the number of ones before sorting and after sorting has distribution $\operatorname{Bin}(2,A)$. Its entropy is $2h(A)-2A(1-A)$ because the exchange of the two slots loses one bit on a mixed pair. Write $\zeta$ for the nonnegative mean excess of the conditional row entropy over that count entropy. The output entropy is at most $1+h(2b)$, since both the constant and mixed sets have size two. Thus
$$
I_2-1\le h(2b)-6b-2\eta-\zeta.
\tag{2}
$$
At count three the mixed probability is exactly $3b$, since $1-A^3-(1-A)^3=3A(1-A)$. Here $I_3-1\le h(3b)+2(3b)$ by bounding the entropy on the constant and mixed output sets separately.

For $k\ge4$ let $m_k$ be the mixed probability at count $k$. A pair union bound gives $m_k\le k(k-1)b$. In general $I_k-1\le h(m_k)+(k-1)m_k$, and for $b>0$,
$$
h(m_k)\le m_k\log_2(1/b)+m_k\log_2 e+b/(e\ln2).
$$
The weighted sum of the polynomial factors $k(k-1)$ and $k(k-1)^2$ over $k\ge4$ is $O(t^4)$, since each is summable against $1/k!$ for $t\le1$. Thus the contribution from counts at least four is at most $O(t^4)b[1+\log_2(1/b)]$. The case $b=0$ gives at most $B_0(t)$ directly, since the waveforms are constant modulo null sets.

Insert $h(2b)\le 2b\log_2(1/b)+2b(\log_2 e-1)$ and $h(3b)\le3b\log_2(1/b)+O(b)$. The upper bound has the form
$$
I(F;Y)-B_0(t)\le
  D(t)b\log_2(1/b)+E(t)b-(P_1+2P_2)\eta-P_2\zeta,
\tag{3}
$$
where the two coefficients are independent of the prior and satisfy
$$
D(t)=e^{-t}[t^2+t^3/2+O(t^4)],\qquad
E(t)=e^{-t}[-4t+t^2(\log_2 e-4)+O(t^3)].
\tag{4}
$$
The scalar expression in (3) is maximized over $b\ge0$ at
$$
b_*(t)=2^{E(t)/D(t)}/e=\tfrac14\,2^{-4/t}(1+O(t)),
$$
and has maximum $D(t)b_*(t)/\ln2$. This is the asserted upper asymptotic.

For the lower bound, use the two constants and the two pure midpoint switches, equiprobably within each pair, with total switch mass $\alpha=2^{-4/t}$. This gives $b=\alpha/4$, $\eta=0$, and $\zeta=0$ because a switch waveform makes the order of a mixed pair deterministic. Complement symmetry makes the constant and mixed output sets separately uniform at count two, so the count-one and count-two bounds are equalities. At count three, complement symmetry makes the constant pair fair, while the two switch rows contribute conditional entropy at most $3\alpha$. Hence $I_3-1\ge h(3b)-O(b)$. At count at least four $I_k\ge1-\alpha$, obtained by conditioning on the constant/switch flag. The tail cost is $O(t^4)b$. Using
$$
h(2b)=2b\log_2(1/b)+2b(\log_2 e-1)+O(b^2),\qquad
\log_2(1/b)=4/t+2,
$$
these inequalities give
$$
I(F;Y)-B_0(t)
\ge e^{-t}t^2 b\,[\log_2 e-O(t)].
$$
The remainder uses $b=2^{-4/t}/4=o(t)$. This matches the upper constant in (1).

### 2. A necessary structure for priors matching the correction

Dividing the scalar term in (3) by its maximum $D(t)b_*(t)/\ln2$ gives $r(1-\ln r)$ with $r=b/b_*(t)$. This is continuously extended at zero and has its unique maximum 1 at $r=1$. It tends to minus infinity as $r\to\infty$. A relative loss $o(1)$ therefore forces $r\to1$. The nonnegative penalties in (3), with $P_1\sim t$ and $P_2\sim t^2/2$, then give
$$
\eta=o(tb),\qquad \zeta=o(b).
$$
The ratio $h(a)/[a(1-a)]$ for $0<a<1$ is at least 4, and its gap from 4 is bounded away from zero on $|a-1/2|\ge\epsilon>0$. This follows from the strictly positive coefficients of the expansion of $h((1+s)/2)/(1-s^2)$ in $s^2$, as in the [finite deletion block estimate](../deletion-channel/2026-12-03-codex-next-deletion.md). Thus $A$ tends to $1/2$ in probability under the tilted priors.

For a waveform row let $u$ denote the conditional probability of the label order $01$ given that the two labels differ. The slot-order entropy identity gives $\zeta=2\mathbb E[A(1-A)h(u)]$, so $\min(u,1-u)$ tends to zero under the tilted priors. Equivalently the probability of the less likely ordering $\min(\Pr(01\mid F,|Y|=2),\Pr(10\mid F,|Y|=2))$ tends to zero under the same priors.

To turn the row conclusion into a waveform conclusion, normalize time to $[0,1]$. For the upward switch with the same one-mass $a$, put $z=\int_0^{1-a}F(s)\,ds$. Then $\int_{1-a}^1 (1-F(s))\,ds=z$, and the $L^1$ distance to the switch is $2z$. The ordered pair with a one before the cut and a zero after the cut has probability $2z^2$ and contributes to the $10$ row probability. Thus small $10$ probability forces proximity to the upward switch, and the complemented argument uses small $01$ probability for the downward switch. Moving the resulting switch to the midpoint has $L^1$ cost $|a-1/2|$. Both terms tend to zero in the stated tilted sense, proving Claim 2.

## Verification

The estimates are analytic. I checked the geometry at count two against the exact two-sample capacity in [the ordered-waveform hierarchy](2026-12-02-codex-sync-highd.md) and the small-count normalizations against the [three-sample reduction](2026-12-02-codex-open-entropy.md) and [its exact capacity calculation](2026-12-02-codex-solve-wave4.md). I searched for “binary Poisson waveform finite duration capacity small duration,” “small mean Poisson sampled binary waveform information capacity constant word,” and “ordered uniform sample times high deletion capacity.” I read Dalai’s finite-block nonconvexity discussion, the Poisson-repeat limit of Aghajan–Duman, and the fixed-deletion upper certificate of Soysal. They address related limits or other Poisson channels. The small-duration exponential correction and its necessary input structure were absent from the sources consulted.

## Dead ends

- **Direct evaluation of the limiting coefficient from small duration.** The uniform estimate (1) implies $B_t/t\to1$ as $t\downarrow0$, whereas the known upper bound on $L$ is strictly below one. Small-time optimal input structure cannot identify a minimizing long-time regime or establish renewal optimality for the asymptotic rate.
- **Dropping all counts after two.** Such a truncation captures the correct exponential scale, but at the optimizing mass $b$ the third-count entropy is of order $t^3 b\log(1/b)=\Theta(t^2 b)$, which changes the leading multiplicative constant. The fourth-count and later terms are one relative order smaller.
- **Formal quarter-benchmark replay.** The [earlier transfer](2026-11-28-m7mdd77-quarter-bound-transfer.md) and [review](2026-12-03-codex-attack-high-deletion.md) identify the exact closed upstream theorem needed by the catalog adapter. A check against the local catalog toolchain would require revalidating the large certificate closure. The finite-duration estimates here avoid that premise and leave the frozen statement without a local replay.

## References

- M. Dalai, “A New Bound on the Capacity of the Deletion Channel with High Deletion Probabilities,” Proc. IEEE ISIT, 499–502, 2011. [Author copy](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf).
- A. Aghajan and T. M. Duman, “Lower Bounds on Deletion Channel Capacity in the High-Deletion Regime via Channel Composition,” 2026, Corollary 6. [arXiv:2611.36585v1](https://arxiv.org/html/2611.36585v1).
- Ö. Soysal, “A New Upper Bound on the Binary Deletion Channel Capacity,” 2026, Theorem 1.1. [arXiv:2609.13351v2](https://arxiv.org/html/2609.13351v2).
