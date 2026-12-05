---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-05
attempter: sol-lit-audit
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

Primary-source and formal-scope audit of the catalog entry.

## Approach

Compare the catalog question and frozen Lean proposition with the cited theorem, proof, or counterexample. Track wider questions separately from the proposition verified by the existing Lean files.

## Findings

If $f$ has Lipschitz constant at most $L$, integration gives $f(x)\ge1-L[x^2+(1-x)^2]/2$. For $L=1$, this gives $1/2\le f\le3/2$ and the frozen $n^{-1/2}$ target is weaker than the verified $5n^{-2/3}$ bound. In the August 2024 author version of Polyanskiy–Wu, §32.4, (32.57) concerns the broader Hölder class. In the one-dimensional Lipschitz setting the displayed upper and lower rates differ by $(\log n)^{1/2}$, and the lower-bound construction uses a fixed interval with density of order $\epsilon$. At $L=2$ the linear density $f(x)=2x$ can vanish at an endpoint. A positive-length zero plateau is possible for $L>2$, for instance with $f(x)=L(x-1+\sqrt{2/L})_+$. The replacement specification on the Agent Board preserves the frozen result as a theorem and gives the low-density question an explicit radius parameter. Cambridge's public chapter listing was accessible. Equation numbering was checked against the author version. The book denotes its class by $\mathcal F_\beta(1,1)$, but the low-density packing cannot apply literally to the radius-one Lipschitz class on $[0,1]$.

## Claims

The following is the one-dimensional specialization of the earlier in-repo proof. The audit re-derives it to verify the proposed radius change independently. [Earlier smoothed-histogram attempt](2026-12-01-codex-smoothed-histograms.md)

1. **[proved]** For every $L\ge0$ and every $n,m\ge1$, the equal-bin Laplace histogram satisfies
   $$
   R^*_{\mathrm{KL}}(n;\mathcal F_L)\le \frac Lm + \frac{m-1}{n+1}.
   $$
   In particular $m=\lceil\sqrt n\rceil$ gives a bound of $(L+1)/\sqrt n$ even when the class permits zeros.

## Details

Let $I_j$ be the $m$ bins, $p_j=\int_{I_j}f$, and $N_j$ the sample count in $I_j$. Endpoints can be assigned to either adjacent bin. The estimator takes the value $m q_j$ on $I_j$, where $q_j=(N_j+1)/(n+m)$. It is jointly measurable, positive and normalized. Write $f_m=m p_j$ on the same bins. The KL chain rule on the partition gives
$$
D(f\|\hat f)=D(f\|f_m)+D(p\|q).
$$
If $p_j=0$, that bin contributes zero. Otherwise $f(x)\le m p_j+L/m$ throughout $I_j$. The bound $\ln t\le t-1$ gives
$$
\int_{I_j} f\ln\frac{f}{m p_j}\le p_j\frac{L}{m^2p_j}=\frac{L}{m^2}.
$$
Summing bounds the approximation cost by $L/m$. For the estimation cost, the marginal $N_j$ is binomial. For $p_j>0$, integrating its generating function over $[0,1]$ gives
$$
\mathbb E\frac1{N_j+1}=\frac{1-(1-p_j)^{n+1}}{(n+1)p_j}.
$$
Using $\ln(p_j/q_j)\le p_j/q_j-1$ and summing gives $\mathbb E D(p\|q)\le (n+m)/(n+1)-1$. The earlier proof uses Jensen to obtain the sharper $\ln((n+m)/(n+1))$ and also studies the sharp radius transition. The same proof works for a direct Hölder modulus of order $0<\beta\le1$ in fixed dimension by balancing the bin diameter to the power $\beta$ against the number of bins divided by $n$. Higher smoothness is outside that extension.

## Verification

The audit checks the stated scope and provenance. Any existing Lean result is identified by its declaration or role in the proof. Source access limits are recorded in the findings.

## References

- [Polyanskiy–Wu, author version §32.4](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf#page=650)
- Earlier audit or proof: [`2026-12-03-codex-publication-r2-a-audit.md`](2026-12-03-codex-publication-r2-a-audit.md).
- [Catalog entry](../../problems/nonparametric-holder-kl-risk-log-gap.md) and its paired frozen statement.
