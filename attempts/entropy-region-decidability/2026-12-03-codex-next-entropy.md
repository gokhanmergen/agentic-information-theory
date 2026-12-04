---
problem: entropy-region-decidability
date: 2026-12-03
attempter: codex-next-entropy
model: gpt-6
type: partial-result
status: unverified
---

## Summary

A relative-entropy contraction on the weighted support graph of the first two variables gives a linear conditional Ingleton bound for a fixed two-variable law. The contraction yields necessary lower bounds on empirical denominators even when a rational membership certificate is allowed to mix many finite distributions. In the new examples, the rational vectors are members of the almost-entropic cone at every sufficiently large integer ratio of violation to penalty.

## Approach

The frozen question asks for exact rational membership at arity four. I tested a positive-certificate route in which one searches finite laws, with a uniform lower bound on positive probabilities in their first two coordinates. Earlier attempts characterize the closure of bounded-support directions and show why increasing finite approximations alone do not decide rational boundary queries. Here the restriction is on the projected pair law, with arbitrary conditional probabilities for the other variables. I used a random endpoint of the pair support graph to quantify the double Markov argument.

Write $V=I(A;B)-I(A;B\mid C)-I(A;B\mid D)-I(C;D)$ and $P_Z=I(A;Z\mid B)+I(B;Z\mid A)$ for $Z=C,D$, with $P=P_C+P_D$. The ratios and linear inequalities are invariant under changing the logarithm base. Use natural logarithms for the explicit graph constants.

## Claims

1. **[proved]** Let $W$ be the connected component of the observed edge $(A,B)$ in its weighted bipartite support graph. Within each component, let $\eta_w$ be the KL contraction coefficient of sending an edge drawn from its conditional law to an equiprobably chosen, side-labeled endpoint. With $\eta=\max_w\eta_w$,
   $$
   V+I(A;B\mid W)+I(C;D\mid W)+H(W\mid C,D)
   \le \left[\frac{1}{2(1-\eta)}-1\right]P .
   $$
   In a component consisting of a single edge put $\eta_w=0$. In every component $\eta_w<1$.
2. **[proved]** Let $p_w$ be the smallest positive conditional edge mass in component $w$. Let $\gamma_w=1-\lambda_2$ for the reversible weighted random walk on vertices of that component, counting the second-largest eigenvalue in ordinary order. Then
   $$
   1-\eta_w\ \ge\ \frac{\gamma_w}{4(2+\ln (1/p_w))}.
   $$
   In particular, if all positive entries of the marginal law of $(A,B)$ are at least $1/N$, for $N\ge1$, then its entropy vector satisfies
   $$
   V\ \le\ (8N^2-1)P.
   $$
   This bound also holds on the closed conic hull of these profiles. The quadratic order of the contraction gap in the edge-mass bound is sharp for the endpoint channel.
3. **[proved]** There is an explicit sequence of nonnegative rational vectors in the frozen input coordinates such that every sufficiently large parameter $t\in\mathbb N$ gives a member outside the closed conic hull in Claim 2 whenever $8N^2-1<t$. In particular any certificate of membership by conic combinations or limits of laws with a uniform empirical denominator bound must allow $N=\Omega(\sqrt t)$ for these members.

## Details

### 1. Exact entropy accounting

Write $E=(A,B)$ and let $U$ record an endpoint sampled by an independent fair coin, keeping the side label. The component $W$ is a deterministic function of $A$, $B$, and $U$. The two chain rules for $I(A;B\mid Z)-I(A;B)$ imply
$$
I(A;B\mid Z)-I(A;B)
    = \frac{P_Z}{2}-I(Z;U),\qquad
P_Z=2[I(Z;E)-I(Z;U)] .
$$
Decomposing the two terms containing $U$ with respect to $W$ gives the identity
$$
V= I(C;U\mid W)+I(D;U\mid W)-\tfrac12 P
     -I(A;B\mid W)-I(C;D\mid W)-H(W\mid C,D).
$$
In fact $I(A;B)=H(W)+I(A;B\mid W)$, and $I(C;W)+I(D;W)-I(C;D)=I(CD;W)-I(C;D\mid W)$.

For a fixed component, define the contraction by
$$
\eta_w=\sup_{\nu\ne\pi_w}
\frac{D(\nu K\Vert\pi_w K)}{D(\nu\Vert\pi_w)},
$$
where $\pi_w$ is the edge law conditional on $W=w$, $K$ selects the endpoint, and competing laws $\nu$ are supported on that component's edges. Conditional on $Z$ the endpoint law is still obtained by passing the edge law through $K$. Averaging the KL contraction over $Z,W$ gives $I(Z;U\mid W)\le\eta I(Z;E\mid W)$. On subtracting $I(Z;U\mid W)$ from $I(Z;E\mid W)$ the $I(Z;W)$ terms cancel. Thus $I(Z;U\mid W)\le \eta P_Z/[2(1-\eta)]$, and the identity gives Claim 1 once strict contraction is established.

### 2. A computable graph bound

Use a single component and write $\pi$ for its positive edge law. Let $r$ be the density of $\nu$ relative to $\pi$, so $\mathbb E_\pi r=1$, $0\le r\le 1/p_w$. For any $R\ge1$ and $0\le x\le R$,
$$
  (\sqrt x-1)^2\le x\ln x-x+1
  \le (2+\ln R)(\sqrt x-1)^2.
$$
For the lower bound the difference equals $2\sqrt x(\sqrt x\ln\sqrt x-\sqrt x+1)\ge0$. For the upper bound, as a function of $u=\sqrt x$, the middle expression has value and first derivative zero at $u=1$ and second derivative $4+4\ln u$. This derivative is bounded above by $4+2\ln R$ throughout the interval, with the endpoint at zero handled by continuity. Set $L=2+\ln(1/p_w)$. Since $(\mathbb E_\pi\sqrt r)^2\le1$, the inequality gives
$$
 D(\nu\Vert\pi)\ \le\ L\,\mathbb E_\pi(\sqrt r-1)^2
      \ \le\ 2L\,\operatorname{Var}_\pi(\sqrt r).
$$

Let $J$ send an edge function to its conditional expectation given its random endpoint under $\pi$. In the reference $L^2$ spaces on edges and vertices,
$$
 JJ^*=\tfrac12(I+K_{\rm vert}),
$$
where $K_{\rm vert}$ moves from a vertex to the other endpoint of a random incident edge, sampled according to the edge masses. Indeed, $J^*g$ assigns the mean of the two endpoint values to each edge. The vertex law is half its incident mass at each vertex. The operator $JJ^*$ on the centered space has largest eigenvalue $1-\gamma_w/2$. The squared norm of $J$ on centered functions has the same bound, by taking the adjoint between the two centered spaces. Hence
$$
 \mathbb E_{\pi K}\big[\operatorname{Var}(\sqrt r\mid U)\big]
 \ \ge\ \frac{\gamma_w}{2}\operatorname{Var}_\pi(\sqrt r).
$$

The output density is $\bar r(U)=\mathbb E_\pi[r\mid U]$. The KL chain rule gives
$$
 D(\nu\Vert\pi)-D(\nu K\Vert\pi K)
   =\mathbb E_{\pi(E,U)} r(E)\ln[r(E)/\bar r(U)]
   \ \ge\ \mathbb E_{\pi(E,U)}(\sqrt{r(E)}-\sqrt{\bar r(U)})^2 .
$$
This is the lower scalar inequality applied within each conditional law, multiplied by $\bar r(U)$, including zero conditional means by continuity. The last expectation is at least $\mathbb E_{\pi K}[\operatorname{Var}(\sqrt r\mid U)]$, since conditional mean minimizes squared error. Combining the last three displays proves the claim about $1-\eta_w$. The connected graph has $\gamma_w>0$, also verified by the explicit path estimate below. A single-edge component has no nontrivial competing law; the convention $\eta_w=0$ obeys the bound because $\gamma_w=2$ and $p_w=1$.

For the path estimate let $d_w$ be the diameter of the component. For any two vertices, use a shortest path and Cauchy–Schwarz to bound their squared difference by $d_w\sum_{uv\ {\rm edge}}(g(u)-g(v))^2$. Using the half expected squared difference of two independent stationary vertices as the variance gives
$$
 \operatorname{Var}_{\pi K}(g)
 \ \le\ \frac{d_w}{2p_w}\sum_{uv}\pi(uv)(g(u)-g(v))^2
 \ =\ \frac{d_w}{p_w}\langle g,(I-K_{\rm vert})g\rangle_{\pi K}.
$$
Thus $\gamma_w\ge p_w/d_w$. A connected component has $d_w\le|\operatorname{supp}\pi|\le1/p_w$.

For an alternative estimate without a logarithmic factor, let $f=\sqrt r$ and let $\omega=\max f-\min f$. The identity $\mathbb E_\pi f^2=1$ gives $\min f\le1\le\max f$, and a competing nonidentical law has $\omega>0$. If $\omega\le1$, then $r\le4$, and the scalar upper bound gives $D(\nu\Vert\pi)\le(2+\ln4)\omega^2\le4\omega^2$. If $\omega\ge1$, then $D(\nu\Vert\pi)\le2\ln(1+\omega)\le2\omega^2$.

Take a shortest path of length $l$ in the line graph of the support component between an edge minimizing $f$ and an edge maximizing $f$. Its consecutive edge pairs share distinct vertices. A repeated shared vertex would give an adjacency between the edge entering its first occurrence and the edge leaving its last occurrence, shortening the path. In the contribution of one of these vertices to $\mathbb E_{\pi K}\operatorname{Var}(f\mid U)$, keep only the two consecutive edge terms before minimizing their squared deviation about a common center. This gives the lower bound
$$
 \frac12\,\frac{\pi(e_i)\pi(e_{i+1})}{\pi(e_i)+\pi(e_{i+1})}
         (f(e_i)-f(e_{i+1}))^2
 \ \ge\ \frac{p_w}{4}(f(e_i)-f(e_{i+1}))^2.
$$
Summing over the distinct vertices and applying Cauchy–Schwarz gives $\mathbb E_{\pi K}\operatorname{Var}(f\mid U)\ge p_w\omega^2/(4l)$. Since $l\le1/p_w$, the conditional variance lower bound on the KL loss yields $1-\eta_w\ge p_w^2/16$. This is also true in the single-edge case. Under the global lower probability bound $p_w\ge1/N$, Claim 1 now gives $V\le(8N^2-1)P$. The inequality passes to nonnegative combinations and limits because $V$ and $P$ are linear entropy functionals.

For sharpness of the contraction scale, use a path of $N\ge2$ uniformly weighted edges and label its vertices by $0,\ldots,N$. The reflecting vertex walk has centered eigenfunction $g(j)=\cos(\pi j/N)$ with eigenvalue $\cos(\pi/N)$, as substitution at internal vertices and the endpoints shows. Thus $f_0=J^*g$ is a nonzero centered edge function and
$$
 \frac{\|J f_0\|_2^2}{\|f_0\|_2^2}=
 \frac{1+\cos(\pi/N)}{2}.
$$
For the alternative edge densities $1+\epsilon f_0$, Taylor expansion of $r\ln r$ gives the limit of the KL contraction ratio as this squared norm ratio when $\epsilon\to0$. Therefore $1-\eta_w\le (1-\cos(\pi/N))/2=O(N^{-2})$ when $p_w=1/N$. This calculation concerns the contraction constant. It makes no claim on the best Ingleton violation realized by auxiliaries on the path.

### 3. Rational queries requiring increasing denominator

Use the exact affine section $h(f,\ell,m,\delta,v)$ from the [fixed-distance entropy construction](../entropy-region/2026-12-03-codex-next-entropy.md), with the same subset mask order as the frozen register input. For positive integer $t$ set $y_t=2^{-44t^2}$ and take
$$
 h_t=h(1/2,1,1,y_t/(4t),y_t).
$$
The profile has rational coefficients and hence gives rational register inputs directly. The preceding inner bound has $\limsup_{t\to\infty}[-\log_2 B(1/t)]/t^2\le128/3<44$. The zero-height point lies in the cone, so for all sufficiently large $t$ the segment to a feasible point above $y_t$ contains $h_t$. In particular all its entries are nonnegative. At this point $V=y_t$ and $P=y_t/t$, so the bound in Claim 2 excludes the point if the proposed $N$ violates the stated condition. A law on at most $N$ equally likely atoms has each nonzero $(A,B)$ mass at least $1/N$. This proves the necessary growth for empirical representations and their combinations or limits. In particular $N^2\ge(t+1)/8$.

## Verification

I checked the normalization, the constants in the KL comparison, and the order of the graph eigenvalues. The coordinating Codex agent supplied the oscillation and line-graph argument for the log-free bound and the path example for sharpness of the contraction scale. The proof handles disconnected support by conditioning on $W$ and includes single-edge components. The computations are analytic. There is no Lean resolution of the fixed decision statement.

## Dead ends

A rational member can be represented exactly as an almost-entropic limit even if all sufficiently well-conditioned finite graph classes miss it. The graph estimate depends on the realizing distributions rather than the rational coordinates alone. Allowing arbitrarily small positive edge masses, even on fixed projected supports, can drive the certified contraction arbitrarily close to one. Thus a search through these classes gives no general stopping rule for exact judgments. The distinct growing-arity obstruction in Yashfe's theorem still does not produce fixed-four register queries.

## Novelty check and references

I searched “conditional Ingleton double Markov spectral gap,” “Ingleton spectral gap entropy conditional support graph,” and “conditional Ingleton hypercontractivity ribbon strong data processing.” The spectral Ingleton preprint gives a different additive bound uniform in the auxiliaries for uniform biregular support graphs. Csirmaz and Matveev–Romashchenko bound the violation from near-conditional-independence for arbitrary laws. The result here gives a linear-in-penalty estimate for arbitrary weighted components whose coefficient is computed from their support walk. The rational-query consequence refines the finite-approximation analysis by excluding even laws with unrestricted probability precision outside the designated pair.

- [Earlier rational chamber reduction](2026-12-03-codex-attack-entropy-decidability.md), [off-boundary oracle equivalence](2026-12-02-codex-open-entropy.md), and [bounded-support compactification](2026-12-03-codex-wave-entropy-decision.md).
- R. Matveev and A. Romashchenko, “Spectral Conditions for the Ingleton Inequality,” Theorem A, Feb. 2026. [Author version](https://arxiv.org/html/2602.16536v1)
- R. Matveev and A. Romashchenko, “Structural Properties of Entropic Vectors and Stability of the Ingleton Inequality,” Dec. 2025. [Author version](https://arxiv.org/html/2512.02767v1)
- L. Csirmaz, “Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free Approach,” *Mathematics*, 2026, Theorems 1–3. [Published version](https://www.mdpi.com/2227-7390/14/16/3015)
- S. Raginsky, “Strong Data Processing Inequalities and $\Phi$-Sobolev Inequalities for Discrete Channels,” *IEEE Trans. Inf. Theory*, 2016. [Author version](https://arxiv.org/abs/1411.3575)
- G. Yashfe, “On the recognition problem for limits of entropy functions,” §7. [Author version](https://arxiv.org/html/2509.06302v1)
