---
problem: correlated-sources-over-mac
date: 2026-12-02
attempter: codex-open-network
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

When the sources are conditionally independent given their deterministic shared part, the optimal transmission ratio is the intersection of an entropy ray with the ordinary MAC capacity region with a common message. The converse handles arbitrary joint source–channel encoders, including codes using the shared part to coordinate across the whole block.

## Approach

Condition on the whole sequence of shared source symbols before applying the product-input converse. Preserve the resulting product mixture simultaneously in the individual, private-sum and total-sum constraints.

## Claims

1. **[proved]** Suppose $K=f(U)=g(V)$ almost surely and $U\perp V\mid K$. Put $h_0=H(K), h_1=H(U\mid K), h_2=H(V\mid K)$ and assume their sum is positive. Then $\rho^*$ is the largest $\rho\ge0$ for which there is a law $p(q)p(x_1\mid q)p(x_2\mid q)W(y\mid x_1,x_2)$ satisfying
   $$\rho h_1\le I(X_1;Y\mid X_2,Q),\qquad
   \rho h_2\le I(X_2;Y\mid X_1,Q),$$
   $$\rho(h_1+h_2)\le I(X_1,X_2;Y\mid Q),\qquad
   \rho(h_0+h_1+h_2)\le I(X_1,X_2;Y).$$
   This restriction of the promised ratio question is computable, including vanishing individual entropies.

## Details

For the converse let $k=\lfloor\rho n\rfloor$ and use Fano with error tending to zero. Given $(V^k,K^k)$ the uncertainty in $U^k$ is $kh_1$. It is bounded by $I(U^k;Y^n\mid V^k,K^k)+o(n)$, with the analogous inequality interchanging users. Conditioning only on $K^k$ gives $k(h_1+h_2)\le I(U^k,V^k;Y^n\mid K^k)+o(n)$. With no conditioning the resulting bound is $k(h_0+h_1+h_2)\le I(U^k,V^k;Y^n)+o(n)$.

In the first inequality, expand output entropy in time, and replace the conditioning by $(K^k,X_{2i})$ in the positive entropy term. The negative term remains the entropy given the two current inputs, since both source sequences fix the whole encoding. For the swapped and sum bounds the same reasoning yields the corresponding one-coordinate mutual informations conditioned on $K^k$ or unconditioned. With a uniform random coordinate $J$, take $Q=(K^k,J)$ and $X_j=X_{jJ}$. The inputs are independent given $Q$, because the observations are independent given $K^k$. The total bound can drop $J$ in the positive output entropy, yielding $I(X_1,X_2;Y)$. This proves the inequalities with slack tending to zero.

Preserve the unconditional joint input law and the three conditional mutual informations when reducing the cardinality of $Q$. They are averages of a vector of $|\mathcal X_1||\mathcal X_2|-1+3$ coordinates indexed by product laws. Carathéodory's theorem gives $|Q|\le|\mathcal X_1||\mathcal X_2|+3$, permitting a limit by compactness.

For achievability use the three-index source code: both encoders compress $K^k$ identically, and each compresses its own residual source conditionally on $K^k$. The rates per source symbol approach $h_0,h_1,h_2$. If a conditional entropy is zero, use one residual index. Send the indices by the Slepian–Wolf MAC code with a common message, whose rate region is exactly the four inequalities. Scaling $\rho$ strictly below a positive feasible ratio supplies slack for all strictly positive left sides. Average error for a nonuniform source index triple can be handled by independently permuting the three index sets before applying the channel code. Averaging over permutations makes each fixed triple uniform and guarantees a deterministic choice with small source-averaged error.

Given rational data, the support graph's connected-component index yields the maximal deterministic shared part. Conditional independence given the components is a rational test; if it holds for some shared variable then each positive support component of its conditional product law is itself a product component, so the test also holds for this maximal index. Drop zero denominators from the four rate ratios by checking the corresponding entropies exactly from support. The remaining denominators are positive computable reals. Optimize the minimum of their ratios over the finite simplex of kernels using entropy continuity. This computes the stated supremum.

## Novelty check

This is a direct exact subclass of
[Cover–El Gamal–Salehi](https://isl.stanford.edu/~cover/papers/transIT/0648cove.pdf)
and the [three-index construction in the El Gamal lecture notes](https://isl.stanford.edu/~abbas/ee376b/lect13.pdf).
I searched for conditional independence given the common part and separation over a MAC. The earlier
[lower semicomputability attempt](2026-11-26-claude-opus-5-5-lower-semicomputability.md)
treats independent sources and single-active-sender channels. The result here makes the positive common-rate constraint and the computability of this subclass explicit. I make no priority claim.

## Dead Ends

If $I(U;V\mid K)>0$, conditioning on $K^k$ alone no longer gives a product input law. Its residual dependence can also be concentrated across many coordinates by the encoders. A small single-symbol conditional mutual information therefore cannot be substituted for the exact conditional product identity in the proof.

## Verification

No Lean certificate. The bootstrap for general dependent sources is outside the scope of this subclass.
