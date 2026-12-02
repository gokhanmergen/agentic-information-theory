---
problem: primitive-relay-channel-bsc
date: 2026-12-02
attempter: codex-open-network
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The optimal finite relay quantizer for a binary repeated source symbol can be found exactly. The relay's bins can be chosen as intervals in the likelihood-ratio order, even though the objective includes the destination's side observation. This reduces the majority-witness search to a Hamming-count dynamic program.

## Approach

Minimize conditional entropy after quantization. The cost of each bin is its mass times a concave function of its posterior probability. A tangent to that function at each bin posterior assigns observations to intervals without increasing the cost.

## Claims

1. **[proved]** For a binary source label $U$ and finite observations $Y,Z$ conditionally independent given $U$, suppose each supported relay symbol $z$ has posterior $q_z=P(U=1\mid Z=z)$ strictly between zero and one. Given a fixed number $K$ of relay labels, a quantizer maximizing $I(U;Y,J)$ can be chosen deterministic with cells that are consecutive in the order of $q_z$. Symbols with identical posterior can be merged before quantizing.
2. **[proved]** For $n$ repetitions of the binary input of the primitive BSC instance, the candidate cells are intervals among $0,\ldots,n$ relay Hamming counts. The optimum over all $K$-label quantizers is obtained by a dynamic program with $O(Kn^2)$ transitions. For rational crossovers and prior, one can compare the objective values exactly by rational arithmetic, including ties.

## Details

The quantizer ranges over a product of finite probability simplices. Mutual information is convex in the channel law at fixed input distribution and the law of $(Y,J)$ is affine in the quantizer. A deterministic maximizer therefore exists. For any quantizer cell $j$ with positive mass $w_j$ and posterior $\bar q_j$, conditional independence gives
$$H(U\mid Y,J)=\sum_j w_j g(\bar q_j),$$
where $g(q)$ is $H(U\mid Y)$ with prior $P(U=1)=q$ and the original channel to $Y$. The function $g$ is concave because conditional entropy is concave in the joint law, and differentiable in the open interval using entropy differences after omitting identically zero probabilities.

At a minimizing partition give each cell the tangent line $\ell_j$ to $g$ at its $\bar q_j$. Its old cost is exactly $\sum_z P_Z(z)\ell_{J(z)}(q_z)$ by linearity. Reassign each $z$ to a line of minimum value at $q_z$. Its new true cost is at most the sum of these tangent costs, by concavity at its new cell means. It cannot be strictly better than the optimum. The set where a line lies at or below all the others is an interval since every pairwise comparison is affine. Remove duplicates and assign isolated ties to one neighboring interval, so the resulting nonempty cells are consecutive and identical posteriors need only one label.

For repetitions of either binary word $0^n$ or $1^n$, the likelihood ratio is monotone in the number of ones. Destination Hamming count is also sufficient. To implement the dynamic program, precompute the cost of each interval $[i,j]$ as its probability times $g$ at its posterior, using the binomial count probabilities and the conditional entropy on the destination counts. The optimum for a prefix and a label budget is the minimum over the starting count of its last cell, plus the optimum for the preceding prefix with one fewer label. Empty labels can be omitted. Every full partition cost is a rational linear combination of logarithms of positive rationals. Multiplying the difference of two costs by a common denominator and exponentiating gives an exact rational product comparison. This can be expensive in bit complexity but needs no floating-point tolerance.

Repeating the induced finite channel with outer coding gives the ordinary block lower bound $I(U;Y,J)/n$ at pipe rate $\log_2 K/n$. For $K=2$ only a threshold and the fixed input prior need be evaluated.

## Novelty check

I checked [Kurkoski–Yagi](https://arxiv.org/abs/1107.5637) and searched for likelihood-ratio quantization with primitive relay side information. Their consecutive-cell method covers the no-side-observation case. The concave conditional entropy argument above supplies the extension for side observations independent given the binary label. The
[Lean disproof attempt](2026-12-02-claude-opus-5-5-lean-disproof.md)
and the [finite-block witnesses](2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md)
supply the repository motivation.

## Dead Ends

An optimal quantizer for two possible source words does not imply a capacity converse. With a larger source codebook the posterior is a point in a simplex of dimension greater than one, and the interval ordering disappears.

## Verification

No new numerical or Lean certificate. The algorithm specifies the count probabilities, interval cost and exact comparison rule.
