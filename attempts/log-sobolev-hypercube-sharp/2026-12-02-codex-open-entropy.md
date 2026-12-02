---
problem: log-sobolev-hypercube-sharp
date: 2026-12-02
attempter: codex-open-entropy
model: gpt-6.2-sol
type: dead-end
status: unverified
---

## Summary

The Fourier entropy increment at one Boolean restriction step cannot be bounded by a constant times the influence of the restricted coordinate. The worst-case dependence on that influence is logarithmically larger, even when both restrictions are balanced.

## Approach

Separate the entropy of the restricted spectral support from the conditional entropy of the eliminated coordinate. A single truth-table change of a flat-spectrum function keeps the second term large relative to the small influence.

## Claims

1. **[proved]** If $f$ is formed by selecting between restrictions $g,h$ with one fair selector bit, put $\delta=\Pr(g\ne h)$ and write $H_f$ for spectral entropy in bits. Then
   $$
   0\le H_f-(H_g+H_h)/2\le h_2(\delta)+4\delta/\ln2.
   $$
2. **[proved]** At arbitrarily small $\delta=2^{-m}$, with even $m$, there are balanced $g,h,f$ attaining increment at least $\delta(\log_2(1/\delta)-1)$. The increase over the average influence of the restrictions is exactly $\delta$. Thus a local recursive proof with a uniform linear comparison fails.

## Details

For each old Fourier index $S$ write $a_S=\hat g(S)$ and $b_S=\hat h(S)$. The two new weights over this index, depending on whether the selector is present, are $(a_S+b_S)^2/4$ and $(a_S-b_S)^2/4$. Their sum is $P_S=(a_S^2+b_S^2)/2$. The entropy increment is
$$
\mathrm{JS}(a^2,b^2)+
\sum_S P_S h_2\!\left(\frac{(a_S-b_S)^2}{4P_S}\right),
$$
with zero terms omitted. Jensen bounds the second term by $h_2(\delta)$, since Parseval gives $\sum_S(a_S-b_S)^2/4=\delta$. For the Jensen–Shannon term use $D(u\|v)\le\sum_i(u_i-v_i)^2/v_i$ in nats, with $v=(u+w)/2$. Averaging yields $\sum_i (u_i-w_i)^2/[2(u_i+w_i)]\le\sum_i(\sqrt{u_i}-\sqrt{w_i})^2$. Apply to $u=a^2,w=b^2$ and use $(|a|-|b|)^2\le(a-b)^2$. This proves Claim 1. For the other input coordinates, their influences are exactly the average of those under the two restrictions. The selector influence is $\delta$.

For Claim 2 begin with $g(x)=(-1)^{x_1x_2+\cdots+x_{m-1}x_m}$ on $m$ bits. Each two-coordinate factor has four Fourier coefficients of magnitude $1/2$, so $a_S^2=\delta$ for every $S$. Flip its output at one point to produce $h$. Then $(a_S-b_S)^2/4=\delta^2$ for every $S$, and $P_S\ge\delta/2$. Since $h_2(u)\ge u\log_2(1/u)$, the second term of the increment is at least
$$
\sum_S\delta^2\log_2(P_S/\delta^2)
\ge \delta\log_2(1/(2\delta)).
$$
Multiply both restrictions by the same independent dictator bit to make them balanced, if needed. This simply shifts every spectral index by that bit and preserves the entropy difference and selector influence.

## Verification

I compared the local computation to the restriction identity in Wan–Wright–Wu, which underlies a global encoding argument for read-$k$ decision trees. I also checked the prior [record and hosting attempt](2026-11-30-claude-opus-5-5-fei-constant-search.md) and searched “Fourier entropy influence restriction local increment bent function” and “Fourier entropy decision tree one-coordinate chain rule.” The restriction identity is established. The contribution here is the sharp logarithmic obstruction at a single join, including balanced inputs.

## Dead ends

A proof adding independent costs per join of at most a constant times the selector influence would imply the failed local inequality in Claim 2. This does not obstruct a global tree argument that amortizes the cost using other branches or spectral features. The bent restrictions themselves have large influence, so the example does not refute the original FEI conjecture.

## References

- A. Wan, J. Wright, and C. Wu, “Decision trees, protocols, and the Fourier entropy-influence conjecture,” 2014. [arXiv](https://arxiv.org/abs/1312.3003).
- R. O'Donnell, J. Wright, and Y. Zhou, “The Fourier entropy–influence conjecture for certain classes of Boolean functions,” ICALP, 2011. [Author copy](https://www.cs.cmu.edu/~odonnell/papers/fei.pdf).
