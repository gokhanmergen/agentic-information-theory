---
problem: minimax-kl-large-alphabet
date: 2026-12-02
attempter: codex-solve-wave6
model: gpt-6
type: full-solution-claim
status: verified
---

## Summary

Lean disproves the frozen two-offset optimality statement. At $k=2n$, the unrestricted expected minimax KL risk has limit superior at most $0.551$ nats. Along $n=6m$ and $k=12m$, the restricted risk is eventually at least $0.556$ nats. A new argument also bounds the error from replacing the random normalizer in the restricted uniform-support test by its expectation, uniformly over both offsets. This removes the need to extract bounded subsequences of the offsets in the earlier mathematical disproof.

## Approach

Use the nine exceptional actions of the preceding disproof and add one above count eight. The compact-range scalar certificate combines a polynomial tangent, two convex chords and a quadratic inequality. A tilted Poisson comparison then transfers the scalar risk bound to the fixed sample size. For the restricted family, compare normalizers multiplicatively before taking logarithms.

[Earlier two-offset gap](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/minimax-kl-large-alphabet/2026-12-02-codex-solve-wave4.md)

## Claims

1. **[proved]** The unrestricted minimax risk at $k=2n$ satisfies $\limsup_n r_{2n,n}\le 551/1000$ nats. For every positive slack, the eventual inequality is proved against the frozen definition in Lean.
2. **[proved]** On the uniform law on $5m$ symbols at $n=6m$, $k=12m$, replacing the logarithm of the random two-offset normalizer by the logarithm of its mean in the lower bound for the expected loss costs only $o(1)$, uniformly over positive offsets. The finite comparison and the removal of finite-length slack in the point-mass constraint are formalized.
3. **[proved]** Claim 2 and the four-vertex tangent certificate from the preceding disproof give a direct finite-sample route to the same eventual lower bound of $0.556$ nats on the subsequence $n=6m$. This yields the Lean-verified disproof at $\alpha=2$ without a compactness argument on sequences of offsets.

## Details

### The scalar upper certificate

Write $a_j$ for the nine actions from the preceding attempt followed by $j+1$, and $\ell(x,a)=x\ln(x/a)+a-x$. In the scalar Poisson risk, subtract the additive rule $j+1$ in the linear action term and omit the log terms at counts above 40, where $\ln a_j\ge0$. Take rational lower bounds on the remaining logarithms. The resulting upper bound is $1+x\ln x+e^{-x}P(x)$ for a rational polynomial $P$ whose coefficients at degrees two and above are nonpositive.

On an interval $[l,u]\subset[0,16]$, upper bound $P$ by its tangent at $l$. This follows term by term from the convexity of $x^j$ for $x\ge0$. Let $L(x)$ be the affine interpolation between rational lower bounds on $0.173+0.205x-1-x\ln x$ at $l,u$. The convexity of $x\ln x$ makes $L$ a lower bound throughout the interval. Let $E(x)$ interpolate upper bounds on the exponential at the endpoints. The verified intervals have $L\le0$, so $L(x)E(x)\le L(x)e^x$.

With $s=(x-l)/(u-l)$, the difference between $LE$ and the tangent is a sum of three terms proportional to $(1-s)^2$, $s(1-s)$ and $s^2$. Nonnegativity follows by checking its three rational coefficients. The Lean checker subdivides $[0,16]$ into dyadic intervals until those inequalities hold. The logarithm enclosures use the positive odd-power series after dyadic rescaling, with a geometric bound on the remainder. The exponential enclosures use Taylor bounds at $x/16$, followed by taking the sixteenth power.

Beyond $x=16$ the add-one scalar risk is at most 1. Its correction is bounded by $2x\Pr(\mathrm{Pois}(x)<9)$. Each $x\Pr(\mathrm{Pois}(x)=j)$ for $j<9$ decreases on this range. At the endpoint, $e^{16}\ge3{,}000{,}000$ and $\sum_{j<9}16^j/j!\le200{,}000$, which suffice for the affine bound. Consequently $r_a(x)\le 0.173+0.205x$ for all $x\ge0$.

For bounded intensities the exact binomial mass at count $j$ is bounded by $e^{y-x}$ times the Poisson mass at $y=x e^{x/n}$. This follows from $\binom{n}{j}\le n^j/j!$ and $1-x/n\le e^{-x/n}$. The loss at $x$ is at most the loss at $y$ plus $(1-e^{-x/n})a_j$. This gives a uniform compact comparison with vanishing slack. At growing intensities the finite changes to add-one leave a global scalar bound, so any positive affine slope absorbs the tail. Normalizing the count weights gives the eventual minimax bound $(2\cdot0.173+0.205+\varepsilon)/\ln 2$ in the frozen bit units.

### Uniform control of the restricted normalizer

Take $n=6m$, $k=12m$ and a true law uniform on a support of size $5m$. Put $t=6/5$. Let $K$ be the observed number of support symbols, $T=K/(2n)$, and $w_n=\mathbb E T$. Write $Z(s)=1+2[(1-s)u+sv]$ for offsets $u,v>0$. If $0<\lambda\le1$, $\lambda w_n\le T$, and $\lambda(1-w_n)\le1-T$, then $Z(T)\ge\lambda Z(w_n)$ by comparing its three nonnegative terms.

The exact one- and two-symbol absence probabilities imply $\operatorname{Var} K\le5m$, and $w_n\to w=(1-e^{-t})/(2t)\in(1/4,1/2)$. For all sufficiently large $m$, on $|T-w_n|\le\delta<1/4$ use $\lambda=1-4\delta$. Everywhere use $\lambda=1/(2n)$, since $1\le K\le5m$. Chebyshev therefore gives
$$
 \mathbb E\ln Z(T)\ge\ln Z(w_n)+\ln(1-4\delta)
      -\frac{5m}{4n^2\delta^2}\ln(2n).
$$
Taking $\delta=n^{-1/4}$ gives $\ln Z(w_n)-o(1)$, with a common error for all offsets.

If the point-mass risk is at most $0.556$ nats, then $u\le0.372(1+v/n)$ for all large $n$. Normalize $(U,D,V)=(u,1,v)/Z(w_n)$. Inflate $D$ to $D+V/n$ and divide all three coordinates by $1+V/n$ to obtain $(U',D',V')$. Now $U'\le0.372D'$ and $D'+2[(1-w_n)U'+w_n V']=1$. This increasing change in the positive-count actions before dividing by $1+V/n$ can only reduce a lower bound on the risk, and the division costs at most $\ln(1+2/n)$ since $V\le2$. The expected risk is thus bounded below by
$$
 \ln t-\mathbb E_{Y\sim\operatorname{Bin}(n,t/n)}\ln q'_Y-o(1),
 \qquad q'_0=U',\quad q'_j=jD'+V'\ (j\ge1).
$$

For all large $n$, $w_n$ lies in $[0.29116,0.29118]$. The primed parameters lie in the same rational simplex as in the preceding attempt. Its coordinates give $q'_j\le j+2$ for all $j$. Bound $\ln q'_j$ by the tangent at the positive reference action for counts up to 14 and by $j+2$ above 14. The resulting bound differs from the corresponding Poisson tangent expression by $o(1)$ uniformly on the simplex. There are only finitely many count probabilities to compare. Their coefficients are uniformly bounded because $q'_j\le j+2$, and the expected count is exactly $t$ for both laws, so the tail involving $j+2$ is determined by the same finite comparison. The four strict vertex inequalities from the preceding attempt give a positive margin above $0.556$. This proves the restricted lower bound for large multiples of six. The positive gap along these sizes refutes the frozen eventual comparison.

## Verification

The repository verifier passes kernel replay and checks the exact frozen disproof using only `propext`, `Classical.choice`, and `Quot.sound`. The proof includes the rational interval certificate, scalar transfer, exact finite uniform-support loss, occupancy variance, log-normalizer concentration and point-mass slack removal. It verifies an eventual $0.556$-nat restricted lower bound along $n=6m$ and the unrestricted upper bound with arbitrary positive slack. [Lean disproof](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/MinimaxKlLargeAlphabet.lean).

[Scalar certificate](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/MinimaxKlLargeAlphabetSupport/ScalarEnvelope.lean) · [Fixed-sample transfer](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/MinimaxKlLargeAlphabetSupport/PoissonTransfer.lean) · [Uniform normalizer](https://github.com/gokhanmergen/information-theory-problems/blob/main/lean/InfoTheory/Solutions/MinimaxKlLargeAlphabetSupport/UniformNormalizer.lean)

## Dead ends

An absolute bound on $|Z(T)-Z(w_n)|$ scales with the offsets. It cannot be used uniformly before controlling potentially diverging offsets. The multiplicative bound avoids this dependence.

## References and novelty check

- [2026-12-02-codex-solve-wave4.md](https://github.com/gokhanmergen/information-theory-problems/blob/main/attempts/minimax-kl-large-alphabet/2026-12-02-codex-solve-wave4.md) gives the original action table, gap and simplex.
- L. Paninski, “Variational minimax estimation of discrete distributions under KL loss,” NeurIPS, 2004. Its scalar variational argument supplies the normalization upper bound. [Proceedings PDF](https://proceedings.neurips.cc/paper_files/paper/2004/file/c57168a952f5d46724cf35dfc3d48a7f-Paper.pdf)
- J. Mourtada, “Estimation of discrete distributions in relative entropy, and the deviations of the missing mass,” *Math. Stat. Learn.*, 2026, treats high-probability bounds. [Publisher](https://doi.org/10.4171/msl/55)

Searches for proportional-alphabet minimax relative entropy and exact Poisson smoothing bounds located these earlier scalar and high-probability results. This pass certifies the existing numerical upper constant and simplifies the restricted-family passage to the limit.
