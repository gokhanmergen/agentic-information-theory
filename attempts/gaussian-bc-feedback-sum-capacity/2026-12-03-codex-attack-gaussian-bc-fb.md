---
problem: gaussian-bc-feedback-sum-capacity
date: 2026-12-03
attempter: codex-attack-gaussian-bc-fb
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Gaussian broadcast feedback gives no first-order sum-rate gain for causal schemes whose total peak block energy vanishes. A uniform likelihood expansion identifies exactly which parts of the encoder carry first-order information for each independently chosen message. The remainder is relative to expected energy and the constant is independent of block length, so the result covers rare active message values and changing feedback policies within the peak-energy regime.

## Approach

The [energy-accounting attempt](2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md) characterizes a refutation by a finite scheme with mutual information per unit energy greater than $1/2$ nat. I tried to derive this efficiency uniformly by replacing the channel path with a zero-input Gaussian reference. The score projections give the first-order bound. Controlling the nonlinear likelihood remainder relative to the actual energy requires a peak bound on the whole feedback block.

## Claims

1. **[proved]** Use normalized gains and noises as in the symmetric frozen channel. Let $U_1,U_2$ be independent finite messages of arbitrary priors, $X_i=f_i(U_1,U_2,Y_1^{i-1},Y_2^{i-1})$ a measurable causal scheme, and $E_P=\mathbb E_P\sum_i X_i^2$ its actual expected energy. Suppose $\sum_i X_i^2\le\varepsilon$ almost surely. Let $Q$ denote evaluation of the same maps on independent zero-input Gaussian output sequences and the same independent messages, with $E_Q=\mathbb E_Q\sum_iX_i^2$. In this reference experiment define
   $$
   P_{k,i}X_i=\mathbb E_Q[X_i\mid U_k,Y_k^{i-1}]-\mathbb E_Q[X_i\mid Y_k^{i-1}].
   $$
   As $\varepsilon\downarrow0$, uniformly over all such schemes and blocklengths,
   $$
   \begin{aligned}
   E_P &= E_Q+O(\sqrt\varepsilon\,E_Q),\\
   I_P(U_k;Y_k^n)&=\tfrac12\sum_i\|P_{k,i}X_i\|_{L^2(Q)}^2
                    +O(\sqrt\varepsilon\,E_Q),\\
   \tfrac12 E_P-\sum_k I_P(U_k;Y_k^n)
       &=\tfrac12\sum_i\|X_i-P_{1,i}X_i-P_{2,i}X_i\|_{L^2(Q)}^2
                    +O(\sqrt\varepsilon\,E_P).
   \end{aligned}
   $$
   Thus any family with vanishing total peak block energy and positive expected energy has limiting upper efficiency at most $1/2$ nat per unit energy. If the efficiency tends to $1/2$, the residual squared norm divided by $E_P$ tends to zero.
2. **[proved]** For finitely many receivers with gains $h_k$ and a fixed positive-definite covariance $\Sigma$ of the simultaneous Gaussian noises, the same estimate for receiver $k$ has leading multiplier $h_k^2/(2\Sigma_{kk})$. In particular, with independent messages and vanishing total peak block energy, the limiting upper sum efficiency is at most $\max_k h_k^2/(2\Sigma_{kk})$, the largest single-user efficiency.

## Details

Use nats. The proof treats the covariance in Claim 2, and the sharper residual identity in Claim 1 will follow for equal normalized gains. Under $Q$, let the noiseless-reference feedback inputs to the maps be the unit-time increments of a Brownian vector $\Sigma^{1/2}B$, where $B$ is standard and independent of the messages. Put $u_t=\Sigma^{-1/2}h\,X_i$ on time interval $(i-1,i]$, where $h$ is the gain vector and $X_i$ evaluates the original map on past increments. The filtration includes all messages at time zero. Write $\gamma=h^\top\Sigma^{-1}h$, $A=\int_0^n\|u_t\|^2dt$, and $b=\gamma\varepsilon$. We have $A=\gamma\sum_iX_i^2\le b$. The joint likelihood of the actual channel relative to the reference is the terminal value of the stochastic exponential
$$
L_t=\exp\left(\int_0^t u_s\,dB_s-\tfrac12\int_0^t\|u_s\|^2ds\right).
$$
By Girsanov, under $L_n\,dQ$ the actual innovations are independent Gaussian increments and the original maps drive the causal channel. The prior is preserved since $L_t$ is a martingale started at one, even conditionally on the messages. The uniform bound on $A$ ensures the exponential is a true martingale with finite moments of every fixed order. Equivalently, at integer times the formula is the elementary product of the Gaussian shift likelihoods conditional on the past. Each factor is strictly positive, so the almost-sure peak bound is equivalent under these two finite-path laws.

### Uniform likelihood remainder

Set $D_t=L_t-1$, $S_t=\int_0^t u_s\,dB_s$, and $R_t=D_t-S_t=\int_0^t D_su_s\,dB_s$. By the Itô isometry and Doob's $L^2$ maximal inequality,
$$
\mathbb E_Q D_n^2
\le 2\mathbb E_Q A+2b\,\mathbb E_Q\sup_{t\le n}|D_t|^2
\le 2\mathbb E_Q A+8b\,\mathbb E_QD_n^2 .
$$
Thus $\|D_n\|_2^2=O(\mathbb E_Q A)$ and
$\|R_n\|_2^2\le b\,\mathbb E_Q\sup|D_t|^2=O(b\,\mathbb E_Q A)$ for all sufficiently small $b$. For the third moment, the Burkholder–Davis–Gundy inequality applied to $D$ and $L_s^2\le2+2D_s^2$ give
$$
\mathbb E_Q\sup|D_t|^3
 \le C\,\mathbb E_Q A^{3/2}+C b^{3/2}\mathbb E_Q\sup|D_t|^3.
$$
Absorb the last term for small $b$, and use $A^{3/2}\le\sqrt b A$. All constants are absolute at these fixed moment orders. The expected energy comparison follows directly:
$$
|\mathbb E_P A-\mathbb E_Q A|
    =|\mathbb E_Q[D_n A]|
    \le \|D_n\|_2\sqrt{b\,\mathbb E_Q A}
    =O(\sqrt b\,\mathbb E_Q A).
$$
The case $\gamma=0$ is identically uninformative and is omitted below.

For any observed sub-$\sigma$-field $\mathcal F$ at the end of the experiment, its marginal density is $1+\mathbb E_Q[D_n\mid\mathcal F]$. The scalar remainder of $(1+d)\ln(1+d)$ after subtracting $d+d^2/2$ has magnitude $O(|d|^3)$ for $d\ge-1$, including the continuous value at $d=-1$. Conditional Jensen and the third-moment bound control the integrated remainder by $O(\sqrt b\,\mathbb E_Q A)$. In the quadratic term we may replace $D_n$ by $S_n$, with the same error by Cauchy–Schwarz, the $L^2$ bound on $R_n$, and $\|S_n\|_2^2=\mathbb E_Q A$. Uniformly in the observed variables,
$$
D(P|_{\mathcal F}\,\|\,Q|_{\mathcal F})
    = \tfrac12\|\mathbb E_Q[S_n\mid\mathcal F]\|_2^2
       +O(\sqrt b\,\mathbb E_Q A).
\tag{1}
$$

### Message-specific scores

Take the difference of (1) on $(U_k,Y_k^n)$ and on $Y_k^n$. Under $Q$ the two variables are independent and the $U_k$ marginal is unchanged under $P$, so this difference of divergences is exactly $I_P(U_k;Y_k^n)$. The difference of quadratic terms is half the norm squared of the difference of score projections, by the tower property. In the Gaussian reference experiment the score is $\sum_i X_i h^\top\Sigma^{-1}Y_i$, where $Y_i$ is the vector of reference increments. Conditional on one current coordinate $Y_{k,i}$, the conditional mean of $h^\top\Sigma^{-1}Y_i$ is $(h_k/\Sigma_{kk})Y_{k,i}$. The other current coordinates and all future observations are independent of $X_i$ given the requisite past under the reference. Thus the difference of projections is
$$
\frac{h_k}{\Sigma_{kk}}\sum_i Y_{k,i}\,
  \left(\mathbb E_Q[X_i\mid U_k,Y_k^{i-1}]
                     -\mathbb E_Q[X_i\mid Y_k^{i-1}]\right).
$$
Its terms are orthogonal across time under $Q$, by independence of the next Gaussian increment and the past. The leading coefficient is therefore $h_k^2/(2\Sigma_{kk})$ times the sum of the squared projection norms, as claimed.

For each $i$, $P_{k,i}$ is the orthogonal projection onto the space of functions of $(U_k,Y_k^{i-1})$ whose conditional mean given $Y_k^{i-1}$ is zero. These spaces are mutually orthogonal even if the Gaussian receiver histories are correlated. Conditional on *all* past histories under $Q$, the messages are still independent and each centered function has mean zero, so cross products vanish. Therefore
$$
\sum_k \|P_{k,i}X_i\|_2^2
   =\|X_i\|_2^2-\|X_i-\textstyle\sum_k P_{k,i}X_i\|_2^2 .
$$
Sum this identity, use (1) and the energy comparison, and specialize to the two symmetric unit-gain users for Claim 1. Weighting each squared norm by at most the largest $h_k^2/(2\Sigma_{kk})$ proves the general sum bound in Claim 2. Sending a single user's small-amplitude antipodal symbol to the strongest receiver reaches that first-order efficiency.

## Verification

I checked the causal likelihood for the exact frozen channel, the independence required in each conditional projection, and the relative error estimate for expected energy. The expansion allows merely measurable feedback maps and a changing blocklength because only total peak energy enters the martingale remainder. I searched “Gaussian broadcast feedback low SNR peak block energy,” “feedback Gaussian likelihood small amplitude Fisher information,” and “Gaussian broadcast feedback capacity per unit energy.” The I-MMSE and Gaussian continuous-time references below give the estimation identities and related representations. I did not find the message-projection expansion or a relative remainder uniform over blocklength in those sources. This attempt has no Lean certificate.

## Dead Ends

The reference expansion controls the likelihood through the total peak block energy. It does not bound the remainder by average power when a low-power strategy uses occasional finite-energy feedback blocks. In particular the previous energy-accounting characterization permits a fixed superletter of nonvanishing peak energy to be diluted with silence. The uniform estimate here excludes a first-order gain for vanishing-peak blocks and leaves the unrestricted low-SNR slope and frozen equality open.

## References

- D. Guo, S. Shamai and S. Verdú, “Mutual information and minimum mean-square error in Gaussian channels,” *IEEE Trans. Inf. Theory*, 51(4):1261–1282, 2005. [Author version](https://arxiv.org/abs/cs/0412108).
- T. Duncan, “On the calculation of mutual information,” *SIAM J. Appl. Math.*, 19(1):215–220, 1970. [DOI](https://doi.org/10.1137/0119020).
- X. Liu and G. Han, “On Continuous-Time Gaussian Channels,” *Entropy*, 21(1):67, 2019. [Published article](https://doi.org/10.3390/e21010067).
- [Earlier energy-accounting attempt](2026-12-01-claude-opus-5-5-energy-accounting-low-snr.md), [enhanced-receiver converse](2026-12-01-claude-opus-5-5-enhanced-receiver-gap.md), and [independent audit](2026-12-02-gemini-audit.md).
