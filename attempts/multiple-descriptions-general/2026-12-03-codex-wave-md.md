---
problem: multiple-descriptions-general
date: 2026-12-03
attempter: codex-wave-md
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

For the fair binary source with Hamming distortion, the operational side distortions obey an explicit stability bound around the no-excess sum-rate line at every central distortion below $1/2$. A local transport analysis improves the earlier quartic converse coefficient by a factor of about 136 at zero central distortion. It also gives the exact quadratic coefficient of the full Zhang–Berger region at every fixed positive central distortion below $1/2$.

## Approach

I tried to single-letterize the dependence budget between the two descriptions. An exact relative-entropy budget controls both that dependence and the failure of the posterior about each source bit to be the optimal reverse binary symmetric channel (BSC) from the central decoder. Wringing still loses one power in converting description dependence to per-letter distortion constraints. The posterior budget locates the correct no-excess line, and the local equality cases of binary transport sharpen the resulting bound. In the Zhang–Berger region there is no wringing loss, so the entropy costs and first-order distortion tradeoff can be optimized jointly.

Let $h$ denote binary entropy in bits. Fix central distortion $d\in[0,1/2)$ and put
$$
 s=\sqrt2-1,\qquad q=1-1/\sqrt2,\qquad A=1-2d,\qquad
 D_*(d)=d+As/2,\qquad K=1/(\ln 2\,q^2).
$$
Write $\Delta=D_*(d)-(D_1+D_2)/2$ and $\sigma=R_1+R_2-1+h(d)$. The formulas use the fair-bit Hamming instance of the frozen statement. $\sigma$ is nonnegative on the operational and Zhang–Berger regions.

## Claims

1. **[proved]** Every operationally achievable point satisfies
   $$
   \Delta\le \sqrt{2\ln2}\,
   \max_{0\le z\le \min(\sigma,h(d))}
      \bigl[\sqrt A(\sigma-z)^{1/4}+\sqrt z\bigr].
   $$
   At $\sigma=0$ this recovers the known no-excess side-sum threshold for every $d<1/2$. At $d=0$ it recovers the prior explicit wringing bound.
2. **[proved]** At each fixed $d$, the operational bound sharpens as $\sigma\downarrow0$ to
   $$
   \Delta\le \bigl(\sqrt{2 A/K}+o(1)\bigr)\sigma^{1/4}.
   $$
   Thus for positive deficits tending to zero the asymptotic lower coefficient in $\sigma\ge (K^2/(4A^2)-o(1))\Delta^4$ is valid. At $d=0$ the prior coefficient is $1/(4\ln^2 2)$, giving an improvement factor $K^2\ln^2 2=q^{-4}$.
3. **[proved]** Fix $0<d<1/2$. As $\Delta\downarrow0$ the least excess in the closed Zhang–Berger region with $D_1=D_2=D_*(d)-\Delta$ satisfies
   $$
   \sigma_{\rm ZB}=K\Delta^2+o(\Delta^2).
   $$
   The same coefficient holds if the two side distortions are constrained only through their sum. The converse covers all finite common auxiliaries and their time-sharing closure.

## Details

### 1. A joint budget for dependence and the central posterior

For a deterministic length-$n$ code let $M=(M_1,M_2)$ be the descriptions, $Y_0^n$ the central reconstruction, and $Y_j^n$ the side reconstructions. Work first with actual message rates $\rho_j$ and mean central distortion at most a reference $0<d<1/2$. Set
$$
 \omega=I(M_1;M_2)/n,\qquad
 z=\frac1n\sum_i \mathbb E
   D_{\rm bits}(P_{X_i\mid M}\|\operatorname{BSC}(d)_{Y_{0i}}).
$$
The cross entropy in each summand, averaged over coordinates, equals $h(d)+(\bar d_0-d)\log_2((1-d)/d)\le h(d)$, where $\bar d_0$ is the actual central distortion. Hence $z\le h(d)$. The source is uniform on $n$ bits, and the descriptions are deterministic, so
$$
 n(\omega+z)\le H(M_1)+H(M_2)-n+nh(d)
       +H(X^n\mid M)-\sum_i H(X_i\mid M)
       \le n(\rho_1+\rho_2-1+h(d)).
$$
In particular $\omega$ and $z$ spend a single excess budget.

For $\tau>0$ wring the side reconstructions as in the December 1 attempt. Start with constant $W$ and append one $Y_{1i}$ whenever $I(Y_{1i};Y_{2i}\mid W)>\tau$. Each append reduces $I(Y_1^n;Y_2^n\mid W)$ by at least that much, by the chain rule and data processing. The starting value is at most $n\omega$. At termination,
$$
 I(Y_{1i};Y_{2i}\mid W)\le\tau\quad\text{for all }i,qquad
 \frac1n\sum_i I(X_i;W)\le H(W)/n\le \omega/\tau.
$$
The entropy bound uses the independence of the $X_i$.

Write $\mathbb E_*$ for the average over a uniform coordinate $i$ and the law of $W$. In each such slice set $t=P(Y_{0i}=1\mid W)-1/2$. Replace the conditional posterior of $X_i$ given $M$ by the reverse BSC from $Y_{0i}$. The mean of the resulting bit in the slice is $1/2+At$. Let $v$ be the conditional expected total variation between the original posterior and the BSC. Pinsker and Jensen imply
$$
 \mathbb E_*v^2\le z/L,\qquad
 |At|\le |P(X_i=1\mid W)-1/2|+v,qquad
 L=2/\ln2.
$$
The original conditional source bias has mean square at most $\omega/(L\tau)$ by the same inequality. If $d_Y$ is the conditional sum of Hamming distortions between $Y_{0i}$ and the two side bits, the BSC replacement has side-distortion sum $2d+Ad_Y$. The original sum is at least this minus $2v$, because at most two distortion indicators change when the source bit changes.

For side law $r$ and central bit mean $1/2+t$, the exact binary transport minimum for $d_Y$ is
$$
 \max\{1-r_{00}-r_{11},\ r_{00}-r_{11}+2t,\ r_{11}-r_{00}-2t\}.
$$
One obtains it by sending as much mass as possible in the two agreement cells to the matching central bit. At $t=0$ with independent side bits it is at least $s$ and equality forces both marginals to be $q$, or both to be $1-q$, as derived in the December 1 attempt. Perturbing the side law to its product of marginals and the bias to zero, the sum is at least $s-\sqrt{2\ln2}\sqrt{I(Y_{1i};Y_{2i}\mid W=w)}-2|t|$. This follows from the displayed maximum and Pinsker. Averaging the resulting bound gives
$$
 \Delta\le (A\sqrt\tau+\sqrt{\omega/\tau}+2\sqrt z)/\sqrt L.
$$
For $\omega>0$ use $\tau=\sqrt\omega/A$. If $\omega=0$ send $\tau$ to zero. With $\omega+z\le\sigma$ the result is Claim 1. For an operational tuple apply the finite-code bound with $\rho_j=R_j+\gamma$ and reference $d+\gamma$. Send $\gamma\downarrow0$. The compact range of $z$ and continuity give the claim also at $d=0$, where $z\le h(d+\gamma)\to0$.

### 2. Sharpening the local transport estimate

For any slice let $m_j=P(Y_j=1)$ for the side bits, $c=r_{11}-m_1m_2$, $u=(m_1+m_2)/2-q$, and $y=(m_1-m_2)/2$. Near the equality case with side means $q$, put $\delta_Y=(s-d_Y)/2$. The first two terms of the transport maximum give
$$
 u\ge t+\delta_Y,\qquad s u\le c-\delta_Y+u^2-y^2,
 \qquad \sqrt2\,\delta_Y\le c-st+u^2.
$$
These follow by substituting $m_1m_2=(q+u)^2-y^2$ and using $1-2q=s$. The reflected equality case is handled by complementing all bits.

Write $I_r=I(Y_1;Y_2)$ in a slice. For any $\eta>0$ there is a finite $C_\eta$ satisfying the uniform bound
$$
 \delta_Y \le
 \frac{(1+\eta)\sqrt{I_r/K}+s|t|}{\sqrt2}
       +C_\eta(I_r+t^2). \tag{1}
$$
Indeed, by compactness, any law with $I_r+t^2\to0$ and $\delta_Y>0$ approaches an equality case. There $|c|\le(1+\eta)\sqrt{I_r/K}$ by the quadratic KL expansion of the side law around the product with the same marginals. The coefficient of $c^2$ tends to $1/(2\ln 2\,q^2(1-q)^2)=K$. The first two transport inequalities imply $u=O(|c|+|t|)$ when $\delta_Y>0$, by absorbing $u^2$ for positive small $u$. This gives (1) near the equality cases. Away from small $I_r+t^2$ the remainder constant absorbs the bounded distortion deficit.

In the operational argument above, $\mathbb E_*I_r\le \tau$ and
$$
 \mathbb E_*|t|\le (\sqrt{\omega/\tau}+\sqrt z)/(A\sqrt L),
 \qquad
 \mathbb E_*t^2\le 2(\omega/\tau+z)/(A^2 L).
$$
Use (1), replace the BSC posterior, and use $s/\sqrt L=1/\sqrt K$. For positive excess use $\tau=\sqrt\sigma/A$ and $\omega,z\le\sigma$. The two leading contributions give
$$
 \Delta\le (1+\eta/2)\sqrt{2A/K}\,\sigma^{1/4}
              +O_{A,\eta}(\sqrt\sigma).
$$
The BSC replacement and the terms involving $\sqrt z$ are included in the remainder. All constants just used can be kept bounded as the finite-code reference $d+\gamma$ tends to $d<1/2$. Letting $\eta$ decrease proves Claim 2. The coefficient comparison at $d=0$ follows since $K\ln2=q^{-2}$.

### 3. Local Zhang–Berger optimum for positive central distortion

In a common-auxiliary slice define $t_X=P(X=1)-1/2$ and $J=1-h(1/2+t_X)+I_r+z$, with
$$
 z=\mathbb E D_{\rm bits}(\operatorname{Bern}(d+e)\|\operatorname{Bern}(d)),\qquad
 e=P(X\ne Y_0\mid Y_0,Y_1,Y_2)-d .
$$
In this part $z$ is a slice cost. Denote the slice average of $e$ by $\bar e$, set $k=\mathbf1\{Y_0\ne Y_1\}+\mathbf1\{Y_0\ne Y_2\}$, and let $\delta_X$ be $D_*(d)$ minus half the slice side-distortion sum. Exactly,
$$
 t_X=At+\mathbb E[(1-2Y_0)e],\qquad
 \delta_X=A\delta_Y-\mathbb E[(1-k)e].
$$
The Zhang–Berger sum-rate inequality, expanded by conditional entropy, says $\sigma\ge\mathbb E J-\lambda\mathbb E\bar e$, where $\lambda=\log_2((1-d)/d)>0$, and $\mathbb E\bar e\le0$ by the central constraint.

The desired local bound is
$$
 \delta_X+(1-s)\bar e
   \le (1+\eta)\sqrt{J/K}+C_{\eta,d}J. \tag{2}
$$
To prove it, it suffices to examine sequences with $J\to0$ and strictly positive left side. Pinsker gives $t_X,c,\mathbb E|e|=O(\sqrt J)$ and hence $t=O_d(\sqrt J)$. The positivity gives $\delta_Y\ge-O_d(\sqrt J)$. Every limiting slice then has $t=0$, independent sides, a BSC posterior and equality in transport. Orient the bits so its side means are $q$. At equality $r_{00}=1/2$, so the transport minimizer forces $Y_0=Y_1\lor Y_2$ almost surely: all $00$ mass needs to go to $Y_0=0$, and that uses its entire mass. The first two local transport inequalities imply $u=O_d(\sqrt J)$ also with this one-sided bound on $\delta_Y$.

Set $B=q(1-2Y_0)-(1-k)$ and let $\bar B_*$ mean its expectation under the limiting equality law. Since $s/\sqrt2=q$, substitution in the last local transport inequality gives
$$
 \delta_X \le A c/\sqrt2 - q t_X + \mathbb E[Be]+O_d(J).
$$
At equality, $k$ is the disagreement indicator of the two side bits, of mean $s$, the sign $1-2Y_0$ is fair, and $\mathbb E[(1-2Y_0)(1-k)]=r_{00}-r_{11}=s$. It follows that $\bar B_*=s-1$ and
$$
 \operatorname{Var}_*(B)=q^2+s(1-s)-2qs=q^2.
$$
Here $1-s=2q$. On the four cells with positive limiting mass each $e$ tends to zero and the posterior KL expansion has coefficient $L_d=1/(2\ln2\,d(1-d))$ in $e^2$. On the remaining cells the contribution to $\mathbb E[(B-\bar B_*)e]$ is $o(\sqrt z)$ by boundedness of $B$ and Pinsker followed by Cauchy–Schwarz, since their total mass tends to zero. Thus
$$
 \mathbb E[(B-\bar B_*)e]\le (q/\sqrt{L_d}+o(1))\sqrt z.
$$
The other two entropy coefficients are $L$ in $t_X^2$ and $K$ in $c^2$. The squared norm of the resulting linear functional under these costs is
$$
 \frac{A^2}{2K}+\frac{q^2}{L}+\frac{q^2}{L_d}
   =\frac{A^2+1+4d(1-d)}{2K}=\frac1K .
$$
Cauchy–Schwarz proves the local inequality at arbitrarily small positive $J$. Compactness and a larger remainder constant extend it to (2).

After averaging (2), the term $-\mathbb E\bar e$ is bounded by $\sigma/\lambda$, and Jensen applies to $\sqrt J$. This gives $\Delta\le (1+\eta)\sqrt{\sigma/K}+O_{d,\eta}(\sigma)$. The argument treats finite common auxiliaries uniformly. Absorb finite time sharing into the common auxiliary, since the time-sharing index is independent of the source. For the closed region use the same argument on approximants with reference $d+\gamma$. For each fixed interior $d$ the constants in (2) can be chosen uniformly on a small closed neighborhood of $d$. This follows from the sequential compactness proof above, as $L_d$ is then bounded and continuous and the characterization of the equality cases stays the same. Taking $\gamma\downarrow0$ and then $\eta\downarrow0$ proves the lower coefficient, including when only the distortion sum is restricted.

For the matching construction use a fair common bit, with one slice tending to the equality law above and the other complementing all four bits. Let $v>0$ be a perturbation parameter and set
$$
 T=-Kq/L,\qquad C=A/\sqrt2,\qquad
 E_b=(K/L_d)(B_b-\bar B_*)
$$
on the four equality cells $b=(Y_1,Y_2)$, where $Y_0=Y_1\lor Y_2$. Choose sides with common marginal $m$, covariance $c=vC$, and $P(Y_0=1)=1/2+t$ with
$$
 t=\frac{v}{A}\left(T-\mathbb E_*[(1-2Y_0)E_b]\right),
 \qquad m=1-\sqrt{1/2-t-c}.
$$
In this display $\mathbb E_*$ means expectation under the four equality cells. This choice gives $r_{00}=1/2-t$ and all cells remain positive for small $v$. On each cell make the posterior error $d+v(E_b-\sum_{b'}r_{b'}E_{b'})$. Then the central distortion is exactly $d$. The first identity above gives $t_X=vT+O(v^2)$. Because the central bit is the OR and the sides have equal marginals, the local transport equation is an equality up to the displayed $u^2$ term. The side-deficit derivative is therefore
$$
 A C/\sqrt2-qT+\mathbb E_*[(B_b-\bar B_*)E_b]=1.
$$
The cost is $J=v^2(LT^2+KC^2+L_d\mathbb E_*E_b^2)+o(v^2)=Kv^2+o(v^2)$. Mirroring makes the source fair and preserves the equal side distortions. The common-layer sum rate fits equal rates, since conditional on the common bit the sum of the two individual source mutual informations is at most the joint source mutual information with all three reconstructions plus $I(Y_1;Y_2\mid U_0)$. The equal-rate point therefore attains the sum-rate constraint with $\sigma=J$. The side deficit is $v+O(v^2)$, so $v=\Delta+\Delta^{3/2}$ achieves any sufficiently small required $\Delta$ with the same coefficient. This proves Claim 3.

## Verification

The budget identity was checked with deterministic descriptions and the full joint posterior given both messages. The compactness step retains all four positive equality cells and uses Pinsker on the vanishing-mass cells, where a pointwise quadratic KL expansion is unavailable. The $d=0$ Zhang–Berger coefficient is the result of the December 2 attempt. The exact operational exponent and the general tightness question remain open.

## Dead ends

The direct converse would need to extract a common auxiliary giving both side rate bounds and a total entropy cost of order $\sigma$. Conditioning on the past of both reconstructed sequences controls conditional dependence but can reveal source coordinates through arbitrarily noncausal encoders. Conditioning on a sparse slice of the first sequence bounds that drift, at a cost $\omega/\tau$ against residual dependence $\tau$. The posterior calculation repairs the central test-channel structure but provides no order-$\sigma$ extraction of those two constraints. The present converse retains the quartic exponent.

## Novelty check

I compared the no-excess slice with Berger–Zhang and Ahlswede, checked the Zhang–Berger formulas against the catalog's reference and the November 26 attempt, and searched “binary multiple description no excess central distortion stability,” “Zhang Berger local excess sum rate coefficient,” and “remote source bound binary Hamming symmetric multiple descriptions.” Song–Shao–Chen evaluate the symmetric remote-source outer bound. The earlier December 1 attempt gives an explicit quartic correction to the zero-central-distortion threshold. The December 2 attempt evaluates the full Zhang–Berger local coefficient at $d=0$. The joint posterior budget, the sharpened operational coefficient, and the positive-central-distortion coefficient above are extensions. I found no statement of these extensions in the sources checked. Only the published abstract of Fu–Yeung was available in this check, so I do not claim a pointwise comparison against all of its bounds.

## References

- T. Berger and Z. Zhang, “Minimum breakdown degradation in binary source encoding,” *IEEE Trans. Inf. Theory*, 1983.
- R. Ahlswede, [The rate-distortion region for multiple descriptions without excess rate](https://noah.nrw/ubbihs/content/titleinfo/5110209), *IEEE Trans. Inf. Theory*, 1985.
- Z. Zhang and T. Berger, “New results in binary multiple descriptions,” *IEEE Trans. Inf. Theory*, 1987.
- F.-W. Fu and R. W. Yeung, [On the rate-distortion region for multiple descriptions](https://doi.org/10.1109/TIT.2002.1013140), *IEEE Trans. Inf. Theory*, 2002.
- L. Song, S. Shao, and J. Chen, [A lower bound on the sum rate of multiple description coding with symmetric distortion constraints](https://doi.org/10.1109/TIT.2014.2360698), *IEEE Trans. Inf. Theory*, 2014.
- Earlier attempts `2026-11-26-gemini-4-neon.md`, `2026-12-01-claude-opus-5-5-wringing-outer-bound.md`, and `2026-12-02-codex-open-network.md`.
