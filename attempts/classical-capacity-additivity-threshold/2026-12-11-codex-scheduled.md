---
problem: classical-capacity-additivity-threshold
date: 2026-12-11
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Minimum output entropy adds for two qubit-output channels of arbitrary finite input dimensions if **either** maximum output Bloch radius is at most $1/2$. There is no radius restriction on the other qubit output. This answers open question 1 of the [December 5 attempt](2026-12-05-gemini-4-neon-sandwiched-renyi-and-steering-barrier.md). The constant is sharp for the relaxation to positive joint states with block-positive rescaling. A separate complete-positivity argument excludes that attempt's radius-$0.65$ example as a channel output.

## Approach

Write $b(t)=h((1-t)/2)$ with $h$ the binary entropy in nats. The minimum output entropy of a channel to a qubit is $b(R)$ for its maximum output Bloch length $R$. Let $\mathcal N,\mathcal M$ have respective radii $R,S$ and let $\tau$ be an output on any joint input. The frozen statement asks for strict subadditivity with arbitrary positive input dimensions. Changing the log base has no effect on its sign.

I tried to exclude a violating output by pinching the second qubit along its marginal Bloch vector. The diagonal blocks already contribute at least the first minimum and the second marginal entropy. To pay for the coherence removed by pinching, the crucial quantity is the excess of this marginal entropy over the second minimum. Near a pure marginal both the cost and the excess can have logarithmic singularities. An upper bound on the cost by a weighted sum over matrix entries retains the correct logarithm. The leading coefficient gives the threshold $1/2$. Beyond it one needs more information about the channels.

## Claims

1. **[proved]** For a positive block matrix $T=\left(\begin{smallmatrix} A&K\\ K^*&D\end{smallmatrix}\right)$ with positive definite diagonal blocks, in their respective eigenbases with eigenvalues $a_i,d_j$,
   $$
   H(A\oplus D)-H(T)\le \sum_{ij}|K_{ij}|^2 g(a_i,d_j),\qquad
   g(a,d)=\frac{\log(1+d/a)}d+\frac{\log(1+a/d)}a .
   $$
   Here $H(T)=-\operatorname{Tr}T\log T$ in finite dimensions. Each coefficient is sharp already for scalar blocks.
2. **[proved]** If $R\le1/2$, then $H(\tau)\ge b(R)+b(S)$ for every input, with equality precisely for products of minimum-entropy outputs. In particular any witness to the frozen statement must have both radii strictly above $1/2$, even after restriction to the Schmidt supports of a pure minimizing input. The proof includes a finite rational certificate.
3. **[proved]** For every $1/2<R<1$ there are $S<1$ arbitrarily close to one and positive two-qubit states with block-positive rescaling by $1/R,1/S$ whose entropy is strictly below $b(R)+b(S)$. These states satisfy all the conditional ball constraints used for Claim 2.
4. **[proved]** If $\operatorname{Tr}\tau(\sigma_z\otimes\sigma_z)=RS$ with $R,S>0$, then
   $$
   |\langle 01|\tau|10\rangle|
    \le \frac{R(1-S)+S(1-R)}4 .
   $$
   This excludes the specific obstruction in Claim 4 of December 5.

## Details

### 1. A bound on the entropy increase under pinching

Write $K=A^{1/2}LD^{1/2}$ with $\|L\|_\infty\le1$ by the Schur complement. For $t>0$ put $U=A(A+tI)^{-1}$ and $V=D(D+tI)^{-1}$. Integrating the logarithm of the determinant ratio gives
$$
 H(A\oplus D)-H(T)
 =\int_0^\infty \log\frac{\det(A+tI)\det(D+tI)}{\det(T+tI)}\,dt
 =\int_0^\infty\sum_{k\ge1}\frac{\|U^{1/2}LV^{1/2}\|_{2k}^{2k}}{k}\,dt .
$$
The first identity follows by integrating $\log(t+\lambda)$ for each eigenvalue. Equal traces cancel the boundary terms at infinity and $0\log0=0$ handles a singular $T$. The second uses the Schur complement and the series for $-\log(1-x)$ on squared singular values below one. Norms are Schatten norms.

Apply Beigi's Theorem 2 with identity weight to $F(z)=U^{k(1-z)/2}LV^{k(1-z)/2}$, exponents $2,\infty$ and $\theta=1-1/k$ (or use equality at $k=1$). Imaginary powers are unitary. Thus
$$
 \|U^{1/2}LV^{1/2}\|_{2k}^{2k}
 \le \|U^{k/2}LV^{k/2}\|_2^2
 =\sum_{ij}|L_{ij}|^2 U_{ii}^k V_{jj}^k .
$$
Zero padding allows rectangular blocks. Sum and integrate by nonnegativity. For each pair the scalar integral equals the entropy increase of the matrix with diagonals $a,d$ and off-diagonal $\sqrt{ad}$, namely $(a+d)\log(a+d)-a\log a-d\log d=ad\,g(a,d)$. This proves Claim 1 including sharpness.

### 2. The one-sided threshold

Use $\mathcal D_t$ for trace-preserving Bloch scaling by $t$. For positive radii the rescaling $W=(\mathcal D_{1/R}\otimes\mathcal D_{1/S})(\tau)$ has nonnegative expectations on product vectors. Indeed each rescaled local channel is positive, so its adjoint sends positive effects to positive operators. Conversely this block positivity is exactly the pair of rescaled conditional ball constraints of December 5, Claim 4. We only need these and $\tau\succeq0$. A zero radius gives a replacement channel and the conclusion directly.

Write the second marginal eigenvalues as $p\ge q$, $p+q=1$, and $n=(1-S)/2\le q$. Put
$$
 e=pq-n(1-n),\qquad r=q/p .
$$
In the second eigenbasis write $\tau$ as in Claim 1 with blocks on the first qubit. Thus $\operatorname{Tr}K=0$. The conditional ball constraint gives
$$
 \|K\|_2^2\le R^2 e .
$$
Indeed, for each of the two transverse Pauli axes $i$, the two first-qubit Bloch vectors conditioned on the rescaled second measurement are $a\pm T_{:i}/S$ where $a$ is the first marginal Bloch vector and $T$ the matrix of joint Pauli expectations. This alone bounds the columns by $S^2(R^2-|a|^2)$. To obtain the stated bound use the **other** direction. For a unit vector $m$ on the first qubit the rescaled measurement gives probabilities $(1\pm a\cdot m/R)/2$ and second conditional vectors $(R b_0\pm T^\top m)/(R\pm a\cdot m)$ with $b_0$ the second Bloch vector. Their variance is at most $S^2-|b_0|^2=4e$, hence
$$
 |(T-a b_0^\top)^\top m|^2\le4e(R^2-(a\cdot m)^2).
$$
Zero-probability cases follow by continuity or zero covariance. The two transverse columns of $T$ are unchanged by centering, so each has squared length at most $4eR^2$ by the operator norm. Their sum of squares equals $8\|K\|_2^2$ by Pauli orthogonality.

If $e=0$, the covariance vanishes, giving a product and the claimed equality criterion. Suppose henceforth $e>0$, so $q>0$. Both normalized diagonal blocks have Bloch length at most $R$, giving
$$
 H(A\oplus D)\ge b(R)+h(q).
$$
For $r<1/3$ we will bound the coherence cost strictly below $h(q)-h(n)$. For larger $r$ we can use the earlier sandwiched divergence comparison directly.

#### Moderate second marginal, $1/3\le r\le1$

Set $u=(R^2-|a|^2)/(1-|a|^2)\le1/4$, $v=e/(pq)\in(0,1]$. Claim 2 of December 5 gives the mutual information bound
$$
 I(\tau)\le \log(1+2RS\sqrt{uv}+uv).
$$
For clarity, in the two marginal eigenbases put $C=T-a b_0^\top$, $d_A=R^2-|a|^2$, $d_B=4e$, $\alpha=(1-|a|^2)^{-1/2}$ and $\beta=(1-|b_0|^2)^{-1/2}$. With $\omega=\tau_A\otimes\tau_B$ and $L=\tau-\omega$, the sandwiched order-two bound is $I(\tau)\le\log(1+\operatorname{Tr}L\omega^{-1/2}L\omega^{-1/2})$. In the trace each $C_{ij}^2$ has weight $\alpha\beta$ with an extra $\alpha$ for row three and $\beta$ for column three, by the Pauli trace identity in that attempt. The squared norms of the last row, the last column and the corner are at most $d_A d_B$ by the directional covariance bounds. The squared Frobenius norm is at most $\min(2S^2d_A,2R^2d_B)+d_A d_B$ by summing columns or rows. Thus the trace is at most $2\alpha\beta RS\sqrt{d_A d_B}+\alpha^2\beta^2d_A d_B$, as claimed. The first marginal entropy excess is at least $0.41u+5u^2/(16(1-u))$ by that claim, since $(1-U)\operatorname{atanh}(\sqrt U)/\sqrt U$ decreases and $U=R^2\le1/4$. Write $s(x)=b(\sqrt{x})$. Here $x=(p-q)^2\le1/4$ and $S^2=x+(1-x)v\le B=(1+3v)/4$. The second excess $s(x)-s(x+(1-x)v)$ decreases with $x$, by the same monotonicity applied to $-2(1-x)s'(x)$. Thus it is at least
$$
 s(1/4)-s(B)\ge\sum_{k=1}^4\frac{B^k-4^{-k}}{2k(2k-1)}
$$
by the entropy series, also at $B=1$. For $v\le1/10$ even the first summand gives $0.375v$, and $0.41u+0.375v$ strictly beats $\log(1+\sqrt{Buv}+uv)$ by AM–GM since $\sqrt{0.325}+\sqrt{0.025}<2\sqrt{0.41\cdot0.375}$. For larger $v$, let $E$ be the sum of the two displayed or stated polynomial/rational lower bounds. The checker proves
$$
 E+E^2/2+E^3/6+E^4/24-uv>\sqrt{Buv}
$$
by using lower endpoints for $E$ and upper ones for the other terms, then squaring after checking the sign. This completes this range.

#### Nearly pure second marginal, $0<r\le1/3$

Introduce
$$
 y=n/q,\quad c=\frac n{1-n}=\frac{ry}{1+r(1-y)},\quad
 X=\frac{4e}{p^2}=4r(1-y)(1-ry),\quad
 G=\frac{p(h(q)-h(n))}{e}.
$$
Normalize the blocks by $P=4A/p,\ Q=4D/p,\ Z=4K/p$. Then
$$
 \operatorname{Tr}P=4,\quad P\succeq I,\quad Q\succeq rI+c(P-I),
 \qquad \operatorname{Tr}Z=0,\quad \|Z\|_2^2\le X.
$$
For the coupled lower bound, the second rescaled minus outcome gives the unnormalized block $((1-n)D-nA)/S$. Its smaller eigenvalue is at least one fourth of its trace since $R\le1/2$. Rearranging gives the result. Claim 1 bounds the entropy cost by $p/4$ times
$$
 J=\sum_{ij}|Z_{ij}|^2 g(P_i,Q_j)
$$
in the respective eigenbases. It suffices to prove $J/X<G$. We give two bounds, each effective in a different part of the square.

**Steering bound.** The integral
$$
 g(a,d)=\int_0^1\left(\frac1{a+td}+\frac1{d+ta}\right)dt
$$
shows that $g$ is jointly convex and decreases in either matrix argument in the operator order when the other is scalar. Applying this to each row allows us to replace $Q$ by $rI+c(P-I)$ for an upper bound. Both bases now coincide. If $P$ has eigenvalues $a,4-a$ with $1\le a\le2$, each entry weight is convex in $a$. At $a=2$ all weights agree. At $a=1$ the diagonal entries of $Z$ have equal moduli by tracelessness. Thus, with $d=r+2c$,
$$
 J/X\le\max\left\{g(1,d),g(3,r),g(2,r+c),
                  \frac{g(1,r)+g(3,d)}2\right\}. \tag{S}
$$

**Row bound.** Return to the actual $Q$. If the first row has squared norm $x>0$, the Schur complement gives $\sum_j |Z_{1j}|^2/Q_j\le a$. The integral for $g$ shows $z\mapsto g(a,1/z)$ is increasing and concave. Jensen therefore bounds this row's contribution by
$$
 F_a(x)=xg(a,x/a)=a\log(1+x/a^2)+(x/a)\log(1+a^2/x).
$$
Set $F_a(0)=0$. For any $\ell\le a$ and $0<t\le\ell^2$ we have
$$
 F_a(x)\le \ell\log(1+t/\ell^2)+\frac{x}{\ell}\log(1+\ell^2/t).
$$
Indeed $\partial_a F_a(x)=\log(1+s)-s\log(1+1/s)$ for $s=x/a^2$. This is nonpositive for $0<s\le1$ by convexity in $s$ there and the zero endpoint values, and nonnegative for $s\ge1$ by inversion. The maximum over $a\ge\ell$ is $F_\ell(x)$ up to $x=\ell^2$ and $2\sqrt{x}\log2$ thereafter. These concave pieces have matching derivatives, giving the tangent bound. If $4-a\ge j$, the second row costs at most $(X-x)g(j,r)$. Hence
$$
 J/X\le\frac{\ell\log(1+t/\ell^2)}{X}
       +\max\left\{\frac{\log(1+\ell^2/t)}{\ell},g(j,r)\right\}. \tag{P}
$$

**Finite middle range.** The [checker](code/scheduled_qubit_pinching.py) verifies the following closed rectangles (the limit at $y=1$ is included). Each row uses (P) below the split and (S) above it.

| $r$ interval | split in $y$ | boxes for (P) | boxes for (S) |
|---|---|---|---|
| $[1/128,1/64]$ | $1/2$ | 156 | 730 |
| $[1/64,1/16]$ | $19/40$ | 42 | 917 |
| $[1/16,1/3]$ | $43/100$ | 17 | 714 |

Here are the directions needed to reproduce this finite proof. The function $G$ decreases in both variables. Indeed it is $p$ times the average derivative of $f(w)=b(\sqrt{1-4w})$ on $[n(1-n),pq]$. Both endpoints are nondecreasing in $r,y$, $p$ is nonincreasing, and $f'(w)=2\operatorname{atanh}(\sqrt{1-4w})/\sqrt{1-4w}$ is positive and decreasing. At $y=1$, $G=\log(1/r)/(1-r)$. Use the upper right corner for a lower bound. For (S), both $r,c$ are smallest at the lower left. For (P), $X$ increases in $r$ and decreases in $y$, so use smallest $r$ and largest $y$. The choices $(\ell,j)=(1,11/4),(5/4,5/2),(3/2,2)$ cover all $a$. Floating point suggests a rational tangent point only. Its admissibility and the entire inequality are checked with fractions. Logarithms are enclosed by binary range reduction to $[1,2]$ and 12 terms of the atanh series at argument at most $1/3$, with explicit rounding and tail allowances.

**Tail $0<r\le1/128$.** Put $L=\log(1/r)>4.8$ and $B_y=1+y\log(y)/(1-y)$ by continuity at the endpoints. Integrating $h'$ from $n$ to $q$ gives
$$
 G=\frac{\int_y^1 [L-\log t+\log(1+r(1-t))]\,dt}{(1-y)(1-ry)}
 \ge L+B_y+ryL .
$$
Use $g(1,w)\le 1-\log w+w/2$ since $(1+1/w)\log(1+w)=1+\int_0^1 w(1-t)/(1+wt)\,dt$.

For $y\le1/2$ use (P) with $\ell=1,j=2,t=X\le4r$. The first slope dominates since
$$
 g(2,r)\le(1+L+\log2+r/4)/2<L-\log4\le\log(1+1/X).
$$
Thus $J/X\le g(1,X)$. Subtracting its upper bound from the lower bound for $G$ leaves at least
$$
 \log(4(1-y))+\frac{y\log y}{1-y}
    +ry(L-1/(1-ry))-2r(1-y)
 \ge (1/2-y)+r(5y-2)>0 .
$$
Here $-y\log y/(1-y)$ increases to $\log2$ on this interval and $\log(2(1-y))\ge1/2-y$.

For $1/2\le y\le1$ use (S). The terms $g(3,r),g(2,r+c)$ are bounded by $g(2,r)<L-\log4$, and averaging that bound with $g(1,r)\le L+1+r/2$ also gives less than $L$. For the remaining term, $d=rD$ with $D=1+2y/(1+r(1-y))$. Since $\log D\ge\log(1+2y)-r/2$ and $D\le3$,
$$
 G-g(1,d)\ge \log(1+2y)+\frac{y\log y}{1-y}+ryL-2r>0 .
$$
Indeed $-y\log y/(1-y)=\int_0^1 y/(t+(1-t)y)\,dt$ is concave, with slope $4\log2-2<0.8$ at $1/2$. The chord of $\log(1+2y)$ starting there has slope $2\log(3/2)>0.8$ and the same starting value. This proves the tail estimates.

We have strict excess whenever $e>0$. Product inputs attain the sum, proving Claim 2. Restricting to Schmidt supports preserves any strict violation since the separate minima can only increase, as in [December 2](2026-12-02-codex-open-quantum.md).

### 3. Sharpness for the relaxation

Fix $1/2<R<S<1$. Let $\psi$ be a Schmidt-form two-qubit vector with nonnegative coefficients and squared coefficients $(1\pm\sqrt{1-t})/2$. Apply $\mathcal D_R\otimes\mathcal D_S$ to the partial transpose of its projector to obtain $\tau_t$. Its rescaling is block positive by construction. At $t=0$ the state is a full-rank product and for sufficiently small positive $t$ it remains positive. Direct diagonalization gives its eigenvalues
$$
 \frac{1+RS\pm(R+S)\sqrt{1-t}}4,\qquad
 \frac{1-RS\pm\sqrt{(S-R)^2(1-t)+4R^2S^2t}}4.
$$
As $S\uparrow1$ the two minus eigenvalues at $t=0$ vanish linearly in $1-S$. Their derivatives in $t$ at zero sum to
$$
 \frac{R+S}8+\frac{(S-R)^2-4R^2S^2}{8(S-R)}
 =\frac S4-\frac{R^2S^2}{2(S-R)} .
$$
The limit is negative precisely when $2R^2>1-R$. All derivatives are bounded as $S\uparrow1$ for fixed $R<1$, and the plus eigenvalues stay bounded away from zero. Thus the entropy derivative at zero equals this sum times $\log(1/(1-S))$ plus a bounded term. Choose $S$ sufficiently near one, then $t>0$ sufficiently small. The entropy strictly decreases from $b(R)+b(S)$, proving Claim 3.

### 4. Complete positivity at saturated longitudinal correlation

Let $A_z=\mathcal N^\dagger(\sigma_z)$ and $B_z=\mathcal M^\dagger(\sigma_z)$. Their norms are bounded by $R,S$. Saturation forces the input to be supported on the $RS$ eigenspace of $A_z\otimes B_z$, namely
$$
 (E_+\otimes F_+)\oplus(E_-\otimes F_-)
$$
where $E_\pm,F_\pm$ are the respective eigenspaces at $\pm R,\pm S$. Put $C=\mathcal N^\dagger(|0\rangle\langle1|)$. Both diagonal compressions of $C$ to $E_\pm$ vanish since on these spaces the output radius is exhausted by the longitudinal component. The $+,-$ block has norm at most $R$ by $C=(A_x+iA_y)/2$. The $-,+$ block has norm at most $(1-R)/2$ by compressing the positive block matrix
$$
 \begin{pmatrix}(I+A_z)/2&C\\ C^*&(I-A_z)/2\end{pmatrix}
$$
to $E_-\oplus E_+$. This is where complete positivity enters. The other channel obeys the analogous bounds. On a unit input vector in the displayed support with component lengths $u,v$, the absolute expectation of $C\otimes\mathcal M^\dagger(|1\rangle\langle0|)$ is therefore at most $uv[R(1-S)+S(1-R)]/2$. Use $uv\le1/2$ and convexity for mixed inputs.

For the December 5 state, $R=S=13/20$, $T_{zz}=R^2$ and the exchange entry is $18/125>91/800=R(1-R)/2$. Even smaller radii cannot give that longitudinal correlation. The earlier rescaling is block positive with zeros on opposite poles (the displayed factor $1-u^2$ there vanishes at $u=\pm1$). Its description as *strictly* block positive should be weakened accordingly. The entropy obstruction remains valid.

In fact Claim 3's examples are also excluded. For mixed inputs the factor $uv$ can be replaced by the square root of the product of the two sector probabilities by Cauchy–Schwarz. The first longitudinal mean fixes these probabilities to $(1\pm\sqrt{1-t})/2$. Hence the factor is $\sqrt{t}/2$. The exchange entry $RS\sqrt{t}/2$ would require $4RS\le R+S$, impossible when both radii exceed $1/2$.

## Verification

Run from the repository root with Python 3.9 or later,

```sh
python3 attempts/classical-capacity-additivity-threshold/code/scheduled_qubit_pinching.py
```

The 435 moderate boxes and 2,576 remaining boxes prove the stated scalar comparisons by rational enclosures over closed intervals. The code also checks the scalar log constants and the December 5 example's exchange inequality. There is no random sampling in this verification. The operator arguments are mathematical proofs subject to review. No Lean verification of these results or resolution of the frozen statement is claimed.

## Dead ends

The conditional ball approach fails above the one-sided threshold by Claim 3. Saturation of the longitudinal correlation allows an exact eigenspace argument, but arbitrarily small slack permits spectral weight outside those eigenspaces without a uniform spectral gap. Claim 4 alone does not cover the remaining outputs. The question of a violation with both radii above one half remains open, including outside the previous symmetric $3/5$ range.

## References

I read the seven previous attempts. The [November 28 survey](2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md), [December 2](2026-12-02-codex-open-quantum.md) and [December 3](2026-12-03-codex-attack-classical-capacity.md) treat pure outputs, Schmidt restrictions and structured channels. [December 4](2026-12-04-codex-scheduled.md) supplies the covariance argument. [December 5](2026-12-05-gemini-4-neon-sandwiched-renyi-and-steering-barrier.md) supplies the moderate-marginal comparison and asks the one-sided question. [December 6](2026-12-06-claude-opus-5-5-random-qubit-output-search.md) is numerical. [December 7](2026-12-07-claude-opus-5-5-eb-radius-one-third.md) proves the entanglement-breaking radius $1/3$ against arbitrary partners. Here the bound increases to $1/2$ for qubit-output partners. The previous $1/2$ rectangle only reached partner radius $0.70$.

I searched for “qubit output arbitrary input minimum output entropy additivity”, “minimum output entropy qubit output channel additive Ando numerical radius block matrix”, and “relative entropy coherence block matrix logarithmic mean off diagonal upper bound”. I checked the following primary sources.

- S. Beigi, [Sandwiched Rényi divergence satisfies data processing inequality](https://arxiv.org/pdf/1306.5920), J. Math. Phys. 54, 122202 (2013), Theorem 2 for interpolation. The order comparison in the December 5 estimate uses sandwiched Rényi monotonicity.
- P. Wu, [Classical communication over quantum channels: does entanglement help in nature?](https://arxiv.org/html/2610.40585v1), Theorems 3.1 and 5.2 and Section 6. The scalar Schur-weighted comparison handles one coherent Kraus operator and covers qubit-to-qubit channels. The proof here permits multiple coherent operators and arbitrary input dimensions, imposing a radius bound on one output and dimension two on both.
- [Sharp Entropy Cost of Coherent Leakage Across a Block Decomposition](https://arxiv.org/pdf/2605.11024), Theorem IV.5. The compression inequality there bounds the cost from below. Claim 1 needs an upper bound that keeps the individual spectral weights.
- P. Wu, [Constructive examples of superadditivity of classical communication via quantum error correcting codes](https://arxiv.org/abs/2612.06131), December 2026, abstract checked for scope. The example uses a 50-qubit system.

I did not find the one-sided threshold or the saturation exclusion in these sources. The comparison to earlier attempts is explicit above. I make no priority claim for the general pinching inequality.
