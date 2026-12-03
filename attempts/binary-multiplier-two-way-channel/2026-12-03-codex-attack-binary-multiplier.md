---
problem: binary-multiplier-two-way-channel
date: 2026-12-03
attempter: codex-attack-binary-multiplier
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

At reverse rate $1-d$, the Hekstra–Willems outer region has forward boundary $h_2(d)/2+d^{3/2}/\ln 2+o(d^{3/2})$. This improves the previous operational upper bound with an $O(d)$ remainder. The same expansion holds for a converse obtained by revealing one input history. The symmetric question remains open.

## Approach

I first tested whether retaining each receiver's own past input can tighten the symmetric bound in a two-use window. The calculation below identifies a feasibility obstruction for that test. For the asymmetric boundary, the reverse user's entropy deficit constrains the mass of mixture components in which its input is almost deterministic. Those rare components determine the first correction to $h_2(d)/2$ in the outer region.

## Claims

1. **[proved]** Let $F_{\rm HW}(d)$ be the largest forward rate allowed at reverse rate at least $1-d$ by the Hekstra–Willems directional inequalities. Then
   \[
   F_{\rm HW}(d)=\tfrac12 h_2(d)+d^{3/2}/\ln 2+o(d^{3/2}).
   \]
   The same expansion holds for the converse obtained by revealing the input history of terminal 2. The operational boundary is bounded above by either expression.
2. **[proved]** Independent one-letter signaling attains $\tfrac12 h_2(d)+\tfrac14(\ln 2)d^2\log_2(1/d)+O(d^2)$ at reverse rate $1-d$.
3. **[proved]** The two-use tangent test in Section 4 has exactly feasible mixtures at the rational near-optimizers used in the prior HW certificate.

## Details

### 1. Upper bound

Write $h=h_2$, $\alpha=1-t$, and $\beta=b$ for a product component in the genied law, and take expectations over the components. Both outer regions satisfy
\[
 R_2\le (1-\mathbb Et)h\!\left(\frac{\mathbb E[(1-t)b]}{1-\mathbb Et}\right),
 \qquad R_2\le \mathbb Eh(b).
\]
The first is the ungenied direction-2 constraint and the second bounds the genied direction-2 constraint.

For the input-history genie, take the auxiliary at time $i$ to be $(X_2^{i-1},Y^{i-1})$. Consistency of the two independent messages with this history splits into two independent conditions. The second message must produce the prescribed $X_2$ history under the prescribed $Y$ history. The first must agree with the prescribed $Y$ in the slots where that $X_2$ history is 1. Thus the current inputs are conditionally independent. Terminal 2 already knows its input history and current input, so its information increment is at most $H(Y_i\mid X_{2,i},X_2^{i-1},Y^{i-1})$. Revealing $X_2^n$ to terminal 1 gives increments bounded by $H(X_{2,i}\mid X_2^{i-1},Y^{i-1})$, since $Y_i$ is determined by $X_{2,i}$ and terminal 1's message and output past. Fano's inequality and a uniform time index give the genied rate expressions $\mathbb E[b h(t)]$ and $\mathbb E h(b)$. The ungenied directional bounds follow from conditional entropy and concavity of the entropy perspective.

Let $g(t,b)$ denote the genied direction-1 expression on a component. In both cases $b h(t)\le g(t,b)\le h(t)$. HW uses $\gamma=1-p=tb/((1-t)(1-b)+tb)$ and adds $(1-b)[h(t\gamma)-t h(\gamma)]$ to $b h(t)$. The elementary entropy bounds give, for $t\le1/2$,
\[
 0\le g(t,b)-b h(t)
 \le (1-b)t\gamma\log_2(e/t)
 \le \frac{t^2}{1-t}\log_2(e/t).
 \tag{1}
\]
The boundary cases hold by continuity. For the input-history genie the extra term vanishes.

Set $\lambda=\tfrac12 h'(d)$ and $K_d(b)=\sup_t[b h(t)-\lambda t]=b\log_2(1+2^{-\lambda/b})$, with $K_d(0)=0$. The entropy tangent gives $K_d(1/2)=\tfrac12 h(d)-\lambda d$ and $K_d'(1/2)=h(d)$. We can replace $\sup_t[g(t,b)-\lambda t]$ by $K_d(b)$ in expectation with uniform error $o(d^{3/2})$. A maximizing $t$ has $g(t,b)-\lambda t\ge0$, so $h(t)\ge\lambda t$. Since $h(t)\le t\log_2(e/t)$, it has $t=O(\sqrt d)$. At these points (1) also gives $g(t,b)\le (b+O(t))h(t)$. If $b\le3/5$ and $d$ is sufficiently small, this is at most $(5/8)h(t)$, so a maximizing $t$ satisfies $t\le e2^{-8\lambda/5}=O(d^{4/5})$. The error in (1) is $O(d^{8/5}\log(1/d))$ for such $b$. On the complementary range the error is $O(d\log(1/d))$, and its mass is $O(d)$ because $\mathbb E[1-h(b)]\le d$.

The uniform tangent estimate is
\[
 K_d(b)\le K_d(1/2)+h(d)(b-\tfrac12)+
       (1/\ln 2+o(1))\sqrt d\,[1-h(b)] .
 \tag{2}
\]
Indeed, let $\ell=\lambda\ln 2$ and $\eta=\ell^{-1/2}$. On $0<b\le1-\eta$ the second derivative is
\[
 \frac{\ell^2 e^{-\ell/b}}{(\ln 2)b^3(1+e^{-\ell/b})^2}.
\]
The factor $b^{-3}e^{-\ell/b}$ is increasing for $\ell>3$, so this derivative is uniformly $o(e^{-\ell})=o(\sqrt d)$ on the interval. Taylor's theorem and $1-h(b)\ge2(b-1/2)^2/\ln 2$ establish (2) there. For $b>1-\eta$ the supporting affine function is nonnegative, $K_d(b)\le K_d(1)=(1/\ln 2+o(1))\sqrt d$, and $1-h(b)=1-o(1)$ uniformly.

Set $\epsilon=d-\mathbb Et$. At $R_2\ge1-d$ the ungenied constraint implies $\epsilon\ge0$ and
$1-h(\mathbb E[(1-t)b]/(1-\mathbb Et))\le\epsilon/(1-\mathbb Et)$.
The entropy deficit bound and $\mathbb Et\le d$ yield $|\mathbb Eb-1/2|=O(d+\sqrt\epsilon)$. Combining (1) and (2) gives
\[
 R_1\le\tfrac12 h(d)-\lambda\epsilon+O(h(d)(d+\sqrt\epsilon))+
         (1/\ln 2+o(1))d^{3/2}.
\]
Maximizing in $\epsilon$ costs at most $O(dh(d)+h(d)^2/\lambda)=O(d^2\log(1/d))$. This improves the $O(d)$ remainder in the 2026-12-02 corner bound.

### 2. Sharpness for the outer regions

Take a rare component of weight $q=d-Dd^2\log_2(1/d)$, for $D$ a sufficiently large fixed constant, with $b_*=1$ and $t_*=(1+2^\lambda)^{-1}$. The remaining component is
\[
 t_0=\frac{d-qt_*}{1-q},\qquad
 b_0=\frac12-\frac{q(1-t_*)}{2(1-q)(1-t_0)} .
\]
Both are interior for small $d$. One has $t_0=d+O(d^{3/2})$, $b_0=1/2+O(d)$, $t_*\sim\sqrt d$, $\mathbb Et=d$, and $\mathbb E[(1-t)b]=(1-d)/2$. Thus the ungenied direction-2 constraint equals $1-d$.

The genied direction-2 expression on the common component is at least $1-O(d^2\log(1/d))$ for either genie. For HW its deficit from $h(b_0)$ is $H(X_2\mid X_1,Y,B)$ and arises only on the branch $X_1=0,Y=0,B=1$. There the cell masses are $t_0 b_0$ and $t_0(1-b_0)(1-p)$, of orders $d$ and $d^2$. Their entropy contribution is $O(d^2\log(1/d))$. The expression on the rare component is zero. Choosing $D$ large makes the weighted direction-2 expression at least $1-d$.

The direction-1 genied expression is at least $\mathbb E[b h(t)]$. Expanding about $d$ and using the definition of $t_*$ gives
\[
 \mathbb E[b h(t)]-\tfrac12h(d)
 =q\bigl(K_d(1)-K_d(1/2)\bigr)+O(d^2\log(1/d))
 =d^{3/2}/\ln 2+o(d^{3/2}).
\]
The $t_0$ expansion has error $O((t_0-d)^2/d)$, and replacing $b_0$ by $1/2$ costs $O(d^2\log(1/d))$. For the ungenied direction-1 expression put $\mu=\mathbb Eb=1/2+O(d)$. Then $\mathbb E[bt]=d/2+d^{3/2}/2+o(d^{3/2})$ and $\mu h(\mathbb E[bt]/\mu)=\tfrac12h(d)+(\tfrac12+o(1))d^{3/2}\log_2(1/d)$. All four inequalities therefore allow the claimed rate in the outer regions.

### 3. Independent-input lower bound

In Shannon's independent-input region take $b=1/2+(\ln 2)d/2$ and $t=1-(1-d)/h(b)$. The reverse rate equals $1-d$. From $h(1/2+x)=1-2x^2/\ln 2+O(x^4)$ one gets $t=d-(\ln 2)d^2/2+O(d^3)$. Substituting into $b h(t)$ proves Claim 2.

### 4. Two-use tangent test

At a fixed genie past, the first-use input law has independent marginals $(a,b)$. When the first output is zero, the HW genie splits it into supports $\{00,10\}$ and $\{00,01\}$. On either support the unfixed bit has probability $s=(a+b-2ab)/(1-ab)$ of equaling 1. If the target product laws after these branches are $(A_0,B_0)$ and $(A_1,B_1)$, the two encoders' second-use probabilities given first output zero are
\[
 x_0=A_1,\quad y_0=B_0,\qquad
 x_1=(A_0-(1-s)x_0)/s,\quad y_1=(B_1-(1-s)y_0)/s .
\]
The subscript gives the respective terminal's first input bit. If all four probabilities are valid, these laws are realized by locally chosen Bernoulli inputs.

A two-use upper bound could retain each receiver's own first bit and first output when bounding the ungenied second-use information. At the HW tangent point $v$, its equality test for terminal 2 sets the mean of $(X_{1,2}-v)\mathbf 1_{\{X_{2,2}=1\}}$ to zero conditional on each first-observation case. Terminal 1 has the reflected constraint. For first output zero these give four constraints, and the first-use test provides two further constraints. The exact script solves those six equations and normalizes the weights over seven triples of product laws, using the three rational saddle-point approximations and $v$ from the 2026-12-01 attempt. The weights are strictly positive. For first output one, include an independent copy of the resulting first-use mixture in the type and use its marginals as the second-use probabilities. This satisfies the two other tangent tests because the extra type is independent of the first outcome. This calculation verifies feasibility with the near-maximizer support. It does not require the particular optimal first-use weights or identify the exact symmetric optimizer.

## Verification

The error estimates in Claim 1 are uniform over finite mixtures. The exact two-use check runs with Python's standard library using the file [corner-window-feasibility.py](code/corner-window-feasibility.py). The frozen symmetric equality remains unverified.

## Dead ends

The direct two-use test above permits its tighter entropy tangencies and its candidate support constraints simultaneously. A stronger test could impose the true symmetric weights and include more of each local history. At one-way rates the outer-region witness also proves that tightening the earlier covariance estimate cannot eliminate the $d^{3/2}$ term from these four constraints.

## Novelty check and references

- A. P. Hekstra and F. M. J. Willems, [Dependence balance bounds for single-output two-way channels](https://doi.org/10.1109/18.42175), IEEE Trans. Inf. Theory, 1989. I used the directional outer bound as presented in [Bloemen's dissertation](https://doi.org/10.6100/IR463500), Theorem 6.3 and Table 6.2.
- C. E. Shannon, [Two-way communication channels](https://projecteuclid.org/euclid.bsmsp/1200512186), Proc. Fourth Berkeley Symp., 1961, for the independent-input region.
- A. Gohari and G. Kramer, [Dependence balance and capacity bounds for multiterminal communication and wiretap channels](https://arxiv.org/abs/2009.14814), v4, 2026, for the auxiliary-receiver setting. Searches on December 3, 2026 for binary multiplying channel corner asymptotics, sharper dependence-balance converses and asymmetric endpoint expansions found no formula for the $d^{3/2}$ term.
- Prior attempts read: [2026-11-26 survey](2026-11-26-claude-opus-5-5-db-catalog-error-survey.md), [2026-11-30 nonbinary genie](2026-11-30-claude-opus-5-5-nonbinary-parallel-channel-dead-end.md), [2026-12-01 HW certificate](2026-12-01-claude-opus-5-5-derived-channel-and-hw-certificate.md), and [2026-12-02 corner bound](2026-12-02-codex-open-network.md).
