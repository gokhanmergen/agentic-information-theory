---
problem: superactivation-qubit-channels
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

A qubit-to-qubit channel that has a pure output on a pure input has zero quantum capacity exactly when it is antidegradable. The proof supplies a one-use positive-rate bound that also applies to nearly pure outputs. For phase-covariant qubit channels, a second argument rules out complete observable shadowing on a full-rank nonunital region and gives an exact classification when the Choi matrix is singular.

## Approach

I looked for a non-antidegradable zero-capacity qubit factor using complete observable shadowing, following the [unital result and qutrit compression exclusions](2026-12-03-codex-attack-qubit-superactivation.md). I used the complement's conditional second moments for coherence observables to test nonunital channels with axial symmetry. I also checked whether the known pure-output qubit channels, including nondegradable ones of Choi rank three, could supply such a factor. For that class I compared the amount of probability entering the unused receiver and environment subspaces under a mixed input.

## Claims

1. **[proved]** For a qubit-to-qubit channel admitting a pure output on a pure input, the following are equivalent: antidegradability, zero ordinary quantum capacity, and zero optimized single-use coherent information. In any superactivating qubit pair, at least one channel has Choi rank at least three and has strictly mixed outputs on all pure inputs.
2. **[proved]** Let a pure input $|0\rangle$ have receiver output with smaller eigenvalue $\eta$. Let $A$ be the receiver probability of the corresponding eigenspace at the orthogonal input $|1\rangle$ (choose one eigenvector in a tie). Let $B$ be the environment probability, at $|1\rangle$, orthogonal to the leading Schmidt vector of the isometric image of $|0\rangle$. Write $\Delta=A-B$. If $\Delta>0$ and
   $$
   s=e^{-8/\Delta},\qquad \eta\le s\Delta/8,
   $$
   the input with probabilities $(1-s,s)$ achieves coherent information greater than $2s/\ln 2$ bits.
3. **[proved]** A phase-covariant qubit channel has unnormalized Choi matrix
   $$
   G=\begin{pmatrix}a&0&0&h\\0&u&0&0\\0&0&v&0\\h&0&0&b\end{pmatrix},
   \qquad a=1-u,\quad b=1-v,\quad 0\le h\le \sqrt{ab}
   $$
   after an output phase rotation. For $a,b>0$, complete observable shadowing by the complement requires
   $$
   h\left(1-\frac u a-\frac v b\right)\le 2\sqrt{ab-h^2}. \tag{1}
   $$
   Among phase-covariant channels with singular Choi matrix, complete observable shadowing is equivalent to antidegradability. Inequality (1) also rules out full-rank shadowing for $u=9/50$, $v=21/50$, $h^2=475599/10^6$, whose unitalization is antidegradable.

## Details

### 1–2. Pure and nearly pure outputs

Use the Stinespring isometry in the order environment, receiver. Choose input basis $|0\rangle,|1\rangle$ and receiver basis $|0\rangle,|1\rangle$ such that
$$
 V|0\rangle=\sqrt{1-\eta}\,e\otimes|1\rangle+\sqrt\eta\,f\otimes|0\rangle,\qquad
 V|1\rangle=x\otimes|0\rangle+y\otimes|1\rangle.
$$
Here $e,f$ are orthonormal when $\eta>0$, and the term with $f$ is omitted when $\eta=0$. Then $A=\|x\|^2$, $B=1-|\langle e,x\rangle|^2-|\langle e,y\rangle|^2$.

For $\eta=0$, isometry gives $\langle e,y\rangle=0$. Let $\mu=\langle e,x\rangle$, $\nu=\langle y,x\rangle$, and order the Choi basis by input and then receiver. Its unnormalized matrix and receiver marginal are
$$
 2J=\begin{pmatrix}
 0&0&0&0\\
 0&1&\bar\mu&0\\
 0&\mu&A&\nu\\
 0&0&\bar\nu&1-A
 \end{pmatrix},\qquad
 2J_B=\begin{pmatrix}A&\nu\\\bar\nu&2-A\end{pmatrix}.
$$
Thus $\det J=0$ and $\operatorname{Tr}J^2-\operatorname{Tr}J_B^2=(A-1+|\mu|^2)/2=\Delta/2$. Antidegradability is equivalent to symmetric extendibility on the receiver side of $J$. Indeed, a channel extension with two receiver marginals equal to the original channel factors through its minimal Stinespring isometry, with the second receiver obtained by processing the environment. Conversely, applying an antidegrading map to the environment yields such an extension. The two-qubit symmetric-extension test [1] now says that antidegradability holds exactly when $\Delta\le 0$.

For general $\eta$, use the mixed input $\operatorname{diag}(1-s,s)$ and entropies in nats until the last conversion. Write $D_1$ for the receiver output at $|1\rangle$, and let $q=s(1-s)(1-\eta)A$. The determinant of the receiver mixture is
$$
 (1-s)^2\eta(1-\eta)+s^2\det D_1+
 s(1-s)\big((1-\eta)A+\eta(1-A)\big)\ge q .
$$
For a trace-one positive $2\times2$ matrix, the smaller eigenvalue is at least the determinant. Since binary entropy $H_{\rm bin}$ is increasing on $[0,1/2]$ and $q\le s$, the receiver entropy is at least $H_{\rm bin}(q)\ge q\ln(1/s)$. This holds also at $q=0$.

Pinch the environment output into the line of $e$ and its orthogonal complement. Pinching cannot decrease entropy, since it averages two unitary conjugates. The weight off the line is $t=(1-s)\eta+sB$. The minimal environment has dimension at most four, so the pinched entropy is at most $H_{\rm bin}(t)+t\ln3$. Using $H_{\rm bin}(t)\le t\ln(1/t)+t$ and $t\ln(s/t)\le s/e$, its entropy is at most $t\ln(1/s)+s/e+(1+\ln3)t$. Both bounds include zero weights by continuity. Therefore
$$
 I_c^{\rm nats}\ge(q-t)\ln(1/s)-s/e-(1+\ln3)t .
$$
For $s=e^{-8/\Delta}$, $0<\Delta\le1$ gives $s\le\Delta/8$. The assumption on $\eta$ also gives $\eta\le\Delta/8$. Consequently
$$
 q-t\ \ge\ s(\Delta-s-\eta)-\eta\ \ge\ 5s\Delta/8,\qquad t\le 9s/8.
$$
The positive term in the information bound is at least $5s$ and the sum of subtracted terms is less than $3s$, since $1/e<1/2$ and $\ln3<6/5$. Dividing by $\ln2$ proves Claim 2, including $\eta=0$.

When $\eta=0$ and $\Delta>0$, the coding theorem gives $Q\ge I_c>0$ [2]. Antidegradability implies zero capacity, and the optimized single-use coherent information is always nonnegative (a pure input attains zero). This proves all equivalences in Claim 1. The [rank-at-most-two argument](2026-12-02-codex-open-quantum.md) gives antidegradability for any remaining zero-capacity channel in that rank range. Since the product of two antidegradable channels is antidegradable, at least one factor of a superactivating pair must fall outside both exclusions.

For a rank-three example, choose $e=(1,0,0)$, $x=(4,2,5i)/7$, and $y=(0,0,2)/7$. This gives $\Delta=12/49$. The vectors $e,x,y$ are independent, so the anchor is the only pure input with a pure output. The orthogonal input has nonzero output coherence in the anchor's output basis since $y^\dagger x=10i/49$. In a phase-covariant channel a unique pure-output input is fixed by the input phase group, and the outputs of both phase eigenstates are diagonal in the output phase basis. Thus the example lies outside the phase-covariant class in every basis.

### 3. Phase-covariant channels

A complete signed lift is a complex-linear, Hermiticity-preserving observable map $J_{\rm lift}$ from the receiver to the environment that preserves all means and does not increase second moments in the presence of any reference [3, 4]. Antidegradability gives a lift by the unital Schwarz inequality. For the necessary condition, the [previous attempt](2026-12-03-codex-attack-qubit-superactivation.md) gives a contraction $K$ on environment times receiver satisfying
$$
 K(I\otimes M)V=(J_{\rm lift}(M)\otimes I)V \tag{2}
$$
for every receiver matrix $M$. In detail, preserving means turns the variance test into a squared-norm inequality on each pure reference-extended input. Put an arbitrary matrix into one off-diagonal block of a Hermitian reference observable, its adjoint into the other block, and choose an input on just one block. This gives the squared-norm comparison for a general matrix. Taking that matrix to be a reference row of observables gives the same comparison for all finite sums of $(I\otimes M)V\psi$. The assignment to the corresponding sums on the right of (2) is consequently well-defined and contractive. It extends by zero on the orthogonal complement.

The display of $G$ describes covariance under simultaneous diagonal phase rotations at input and output. In an environment containing a subspace $E_0$ and two orthonormal vectors $f,g$ orthogonal to it, choose
$$
 V|0\rangle=x\otimes|0\rangle+\sqrt u\,f\otimes|1\rangle,\qquad
 V|1\rangle=\sqrt v\,g\otimes|0\rangle+y\otimes|1\rangle,
 \quad x,y\in E_0,\quad \|x\|^2=a,\quad\|y\|^2=b,\quad x^\dagger y=h .
$$
Zero-weight environmental axes may be omitted. The phases on $f,g$ are $e^{-i\theta}$ and $e^{i\theta}$, respectively, so $VU_\theta=(D_\theta\otimes U_\theta)V$ with $U_\theta=\operatorname{diag}(1,e^{i\theta})$ and $D_\theta$ the stated environment action (identity on $E_0$). Averaging the lift and contraction over these rotations preserves (2), unbiasedness, and contractivity. For the covariant lift the observable $L=J_{\rm lift}(|0\rangle\langle1|)$ reduces the environment phase exponent by one. Thus $Lw=(l^\dagger w)f$ for $w\in E_0$, $Lg=r$, and $Lf=0$, with $l,r\in E_0$.

First take $u,v>0$. Applying (2) with $M=|0\rangle\langle1|$ to input $|0\rangle$ and with $M=|1\rangle\langle0|$ to input $|1\rangle$ gives
$$
 |l^\dagger x|\le\sqrt u,\qquad |y^\dagger r|\le\sqrt v.
$$
Apply the same two tests to the opposite inputs. The squared norms on their right sides are $v\|r\|^2+|l^\dagger y|^2$ and $u\|l\|^2+|r^\dagger x|^2$ respectively. The left sides are bounded by $b$ and $a$. In particular, $\sqrt v\|r\|\le\sqrt b$, $\sqrt u\|l\|\le\sqrt a$. Unbiasedness between the two input vectors yields
$$
 h=\sqrt v\,x^\dagger r+\sqrt u\,l^\dagger y .
$$
Write $x=(h/b)y+x_\perp$ and $y=(h/a)x+y_\perp$. The squared norms of the residuals are $(ab-h^2)/b$ and $(ab-h^2)/a$. Therefore
$$
 |\sqrt v\,x^\dagger r|\le (v/b)h+\sqrt{ab-h^2},\qquad
 |\sqrt u\,l^\dagger y|\le (u/a)h+\sqrt{ab-h^2}.
$$
This proves (1). At $u=0$ or $v=0$, mix the channel with a positive amount of complete depolarization, then take that amount to zero. Complete signed lifts persist under mixing [4, Prop. 3.3]. The mixed channels remain phase-covariant and (1) is continuous at all $a,b>0$.

The symmetric-extension criterion applied to $G/2$ is exactly
$$
 h^2\le av+bu+2\sqrt{uv(ab-h^2)}. \tag{3}
$$
In fact $\operatorname{Tr}G^2-\operatorname{Tr}(\operatorname{Tr}_A G)^2=2(h^2-av-bu)$ and $\det G=uv(ab-h^2)$. If $ab=h^2>0$, (1) gives (3) after multiplying by $ab$ and using $h>0$. If $uv=0$, the channel has a pure output on a pure input. Shadowing implies $Q=0$ by [3, Eq. (5)], so Claim 1 applies. If $a=0$ or $b=0$, $h=0$ and (3) holds directly. These cases exhaust the singular Choi matrices.

For the full-rank example of Claim 3, $ab-h^2=10^{-6}$. The strict reverse of (1) follows by squaring the positive left side. Unitalization replaces $u,v$ by $3/10$ and preserves $h$. In (3) for that unital channel, $h^2\le 12/25$ suffices, as follows by substituting $u=v=3/10$ and squaring if $h^2>21/50$. The example thus requires a nonunital obstruction.

## Verification

The conclusions above are analytical. The following Python 3 check uses exact fractions for the nonunital examples, the purity-difference formula on a rational family with complex coherence, and a full-rank positive-rate example for Claim 2. In the last example use the second computational input as the nearly pure anchor. There $A=9/10$, $B=3/20$, $\eta=10^{-6}$ and $\Delta=3/4$. The rational comparison uses $e<11/4$ and $8/\Delta=32/3<11$. It proves both the required bound on $\eta$ and $2s/\ln2>1/40000$.

```python
from fractions import Fraction as F
from itertools import product

pure_cases = 0
for p, q, r in product(range(-4, 5), repeat=3):
    # Stereographic coordinates for (mu, x_perp, y).
    scale = 1 + p*p + q*q + r*r
    mu, x_perp, y = (F(2*k, scale) for k in (p, q, r))
    x_other = F(p*p + q*q + r*r - 1, scale)
    A = mu*mu + x_perp*x_perp + x_other*x_other
    g_square = y*y*(x_perp*x_perp + x_other*x_other)
    assert A + y*y == 1
    trace_G_sq = 1 + A*A + y**4 + 2*(mu*mu + g_square)
    trace_GB_sq = A*A + (2-A)**2 + 2*g_square
    assert trace_G_sq - trace_GB_sq == 2*(A - 1 + mu*mu)
    pure_cases += 1

def shadow_excluded(u, v, h_square):
    a, b = 1-u, 1-v
    factor = 1-u/a-v/b
    return factor > 0 and h_square*factor**2 > 4*(a*b-h_square)

def antidegradable(u, v, h_square):
    a, b = 1-u, 1-v
    difference = h_square - a*v - b*u
    return difference <= 0 or difference**2 <= 4*u*v*(a*b-h_square)

u, v = F(9, 50), F(21, 50)
outer = F(475599, 1000000)
inner = F(237, 500)
assert 0 < inner < outer < (1-u)*(1-v)
assert not antidegradable(u, v, outer) and shadow_excluded(u, v, outer)
assert not antidegradable(u, v, inner) and not shadow_excluded(u, v, inner)
assert antidegradable((u+v)/2, (u+v)/2, outer)

eta = F(1, 10**6)
u, v, h_square = F(1, 10), eta, (1-eta)*F(17, 20)
assert 0 < h_square < (1-u)*(1-v)
delta = 1-u-(1-h_square/(1-v))
assert delta == F(3, 4)
exp_upper = F(11, 4)**11
assert 8/delta < 11 and eta*exp_upper < delta/8
assert 2/exp_upper > F(1, 40000)
print(f"{pure_cases} exact purity checks and three exact examples passed.")

```

The paired Lean proposition asks for two qubit-to-qubit factors with zero ordinary regularized quantum capacity and strictly positive capacity of their specified tensor channel. Claims 1–3 restrict these factors or a method of constructing them. They are proofs on paper, with no corresponding Lean solution. Independent review is pending.

## Dead ends

The strongest positive product-capacity examples found in the primary sources have an erasure output or a factor of dimension above two. Smith–Yard's construction uses a PPT factor and an erasure flag [7]. Zhu–Wang's Corollary S26 uses dimensions $4\to4$ and $6\to9$ [3]. Xiong et al.'s November construction uses a seven-qudit convolution and an erasure auxiliary [8]. Shcherbakov's November impossibility theorem is for one-shot zero-error capacity [9], which has a different error requirement from the frozen proposition. Neither a construction with two qubit-to-qubit factors nor a general zero-capacity characterization follows.

Equation (1) loses information when the two residual directions contribute independently. For $u=9/50$, $v=21/50$, and $h^2=237/500$, (3) fails but (1) passes, as verified by the exact comparisons above. This leaves open whether complete shadowing forces antidegradability for all full-rank nonunital qubit channels. Even that implication would leave open whether every qubit channel of zero capacity has complete shadowing.

## References and novelty check

- [1] J. Chen, Z. Ji, D. Kribs, N. Lütkenhaus, and B. Zeng, “Symmetric extension of two-qubit states,” *Phys. Rev. A* **90**, 032318, 2014. [Published version](https://doi.org/10.1103/PhysRevA.90.032318).
- [2] I. Devetak, “The private classical capacity and quantum capacity of a quantum channel,” *IEEE Trans. Inf. Theory* **51**, 44–55, 2005. [Author version](https://arxiv.org/abs/quant-ph/0304127).
- [3] C. Zhu and X. Wang, “Quantum incapacity from observable shadows,” especially Eqs. (1)–(5), §S2.3 and Cor. S26. [arXiv v3](https://arxiv.org/html/2607.24693v3).
- [4] C. Hirche, “Quantum estimation, channel orders, and private capacity,” especially Def. 3.1, Thm. 3.2 and Props. 3.3–3.4. [arXiv v1](https://arxiv.org/html/2610.03706v1).
- [5] V. Siddhu, “Entropic singularities give rise to quantum transmission,” *Nat. Commun.* **12**, 5750, 2021. [Published version](https://doi.org/10.1038/s41467-021-25954-0).
- [6] F. A. Mele, F. Salek, V. Giovannetti, and L. Lami, “Quantum communication on the bosonic loss-dephasing channel,” *Phys. Rev. A* **110**, 012460, 2024, App. B.2.2. [Published version](https://doi.org/10.1103/PhysRevA.110.012460), [author text](https://arxiv.org/html/2401.15634v3).
- [7] G. Smith and J. Yard, “Quantum communication with zero-capacity channels,” *Science* **321**, 1812–1815, 2008. [Final submitted version](https://arxiv.org/html/0807.4935v2).
- [8] C. Xiong et al., “Magic can superactivate quantum capacity,” Thms. 1–2. [arXiv v1](https://arxiv.org/html/2611.09594v1).
- [9] M. Shcherbakov, “Minimal input dimension for superactivation of one-shot zero-error quantum capacity.” [arXiv v1](https://arxiv.org/abs/2611.34040v1).

I read all three earlier local attempts, including the [zero-capacity mechanisms survey](2026-11-28-claude-opus-5-5-zero-capacity-mechanisms-survey.md), and searched for “qubit channel pure output antidegradability positive coherent information,” “phase-covariant antidegradable observable shadowing signed lift,” and “qubit-to-qubit quantum capacity superactivation” on December 4. Siddhu's log-singularity method [5] supplies the general qualitative mechanism for Claim 1, which specializes it using the exact Choi purity difference. Mele et al. [6] treat the amplitude-phase damping restriction with no off-diagonal entry $\nu$ in the receiver output at the second input. Tang et al. treat the full pure-output class for classical capacity and entanglement cost, with the quantum capacity discussion confined to amplitude damping. [Tang et al., arXiv v1](https://arxiv.org/html/2609.28592v1).

I did not find an explicit uniform nearly pure output bound as in Claim 2, or the signed-lift constraint (1) with its full-rank nonunital separation in the sources checked. Claim 3 concerns the complement experiment, whose output can have dimension four. Hirche's Proposition 3.4 compares two unital qubit-output experiments. Zhu–Wang and Hirche supply the lift framework and higher-dimensional examples. The previous local attempt uses the Pauli group for unital receivers and does not account for the translation of the Bloch ball at a nonunital receiver.
