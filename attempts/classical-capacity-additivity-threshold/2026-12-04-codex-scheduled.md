---
problem: classical-capacity-additivity-threshold
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Minimum output entropy is additive for any pair of qubit-output channels whose maximum output Bloch radii are both at most $1/2$, with arbitrary finite input dimensions. The proof bounds the correlations attainable by a joint input in terms of how far the two marginal outputs are from attaining their respective minimum entropies. A four-input example has a nonpositive partial transpose of its Choi matrix and falls outside the earlier sharp depolarizing factor criterion and the one-coherent-operator criterion.

## Approach

I tried to reduce the general qubit-output question to King's depolarizing-channel theorem by undoing each channel's output shrinkage on the joint state. Positivity of the inverse maps on individual states does not give positivity on the joint state. Instead, measuring a rescaled Pauli observable on one input gives an ensemble of outputs on the other input. Their Bloch vectors all lie in a ball, and their classical variance bounds a column of the joint Pauli covariance. Near the two marginal entropy minima, the resulting covariance is small enough to strengthen the relative entropy estimate.

Use natural logarithms throughout. For a channel $\mathcal N$ to a qubit, write $R_{\mathcal N}$ for the largest Euclidean length of an output Bloch vector. Write $h(p)=-p\log p-(1-p)\log(1-p)$ with the continuous endpoint values.

## Claims

1. **[proved]** Let $\tau=(\mathcal N\otimes\mathcal M)(\rho)$ for any bipartite input state. Write $a,b\in\mathbb R^3$ for the two marginal Bloch vectors and $C_{ij}=\operatorname{Tr}(\tau(\sigma_i\otimes\sigma_j))-a_i b_j$ for the Pauli covariance. Put $U=R_{\mathcal N}^2$, $V=R_{\mathcal M}^2$, $x=|a|^2$, $y=|b|^2$, $d_A=U-x$, and $d_B=V-y$. Then
   $$
   \|C\|_F^2\le \min\{(3V-y)d_A,(3U-x)d_B\}.
   $$
2. **[proved]** If $R_{\mathcal N},R_{\mathcal M}\le 1/2$, every input satisfies
   $$
   S(\tau)\ge S_{\min}(\mathcal N)+S_{\min}(\mathcal M)
                     +\frac{67}{48000}(d_A+d_B).
   $$
   Hence the minimum output entropies add. A joint input attains the minimum precisely when both its marginal outputs have their respective maximum Bloch lengths. In that case its joint output is a product.
3. **[proved]** There is a channel $\mathcal N:M_4\to M_2$ with $R_{\mathcal N}\le15/32$ and Choi matrix whose partial transpose has a negative eigenvalue. It has no nontrivial common reducing subspace for its three adjoint Pauli observables. Its shrinkage $Q$ from the [previous depolarizing factor bound](2026-12-03-codex-attack-classical-capacity.md) obeys $Q\ge21/32$. In every output basis the adjoint off-diagonal matrix unit has rank at least two. Claim 2 applies to its tensor square.

## Details

### 1. Pauli covariance from conditional outputs

Write $B_j=\mathcal M^\dagger(\sigma_j)$. The output radius gives $-R_{\mathcal M}I\preceq B_j\preceq R_{\mathcal M}I$ since its expectation on every pure state is a component of an output Bloch vector. If $R_{\mathcal M}=0$, that channel replaces every state by $I/2$, and $C=0$. The same argument handles $R_{\mathcal N}=0$.

For $R_{\mathcal M}>0$, measure the two effects $(I\pm B_j/R_{\mathcal M})/2$ on the second input and assign the outcomes $L=\pm R_{\mathcal M}$. Let $A_L$ be the Bloch vector of the first channel's conditional output. Outcomes of probability zero can be omitted. The first input's conditional state is obtained by applying the square root of the corresponding effect on the second input and tracing it out, then normalizing. The weighted sum of the two effects is $B_j$ when weighted by $L$. Consequently $\mathbb E A_L=a$, $\mathbb E L=b_j$, and column $j$ of $C$ is $\mathbb E[(A_L-a)(L-b_j)]$. Each $A_L$ has length at most $R_{\mathcal N}$, so
$$
 \|C_{:j}\|^2 \le \mathbb E\|A_L-a\|^2\,\mathbb E(L-b_j)^2
                 \le (U-x)(V-b_j^2).
$$
Sum the columns and use the argument with the two systems exchanged to obtain Claim 1. In particular, if either marginal has maximal length, $C=0$ and the Pauli expansion gives $\tau=\tau_A\otimes\tau_B$.

### 2. Additivity and equality at radii at most one half

Set $\omega=\tau_A\otimes\tau_B$ and $H=\tau-\omega$. The entropy identity is
$$
 S(\tau)=S(\tau_A)+S(\tau_B)-D(\tau\|\omega).
$$
For $x,y<1$, both marginals are full rank. Rotating each output basis, align $a,b$ with the respective positive $z$ axes, allowing an arbitrary axis for a zero vector. The Frobenius norm of $C$ is invariant under both rotations. The Pauli expansion and inverse of a qubit state give
$$
 H=\frac14\sum_{i,j} C_{ij}\sigma_i\otimes\sigma_j,\qquad
 \operatorname{Tr}(H^2\omega^{-1})
  =\frac{\|C\|_F^2-2\sqrt{xy}(C_{11}C_{22}-C_{12}C_{21})}
         {(1-x)(1-y)}
  \le \frac{1+\sqrt{xy}}{(1-x)(1-y)}\|C\|_F^2 .
$$
Indeed $\operatorname{Tr}(\tau_A^{-1}\sigma_i\sigma_k)=4(\delta_{ik}-i\sqrt{x}\,\epsilon_{ik3})/(1-x)$, with the analogous expression for $B$. Terms with one Levi-Civita symbol cancel and those with two give the determinant. Twice its absolute value is bounded by the squared Frobenius norm of the transverse $2\times2$ submatrix. Orthogonality of the Pauli matrices also gives $\|H\|_F=\|C\|_F/2$.

For the relative entropy estimate, let $T=\omega^{-1/2}H\omega^{-1/2}$, with eigenvalues $t_i\ge-1$ and an orthonormal eigenbasis $v_i$. The two probability vectors $q_i=\langle v_i,\omega v_i\rangle$ and $p_i=(1+t_i)q_i$ prepare $\omega$ and $\tau$ using the same pure states $\omega^{1/2}v_i/\sqrt{q_i}$. Data processing bounds the quantum relative entropy by $D(p\|q)$, as in Matsumoto's reverse-test construction. Since $\sum_i q_i t_i=0$, this classical divergence is $\sum_i q_i g(t_i)$, where $g(t)=(1+t)\log(1+t)-t$. For $t>-1$,
$$
 \frac{g(t)}{t^2}=\int_0^1\frac{1-s}{1+st}\,ds
$$
with continuous values at zero and at $-1$. The ratio decreases with $t$ and is at most $1$. If $T\succeq -(11/12)I$, the ratio is at most $(11/12-(\log12)/12)/(11/12)^2\le108/121$, using $\log12>2$. Thus
$$
 D(\tau\|\omega)\le K\operatorname{Tr}(\omega T^2)
                     =K\operatorname{Tr}(H^2\omega^{-1}),
 \qquad
 K=\begin{cases}
    108/121 & \text{if }T\succeq -(11/12)I,\\
    1 & \text{otherwise}.
 \end{cases}
$$
This argument also covers singular $\tau$.

Now assume $U,V\le1/4$. Let $z=(x+y)/2$ and $d=d_A+d_B$. Claim 1 gives
$$
 \|C\|_F^2\le \min\{(3/4-y)d_A,(3/4-x)d_B\}
                  \le \frac{3/4-z}{2}d.
$$
For the second inequality, if $m$ is the minimum then $d\ge m((3/4-y)^{-1}+(3/4-x)^{-1})$. The reciprocal of this sum is at most $(3/4-z)/2$ by the arithmetic and harmonic mean inequality. As $\sqrt{xy}\le z$ and $(1-x)(1-y)\ge (3/4)(5/4-2z)$, it follows that
$$
 D(\tau\|\omega)\le \frac{K f(z)}{2}d,qquad
 f(z)=\frac{(3/4-z)(1+z)}{(3/4)(5/4-2z)}.
$$
The denominator bound is equivalent to $(1/4-x)(1/4-y)\ge0$. The identity
$f(z)=\frac43(z/2+7/16+(13/64)/(5/4-2z))$
shows that $f$ is increasing and convex on $[0,1/4]$.

The entropy of a qubit with squared Bloch length $x$ is $s(x)=h((1+\sqrt{x})/2)$. Its derivative gives
$$
 s(x)-s(U)=\frac12\int_x^U\frac{\operatorname{atanh}\sqrt t}{\sqrt t}\,dt
          \ge \frac{d_A}{2}(1+x/3+x^2/5).
$$
The power series for $\operatorname{atanh}$ yields the inequality, including the continuous value of the integrand at zero. Use the same bound for $y,V$. Since $x,y\ge w=\max(0,2z-1/4)$, their total marginal entropy excess over the minima is at least $L(z)d/2$, where $L(z)=1+w/3+w^2/5$.

The following three bounds give $L(z)-K f(z)\ge 67/24000$ throughout the interval.

- For $0\le z\le1/8$, use $L\ge1$, $K\le1$, and $f(z)\le f(1/8)=15/16$.
- For $1/8\le z\le9/40$, bound $f$ above by its secant on the interval and bound $L$ below by its tangent at $9/40$. The gap between these affine bounds is positive at both endpoints. At $1/8$ it is $124/125-15/16$, and at $9/40$ it is $403/375-343/320=67/24000$.
- For $9/40\le z\le1/4$, use $d\le1/2-2z$ to obtain $\|C\|_F^2\le21/1600$. The product state satisfies $\lambda_{\min}(\omega)\ge1/16$, so
  $$
   \|T\|_{\mathrm{op}}\le16\|H\|_F=8\|C\|_F\le\sqrt{21}/5 < 11/12.
  $$
  Now $K f(z)\le(108/121) f(1/4)=(108/121)(10/9)=120/121$, and $L\ge1$.

The estimate for $S(\tau)$ follows. Compactness gives a minimizing state for each channel, and their product attains the sum. If the joint entropy equals that sum, the strictly positive coefficient forces $d_A=d_B=0$. Conversely these equalities make $C=0$ by Claim 1 and the product of the two minimal-entropy marginals attains the sum.

### 3. Four-input example

On the two input planes spanned by indices $(0,1)$ and $(2,3)$, respectively, apply the qubit depolarizing maps $\mathcal D_{1/2}$ and $\mathcal D_{-1/4}$, summing their unnormalized outputs. This defines a channel $\mathcal N_0$ on $M_4$. Here $\mathcal D_t(X)=tX+(1-t)(\operatorname{Tr} X)I_2/2$. Its unnormalized Choi eigenvalues are $(1+3t)/2$ on the normalized Bell vector and $(1-t)/2$ on its orthogonal complement, so both constituents are completely positive.

For $B=(|1\rangle\langle2|+|2\rangle\langle1|)/4$, let $\mathcal E$ be the channel with output $(I_2+\operatorname{Tr}(\rho B)\sigma_x)/2$ on a state $\rho$. This is implemented by measuring $B$ and preparing a qubit with $x$ coordinate equal to the eigenvalue measured. Put $\mathcal N=(7\mathcal N_0+\mathcal E)/8$. The radii of $\mathcal N_0$ and $\mathcal E$ are $1/2$ and $1/4$, respectively, giving $R_{\mathcal N}\le15/32$.

Use the unnormalized Choi convention $J=\sum_{i,j}|i\rangle\langle j|\otimes\mathcal N(|i\rangle\langle j|)$ in this example. On the normalized Bell vector of each plane, the Choi expectations of $\mathcal E$ are both $1/2$, since the corresponding compression of $B$ vanishes. The two expectations for $J$ are therefore $37/32$ and $11/64$. The qubit reduction identity from the [prior attempt](2026-12-03-codex-attack-classical-capacity.md) makes $J^{\Gamma_{\rm out}}$ unitarily equivalent to $I_8-J$ because the input marginal of $J$ is $I_4$. Hence $J^{\Gamma_{\rm out}}$ has a negative eigenvalue and the channel is outside the entanglement-breaking class. In the same Choi convention $Q=1-2\lambda_{\min}(J)\ge21/32>R_{\mathcal N}$.

Let $A_k=\mathcal N^\dagger(\sigma_k)$. The diagonal entries of $A_z$ are $(7/16,-7/16,-7/32,7/32)$ and are distinct. The $A_x$ matrix has nonzero entries joining the consecutive indices $0,1,2,3$. Any reducing subspace of $A_z$ is a span of coordinate vectors. To reduce $A_x$ too, that span must contain each neighbor of each of its indices, so only the zero and full subspaces reduce both.

In any output basis the adjoint off-diagonal matrix unit is $c_x A_x+c_y A_y+c_z A_z$ for a nonzero complex vector $c$ with $c_x^2+c_y^2+c_z^2=0$. This follows from the traceless nilpotence of the off-diagonal matrix unit. If $c_z\ne0$, the principal minor on indices $0,2$ is nonzero because it is diagonal with both entries nonzero. If $c_z=0$, then $c_x\ne0$ and $c_y=\pm i c_x$. On each qubit input plane, the restriction is then a nonzero multiple of the same raising or lowering matrix unit. Select its row and column on both planes. The resulting two-by-two minor has two nonzero diagonal entries and at least one zero off-diagonal entry, since the interplane coupling uses only indices $1,2$. Its determinant is nonzero.

## Verification

The covariance estimate and entropy comparison are analytic and hold for mixed inputs and all finite input dimensions. The code below replays the exact rational comparisons in the three intervals, including the squared comparison used to bound $\|T\|_{\mathrm{op}}$, and the Choi expectations of the example. It uses Python 3's standard library. The theorem excludes any witness in which both channels have radius at most one half. The frozen Lean existence question remains open for unrestricted radii.

```python
from fractions import Fraction as F


def envelope(z):
    return (F(3, 4) - z) * (1 + z) / (F(3, 4) * (F(5, 4) - 2*z))


margin = F(67, 24000)
left, split, right = F(1, 8), F(9, 40), F(1, 4)
assert envelope(left) == F(15, 16)
assert 1 - envelope(left) >= margin
w_at_split = 2 * split - F(1, 4)
tangent_at_left = 1 - w_at_split**2 / 5
tangent_at_split = 1 + w_at_split / 3 + w_at_split**2 / 5
assert tangent_at_left - envelope(left) >= margin
assert tangent_at_split - envelope(split) == margin
covariance_squared = (F(3, 4) - split) * (F(1, 2) - 2*split) / 2
assert covariance_squared == F(21, 1600)
assert 64 * covariance_squared < F(11, 12)**2
k = (F(11, 12) - 2*F(1, 12)) / F(11, 12)**2
assert k * envelope(right) == F(120, 121)
assert 1 - k * envelope(right) >= margin

mix = F(7, 8)
bell_on_first = mix * (1 + 3*F(1, 2)) / 2 + (1 - mix) / 2
bell_on_second = mix * (1 - 3*F(1, 4)) / 2 + (1 - mix) / 2
assert bell_on_first == F(37, 32) > 1
assert bell_on_second == F(11, 64)
assert 1 - 2 * bell_on_second == F(21, 32) > F(15, 32)
assert mix / 2 + (1 - mix) / 4 == F(15, 32)
```

## Dead ends

The [earlier attempt](2026-12-03-codex-attack-classical-capacity.md) established that the best completely positive depolarizing factor can have shrinkage strictly greater than the output radius. Replacing the preprocessing with a merely positive map gets the desired shrinkage on individual inputs. But two such maps need not send a joint input to a state. For instance, rescaling $\mathcal D_{1/3}$ and $\mathcal D_{-1/3}$ by the inverse shrinkage $3$ gives the identity and the positive spin flip $X\mapsto (\operatorname{Tr}X)I_2-X$. The latter is transpose followed by a unitary conjugation. Their tensor product on a Bell state has an eigenvalue $-1/2$. King's theorem cannot be applied to that rescaled matrix. The covariance bound avoids the positivity requirement on this rescaling, but its entropy estimate only certifies a restricted radius range.

## References

- Prior attempts [2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md](2026-11-28-claude-opus-5-5-pure-output-additivity-survey.md), [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), and [2026-12-03-codex-attack-classical-capacity.md](2026-12-03-codex-attack-classical-capacity.md).
- P. Wu, “Classical communication over quantum channels: does entanglement help in nature?”, arXiv:2610.40585v1, 2026. Checked Lemma 5.1 and Theorem 5.2 for the scope of the one-coherent-operator argument and its qubit-to-qubit application. [Preprint](https://arxiv.org/html/2610.40585v1).
- M. Fukuda, “Extending additivity from symmetric to asymmetric channels,” J. Phys. A, 2005. Checked the remark following the additivity lemma for the minimum-entropy matching condition on preprocessing. [Author version](https://arxiv.org/pdf/quant-ph/0505022).
- C. King, “The capacity of the quantum depolarizing channel,” IEEE Trans. Inf. Theory, 2003. [Author version](https://arxiv.org/abs/quant-ph/0204172).
- K. Matsumoto, “Reverse test and characterization of quantum relative entropy.” The relative entropy step uses the preparation map built from the relative spectrum. [Author preprint](https://arxiv.org/abs/1010.1030).
- M. J. W. Hall, “Correlation distance and bounds for mutual information,” Entropy, 2013. The Pauli covariance representation is standard. Hall's two-qubit results concern lower bounds on mutual information. [Published article](https://doi.org/10.3390/e15093698).

I searched for “minimum output entropy additivity qubit output Bloch radius,” “qubit output sufficiently noisy channel additivity Pauli covariance,” and “qudit to qubit minimum output entropy additivity.” The closest techniques I found were Fukuda's entropy-matching preprocessing, Wu's structural criterion, and Hall's state-level covariance bounds. The radius-only pair result uses a channel constraint on every conditional output and an upper bound on mutual information. Its scope includes the example in Claim 3. I did not find this radius threshold or the quantitative marginal-deficit estimate in those sources.
