---
problem: private-vs-quantum-capacity-gap
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For every qubit-to-qubit channel, private capacity exceeds **single-use** maximized coherent information by at most **0.221272 bits**. This more than halves the general half-bit ceiling on $P-Q$ for qubits and also bounds the private rate of any putative $Q=0$ witness. The same constant bounds the gap between one-way distillable key and the hashing lower bound for all two-qubit states. Whether a qubit channel with $Q=0<P$ exists remains open.

## Approach

I tried to exclude a witness by decomposing the Choi state into rank-two states with nonpositive coherent information. This would force antidegradability (see Dead ends). I instead use the decomposition to extend the receiver to a degradable channel and bound the increase in coherent information. The extension may be chosen **after seeing each input marginal** of a block ensemble. This permits a spectral decomposition of a two-qubit state even when none of the individual terms has the correct reference marginal for a trace-preserving channel.

The key steps are to keep a single receiver observable fixed when making rank-two states, and to interpolate to the first symmetrically extendible state on a line of fixed eigenvectors. The latter step has to account for a possibly biased receiver.

## Claims

All entropies are in bits. Write $h$ for binary entropy, $[z]_+=\max(0,z)$, $I(J)=S(J_B)-S(J_{RB})$, and $Q^{(1)}$ for the maximum coherent information on one use. Define
$$
 x_0=(3-\sqrt5)/4,\qquad h(p_0)+p_0=1,\quad 0<p_0<1/2,\qquad
 C=(1/3-p_0)\log_2((1-x_0)/x_0).
$$
The root is unique by monotonicity. We have $0.221271153091<C<0.221271153092$.

1. **[proved]** For qubit-to-qubit channels $N_i$, any finite-dimensional antidegradable channel $M$, and any joint input ensemble, including entangled code states,
   $$
   \chi_B-\chi_E\ \le\ \sum_i \big(Q^{(1)}(N_i)+C\big)
   \quad\text{on}\quad (\bigotimes_i N_i)\otimes M.
   $$
   The auxiliary channel may be omitted. In particular $P(N)-Q(N)\le P(N)-Q^{(1)}(N)\le C$ for every qubit-to-qubit $N$.
2. **[proved]** For every two-qubit $J_{RB}$ with Eve holding a purification and public communication from $R$ to $B$ only,
   $$
   K_\to(J)\le [I(J)]_+ + C\le D_\to(J)+C,
   $$
   with $K_\to,D_\to$ the distillable key and distillable entanglement.
3. **[proved]** Both results hold with a state-dependent penalty given below at each marginal. For a joint state of rank at most two this penalty is zero.

## Details

### A common receiver extension for the two applications

Let $F(J)$ be the infimum of $\sum_j w_j[I(J_j)]_+$ over finite convex decompositions $J=\sum_j w_jJ_j$ into states of rank at most two. We can also include any state extendible on $B$ for zero cost. Indeed symmetrize its extension on $RBB'$ and diagonalize jointly with the swap. Each pure eigenstate gives an $RB$ marginal of rank at most two with $S(RB)=S(B')=S(B)$.

Each rank-two or rank-one term of nonpositive coherent information is extendible on $B$. For positive coherent information, purify to $RBE$ with $E$ a qubit. Then $RE$ is extendible on $E$. Both facts follow from Chen et al. [1, Thm. 1]. The criterion on $RB$ is
$$
 \operatorname{Tr} J_B^2\ \ge\ \operatorname{Tr} J^2-4\sqrt{\det J}.
 \tag{1}
$$
For a pure three-qubit state the relevant determinants vanish and the comparison reduces to the purities of $B,E$, ordered oppositely to their entropies. In the positive case, applying an isometry to the purifying $B$ of $RE$ produces a purification of the extension on $REE'$. Thus a channel on $B$ can reproduce $RE$ with $E'$ playing the role of $E$. This recovers the rank-two dichotomy of [2, Prop. 2.9].

Refine the zero-cost terms into swap eigenstates as above, taking $E=B'$ for them. Each term now has a purification with a channel from $B$ to $E$ reproducing $RE$. Combine the purifications coherently with amplitudes $\sqrt{w_j}$, giving a copy of the orthogonal label $j$ to both $B$ and $E$. Call the enlarged systems $\widehat B,\widehat E$. Discarding Bob's flag recovers $J$, and reading the flag and degrading conditionally reproduces $R\widehat E$ from $R\widehat B$. The two flag entropies cancel, so $S(\widehat B)-S(\widehat E)$ equals the decomposition cost.

For a channel $N$ and a fixed input state $\rho$, take $J=(\mathrm{id}\otimes N)(\psi_\rho)$, where $\psi_\rho$ purifies $\rho$. The combined purification has the same reference marginal as $\psi_\rho$, hence is obtained from it by an isometry on the input support. This gives a degradable extension of $N$ on that support. Indeed equality on $\psi_\rho$ gives equality of the maps on all matrix units there by dividing by the nonzero Schmidt coefficients. This applies both to discarding Bob's flag and to the degrading map. Every ensemble with average marginal $\rho$ is supported there by positivity. In this dilation the enlarged Eve **together with the discarded receiver flag** forms a complementary output of the original channel. By uniqueness of Stinespring dilations on the input support, the original Eve can simulate that output and discard the flag.

Apply this independently to each marginal of the average block input. For $M$ use that its joint reference-output state is extendible by processing the environment. The same swap-eigenstate construction works in any dimensions and gives cost zero. Passing to the enlarged receivers can only increase private information by data processing on both sides. For a product of degradable channels the private information is at most the sum of their coherent informations on the average input marginals. To see this, write the private information as the coherent information of the average minus the average of the coherent informations. Degradability implies concavity by Holevo data processing, hence nonnegativity by decomposing into pure states. Subadditivity follows because the total correlation $\sum_i S(B_i)-S(B^n)$ cannot increase under the product degrading map (relative entropy to the product of marginals). Taking infima gives the upper bound $\sum_i F(J_i)$.

For the state application, use the enlarged purification on each copy. The original purifying Eve can again simulate the enlarged Eve. Regard the enlarged purification as a channel isometry applied to a purification of the fixed input, with $R$ the untouched reference as above. A POVM on $R^n$ steers the inputs into an ensemble averaging to the product input. Conditional on a public label $T$ generated from its outcome $X$, the private information is bounded by the product channel's coherent information at the conditional average. By concavity, averaging over $T$ bounds $I(X;\widehat B^n|T)-I(X;\widehat E^n|T)$ by $n$ times the decomposition cost. Devetak and Winter [3, Thms. 8 and 10] give $K_\to\le F$ and the hashing bound $D_\to\ge[I]_+$.

It remains to bound $F(J)-[I(J)]_+$. This also proves the channel assertions since $[I(J_i)]_+\le Q^{(1)}(N_i)$ by the pure-input value zero. The regularization uses the suprema in `lean/InfoTheory/Core/Quantum.lean`, equivalently the private coding formula [4].

### Spectral bound for Claim 3

An extendible state has $F=0$. If $\lambda_{\max}(J)\le 1/2$ this holds by (1), since $\operatorname{Tr}J^2\le\lambda_{\max}(J)$. Pure states have zero gap. Otherwise write
$$
 J=J(p),\qquad J(t)=(1-t)\phi+t\sigma,\qquad 0<p<1/2,
$$
where $\phi$ is the top eigenprojector and $\sigma$ is supported on its orthogonal complement with three eigenvalues $q=(q_1,q_2,q_3)$ including zeros. Set
$$
 H=H(q),\qquad m=(\textstyle\sum_i\sqrt{q_i})^2,\qquad A=1/(1+m).
$$
For a nonextendible $J$ we have $p<A$. Indeed at $A$, the square root of the leading eigenvalue equals the sum of the other square roots. Consequently $\operatorname{Tr} J(A)^2-4\sqrt{\det J(A)}=1/2$ by expansion. For $t=1/2$ extendibility also holds, hence throughout $[A,1/2]$ by convexity.

Writing $G=F(J)-[I(J)]_+$, we obtain both
$$
 G\le\min\{pH,\ 1-h(p)\}, \tag{2}
$$
and for **any** $2/25\le x\le p$,
$$
 G\le\left[ (A-p)\frac{1-h(x)}{A-x}
                  -[1-h(p)-pH]_+ \right]_+ . \tag{3}
$$
Use the smallest available bound. In particular (2) vanishes at rank two.

**Fixed observable.** For each $t\le1/2$,
$$
 F(J(t))\le [S(J(t)_B)-h(t)]_+. \tag{4}
$$
Choose a Pauli observable along the Bloch vector of $J(t)_B$, arbitrary if zero. Decompose $\sigma$ into pure states each giving the same expectation of that observable as $\sigma$. Indeed at rank $r\ge2$ one can perturb by a nonzero Hermitian matrix on the support preserving trace and expectation ($r^2>2$), and split at the two positivity endpoints to reduce rank. Pair every resulting projector with $\phi$ in proportions $t,1-t$. The entropy of each pair is $h(t)$ by orthogonality. The receiver Bloch vector has the same projection as that of $J(t)_B$, so its length can only increase. This proves (4), and subtracting $[S(J_B)-h(p)-pH]_+$ gives (2).

**Interpolation.** Take $a\in(p,A]$ at the first extendible state starting at $p$. There is equality in (1) by continuity. Write
$$
 y(t)=4t-2(1+\textstyle\sum_i q_i^2)t^2+
 8\sqrt{q_1q_2q_3}\,t^{3/2}\sqrt{1-t},\qquad
 s(t)=h((1-\sqrt{1-y(t)})/2).
$$
Here $y(t)=2(1-\operatorname{Tr}J(t)^2+4\sqrt{\det J(t)})$, so $S(J(a)_B)=s(a)$. On $[x,A]$ we have $4t(1-t)\le y(t)\le1$. For the upper bound use
$$
 1-2\sum_i b_i^4+8\prod_i b_i=\prod_i(\textstyle\sum_j b_j-2b_i)
$$
for the four eigenvalue square roots $b_i$ with $\sum_i b_i^2=1$. The factor for the largest is nonpositive up to $A$, the others nonnegative. Moreover $y$ is concave there. Differentiating twice and dropping the negative terms from the square root of $1-t$ gives
$$
 y''(t)\le -16/3+6/\sqrt{27t}<0\qquad(t\ge2/25).
$$
The entropy as a function of $y$ is increasing and concave, as is seen from its series
$1-\sum_{k\ge1}(1-y)^k/(2k(2k-1)\ln 2)$.
Thus $s$ is concave, $s(x)\ge h(x)$ and $s(A)=1$. In particular
$$
 S(J(a)_B)\ge 1-(A-a)L,\qquad L=(1-h(x))/(A-x).
$$

Mix $J(x)$ with $J(a)$ using weight $w=(a-p)/(a-x)$ on the former. By convexity of $F$ and (4) we may assume $S(J(x)_B)>h(x)$, since otherwise $F(J)=0$. We get
$$
 F(J)\le w(S(J(x)_B)-h(x))\le (A-p)L.
$$
Also, by concavity of receiver entropy,
$$
 F(J)-I(J)\le h(p)+pH-w h(x)-(1-w)S(J(a)_B)
 \le h(p)+pH-1+(A-p)L .
$$
Taking the smaller bound and allowing for the discarded zero case proves (3). Replacing the receiver entropy at the boundary by one without this argument would give the wrong direction.

### Uniform constant for Claims 1 and 2

In (2)–(3) we may round $H,A$ **up** to $B,D$ with $D\le1/2$, since $(A-p)/(A-x)$ increases with $A$. Put $L=(1-h(x))/(D-x)$, which may also be rounded up. For a target $c>0$ put $u=D-c/L$. It suffices to verify
$$
 2/25\le x< u<D,\quad xB\le c,\quad
 h(u)+uB\le1,\quad h'(u)+B\ge L. \tag{5}
$$
For $p<x$ use (2). For $p\ge u$ the first term in (3) suffices. Between $x$ and $u$, the function $(D-p)L+h(p)+pB-1$ increases to a value at most $c$ by concavity and the derivative test. This proves (5).

For $m\le1.9$ use $H\le\log_2 m$ by Jensen applied to $1/\sqrt{q_i}$ on the positive entries. Split (2) at $p=0.235$. Both $0.235\log_2(1.9)$ and $1-h(0.235)$ are below $C$.

For $m\ge2$, Sakai and Iwata [5, Thm. 2, (285)] at order $1/2$ give
$$
 m=\frac{(2+t)^2}{2+t^2},\qquad H\le B(t)=
 \log_2(2+t^2)-\frac{2t^2\log_2 t}{2+t^2},\qquad 0\le t\le1.
$$
The maximizing law is proportional to $(1,1,t^2)$, and both functions increase by differentiation. Use continuity at zero.

**Central interval.** Take $1.9\le m\le2$ or $0\le t\le1/50$ (so $2\le m\le2.04$). In (5) take $x=x_0$, $D=A$, $c=C$, and
$$
 B=\begin{cases}
 1+(m-2)/(2\ln 2),&m\le2,\\
 1+(m-2)/5,&m\ge2.
 \end{cases}
$$
On the left this is the tangent to $\log_2 m$. On the right $m-2\ge t$ and
$B(t)-1\le t^2(1/(2\ln 2)+\log_2(1/t))\le t/5$,
since $t\log_2(1/t)$ increases up to $1/50$ and $\log_2 50<6$.

Write $b=1-C/(1-h(x_0))$, so $u=x_0+b(A-x_0)$. The identity $8x_0(1-x_0)^2=1$ gives $1-h(x_0)=(1/3-x_0)h'(x_0)$. Thus $u=p_0$ at $m=2$. The rational bounds checked below give
$$
 .253<b<.254,\quad .225<u<.231,\quad
 1.7<h'(u)<1.8,\quad L<2.16.
$$
Here $.92<B<1.01$, so $x_0B<C$ and the slope test holds. The derivative of $h(u)+uB$ in $m$ equals $uB'-b(h'(u)+B)/(1+m)^2$. It is positive to the left of two by $.225/1.40>.254(2.8)/2.9^2$, and negative to the right by $.231/5<.253(2.7)/3.04^2$. Hence its maximum is one. This proves (5) with the stated constant.

**Remaining interval.** On each $[i/100,(i+1)/100]$, $2\le i\le99$, use $D=A$ at the left endpoint and $B=B(t)$ at the right endpoint rounded up. With $z=m_{\rm left}-2$ use the rational choice $x=.191/(1+.9z+.47z^2)$. The checker verifies (5) on all 98 intervals with $c=.221271<C$. This completes the proof.

The constant is sharp **for (2)–(3) alone**. At $q=(1/2,1/2,0)$ and $p=p_0$, (2) gives $p_0>C$. In (3) the subtracted term vanishes and the slope is minimized at $x_0$, since the tangent to $h$ there passes through $(1/3,1)$. These spectral parameters occur for a Bell-diagonal state. There is no claim that the actual capacity gap attains $C$.

## Verification

Run [the standard-library checker](code/scheduled_1212_gap.py) with
`python3 attempts/private-vs-quantum-capacity-gap/code/scheduled_1212_gap.py`.
All its calculations are rational. It brackets $x_0$ by squaring, $p_0$ by entropy comparisons, and $C$ by monotonicity. After exact power-of-two range reduction to $[1,2]$ it sums 16 terms of the series for $2\operatorname{atanh}((x-1)/(x+1))$, bounds the remainder by a geometric series, and rounds the resulting logarithm intervals outwards. It checks the central estimates and all of (5) on the remaining intervals. The finite computation proves scalar inequalities. The quantum reductions and the passage from intervals to the continuum are hand proofs. No Lean resolution or independent review is claimed.

## Dead ends

To force $P=0$ at every zero-$Q$ qubit channel one might try to make the decomposition cost vanish at every marginal. Already at the maximally mixed input this would make the Choi state extendible. The infimum defining $F$ is attained since the graph of the cost on rank-at-most-two states is compact and so is its convex hull in finite dimension. Every zero-cost term is extendible by (1). An extension of the Choi state gives an antidegrading map by processing its purifying environment. Conversely antidegradable channels have extendible Choi states. Thus zero cost by this method is exactly antidegradability, even allowing input-dependent decompositions.

I also tried the opposite direction on the positive-private-capacity depolarizing examples of `2026-12-11-codex-scheduled.md`. With the Bell spectrum $(1-p,p/3,p/3,p/3)$ at $p=.226$, we have $A=.25$ and $h(p)+pH>1$. Every chord in (3) is still positive. More fundamentally, any upper bound on both capacities via the same degradable extension must be positive there by that private code. I do not have the required separate zero-quantum-capacity converse. Neither the existential question in `PrivateVsQuantumCapacityGap.lean` nor the exact maximum or ratio in the broader question is settled.

## References

I searched for “private capacity quantum capacity qubit upper bound largest gap”, “private capacity arbitrary qubit channel convex roof degradable extension”, “one-way distillable key two qubit states”, and recent qubit zero-capacity results. Leung et al. [6, (1)] give $P\le(1+Q)/2$ for a qubit input, hence $P-Q\le1/2$. Their degradable construction also bounds $P$ by $(1+Q^{(1)})/2$. Smith [7] gives convex assisted bounds and [2, Secs. 2.3–2.4] already use rank-two decompositions for one-way entanglement. The improvement here is a uniform qubit bound on the gap to the single-use lower bound using (4) and interpolation at fixed spectrum of the normalized tail. It applies also to nonunital channels. I did not find this bound in the sources checked. It need not improve channel-specific extensions such as [8]. The recent complete-shadowing criterion [9] forces both capacities to vanish, which leaves the separation question open.

### Earlier attempts consulted

- [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), complementary-capacity gap bound and Pauli curvature.
- [2026-12-03-codex-attack-private.md](2026-12-03-codex-attack-private.md), single-use optimization and antidegradable weight.
- [2026-12-04-codex-scheduled.md](2026-12-04-codex-scheduled.md), product-basis comparison.
- [2026-12-06-claude-opus-5-5-depolarizing-threshold-check.md](2026-12-06-claude-opus-5-5-depolarizing-threshold-check.md), single-use audit.
- [2026-12-07-claude-opus-5-5-q-le-p-formal.md](2026-12-07-claude-opus-5-5-q-le-p-formal.md), $Q\le P$, rank restriction and half-bit ceiling.
- [2026-12-11-codex-scheduled.md](2026-12-11-codex-scheduled.md), positive private capacity by shared random bias.

### Primary sources

The result numbers refer to the linked versions.

- [1] J. Chen, Z. Ji, D. Kribs, N. Lütkenhaus and B. Zeng, [Symmetric extension of two-qubit states](https://arxiv.org/pdf/1310.3530).
- [2] F. Leditzky, N. Datta and G. Smith, [Useful states and entanglement distillation](https://arxiv.org/pdf/1701.03081).
- [3] I. Devetak and A. Winter, [Distillation of secret key and entanglement from quantum states](https://arxiv.org/pdf/quant-ph/0306078).
- [4] I. Devetak, [The private classical capacity and quantum capacity of a quantum channel](https://arxiv.org/pdf/quant-ph/0304127).
- [5] Y. Sakai and K. Iwata, [Extremal relations between Shannon entropy and the ℓα-norm](https://arxiv.org/pdf/1601.07678).
- [6] D. Leung, K. Li, G. Smith and J. Smolin, [Maximal privacy without coherence](https://arxiv.org/pdf/1312.4989).
- [7] G. Smith, [The private classical capacity with a symmetric side channel and its application to quantum cryptography](https://arxiv.org/pdf/0705.3838).
- [8] F. Kianvash, M. Fanizza and V. Giovannetti, [Bounding the quantum capacity with flagged extensions](https://quantum-journal.org/papers/q-2022-02-09-647/).
- [9] C. Zhu and X. Wang, [Quantum incapacity from observable shadows](https://arxiv.org/abs/2607.24693).
