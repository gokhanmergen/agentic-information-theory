---
problem: superactivation-qubit-channels
date: 2026-12-03
attempter: codex-attack-qubit-superactivation
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Complete observable shadowing by the complement is equivalent to antidegradability for every unital qubit-to-qubit channel. A separate obstruction rules out compressing the known zero-capacity noisy Werner–Holevo qutrit family into a non-antidegradable qubit channel using arbitrary qubit input encoding and arbitrary qubit output decoding. These results restrict possible inputs to a qubit superactivation construction. The existence of a pair in the frozen statement remains open.

## Approach

I tried two ways to obtain the required non-antidegradable zero-capacity qubit factor. First I used an arbitrary Pauli noise distribution in the complete observable-shadowing criterion, extending the existing rank-three and depolarizing calculations. Second I restricted the qutrit example to arbitrary two-dimensional input subspaces and allowed any channel from its output to a qubit. The first approach gives a dual semidefinite obstruction beyond the symmetric-extension boundary. The second bounds how much of the three input Bloch directions can survive the compression.

## Claims

1. **[proved]** The complement of a unital qubit-to-qubit channel completely shadows the channel if and only if the channel is antidegradable. More generally, for any qubit-to-qubit channel with such shadowing, the unital channel with the same Bloch linear part is antidegradable.
2. **[proved]** Let $\Lambda_x(X)=(1-x)X+\frac{x}{2}(\operatorname{Tr}(X)I_3-X^{\mathsf T})$, for $0\le x\le1$. For every isometry $V:\mathbb C^2\to\mathbb C^3$ and channel $\mathcal R:M_3\to M_2$, the Bloch linear part $T$ of $\mathcal R\circ\Lambda_x\circ\operatorname{Ad}_V$ satisfies
   $$
    \|T\|_F^2\le 2\big((1-x)^2+x^2/4\big)+\max\{1-x,x/2\}^2.
   $$
   The compressed channel is antidegradable whenever $x\ge(6-2\sqrt2)/7$, even when the isometry is replaced by an arbitrary CPTP encoder from a qubit. For isometric encoders, $\|T\|_F^2\le 7/8$ for $1/2\le x\le1$, the complete-shadowing range of the qutrit source.
3. **[proved]** For every $\mathcal L_{a,b}$ in Hirche's zero-capacity region, every CPTP compression of its output to a qubit is antidegradable. The bound $\|T\|_F^2\le7/8$ holds throughout the region.

## Details

### 1. Complete observable shadowing for unital qubit channels

Up to input and output unitaries, a unital qubit channel is Pauli, by proper-rotation singular value decomposition on its Bloch matrix and complete positivity of the resulting diagonal map. Write the channel as $\mathcal N(\rho)=\sum_{i=0}^3p_iP_i\rho P_i$, where we label the Paulis by $G=\mathbb F_2^2$, with identity $P_0$. Let $\lambda_k=\sum_i p_i h_k(i)$, where $h_k(i)=(-1)^{[k,i]}$ and $[k,i]$ is the Pauli commutation form on $G$. All indices on $\lambda$ use addition in $G$. The normalized Choi state has Bell weights $p_i$ and second marginal $I/2$. By the two-qubit symmetric-extension criterion, antidegradability is equivalent to
$$
 \sum_i p_i^2-4\sqrt{\prod_i p_i}\le\tfrac12. \tag{1}
$$
Antidegrading maps give shadowing by the unital Schwarz inequality on all reference extensions. For the reverse, it suffices to prove the result for $p_i>0$. Indeed, mix any shadowed Pauli channel with complete depolarization with arbitrarily small positive weight. Both channels have complete signed lifts, and this property is preserved by their mixture, as in Hirche's Proposition 3.3. Its full-rank antidegradability then implies (1) at the limit.

#### Necessary semidefinite constraints

Let $v_i=\sqrt{p_i}$, with Stinespring isometry $V\psi=(v_i P_i\psi)_i$ in $E\otimes B$. As in the rank-three calculation cited below, a reference-complete variance-dominating unbiased lift $J:\mathcal L(B)\to\mathcal L(E)$ gives a contraction $C$ satisfying
$$
 C(I\otimes M)V=(J(M)\otimes I)V. \tag{2}
$$
For completeness, unbiasedness converts the variance comparison to a comparison of second moments. On pure reference-extended inputs this compares squared norms. Put an arbitrary observable matrix and its adjoint in off-diagonal reference blocks to extend this norm inequality from Hermitian matrices to general matrices. Then use the reference row $\sum_i|0\rangle\langle i|\otimes M_i$ and input $\sum_i|i\rangle\otimes\psi_i$ to compare the norms of $\sum_i(I\otimes M_i)V\psi_i$ and $\sum_i(J(M_i)\otimes I)V\psi_i$. The first sum can therefore be mapped to the second by a contraction, extended by zero from the span of the first sums. Unbiasedness on the identity gives $V^\dagger C V=I$, so contractivity forces $CV=C^\dagger V=V$.

For $U=P_k$, let $D_U=\operatorname{diag}(h_k(i))$. Since $(D_U\otimes U)V=VU$, conjugating (2) by $D_U\otimes U$ and replacing $J(M)$ by $D_UJ(U^\dagger M U)D_U^\dagger$ preserves feasibility. Average these four pairs. The block-diagonal unitary $F$ with block $P_i$ on the $i$-th environment coordinate conjugates these symmetries to $I\otimes U$ and sends $V$ to $v\otimes I$. Hence $FCF^\dagger=A\otimes I$ with $\|A\|_\infty\le1$ and $Av=A^\dagger v=v$.

For $M=P_k$, the receiver side in (2), after $F$, has $P_k$ coefficient $(A\operatorname{diag}(v) h_k)_i$ in row $i$. On the environment side only column $j=i+k$ can contribute in that row. This follows since the four products $P_iP_j$ are multiples of distinct Paulis. Their phases in the $(i,j)$ and $(j,i)$ entries are complex conjugates, as are the two entries of $J(P_k)$. Multiplying by $v_i$ and taking real parts shows that $M_0 h_k$ is invariant under translation by $k$, where $M_0=\operatorname{diag}(v)\operatorname{Re}(A)\operatorname{diag}(v)$. Also $M_0\mathbf 1=M_0^{\mathsf T}\mathbf 1=p$.

Let $U_4$ be the symmetric sign matrix with entries $h_k(i)$, and let $H$ be the real $3\times3$ matrix with zero diagonal and $H_{ij}=\lambda_{i+j}$ for distinct nonzero labels. For $k\ne0$, the Fourier transform of a vector invariant under translation by $k$ is supported only on $\{0,k\}$. Consequently
$$
 (U_4/2)M_0(U_4/2)=\tfrac14
 \begin{pmatrix}1&\lambda^{\mathsf T}\\\lambda&\operatorname{diag}(z)\end{pmatrix}
$$
for some real $z$. In particular $M_0$ is symmetric. Since $\operatorname{Re}(A)$ is contractive, $-\operatorname{diag}(p)\preceq M_0\preceq\operatorname{diag}(p)$. The transform of $\operatorname{diag}(p)$ is $\frac14\left(\begin{smallmatrix}1&\lambda^{\mathsf T}\\\lambda&I+H\end{smallmatrix}\right)$. The upper constraint and the Schur complement in the lower constraint, with $u_i=1-z_i$, give the necessary conditions
$$
 L=\operatorname{diag}(u)+H\succeq0,\qquad
 R=2I-\operatorname{diag}(u)+H-2\lambda\lambda^{\mathsf T}\succeq0. \tag{3}
$$

#### Separating the non-antidegradable region

If (1) fails, $\max_i p_i>1/2$, since $\sum_i p_i^2\le\max_i p_i$. By a Pauli on the output take $p_0>1/2$, so all three $\lambda_i>0$. The Fourier relations give
$$
 \left(\sum_i p_i^2-\tfrac12\right)^2-16\prod_i p_i
   =\tfrac14\left(\sum_{i<j}\lambda_i^2\lambda_j^2-2\lambda_1\lambda_2\lambda_3\right). \tag{4}
$$
For example, the product of the four numerators $4p_i$ equals $(1+\lambda_1^2-\lambda_2^2-\lambda_3^2)^2-4(\lambda_1-\lambda_2\lambda_3)^2$, which gives (4) on expansion. Since (1) fails, $\sum_i\lambda_i^2>1$ and $s(\lambda):=\sum_i\lambda_j\lambda_k/\lambda_i>2$, using the other two nonzero labels $j,k$ in each term. On the ray from the completely depolarizing channel to this channel, probabilities stay positive and $s(t\lambda)=t s(\lambda)$. At the point where $\sum_i(t\lambda_i)^2=1$, the left side of (4) is negative. Thus the ray meets $s(\lambda_*)=2$ later and still before $\lambda$. At this point $\sum_i\lambda_{*,i}^2>1$. Write $\lambda=c\lambda_*$ with $c>1$ and use $p_*$ and $H_*$ for the probabilities and off-diagonal matrix at $\lambda_*$.

Set $r_i=\sqrt{\lambda_{*,j}\lambda_{*,k}/\lambda_{*,i}}$, so $\lambda_{*,i}=r_j r_k$, $\sum_i r_i^2=2$, and $L_*=rr^{\mathsf T}$ gives exactly the off-diagonal entries $H_*$ in (3). Define $K=2(I+H_*-\lambda_*\lambda_*^{\mathsf T})\succ0$ and $w=K^{-1}r$. To compute it, let $b_j=\sum_{i\ne0}h_i(j)r_i$ for the four labels $j$. Then $b_j^2=2+2\sum_{i\ne0}h_i(j)\lambda_{*,i}=8p_{*,j}$. The matrix $I+H_*-\lambda_*\lambda_*^{\mathsf T}$ is the Schur complement of the upper left entry of $U_4\operatorname{diag}(p_*)U_4$. Inverting that matrix gives
$$
 w_i=\frac1{32}\sum_{j=0}^3\frac{h_i(j)b_j}{p_{*,j}}
     =\frac14\sum_{j=0}^3\frac{h_i(j)}{b_j},\qquad r^{\mathsf T}w=1.
$$
In particular $(K-L_*)w=0$.

There is a real PSD matrix $X$ with diagonal $w_i^2$ and $Xr=0$. To see this, first note $D:=\prod_j b_j=2\sum_i r_i^4-(\sum_i r_i^2)^2\ne0$. Logarithmic differentiation of $|D|$ gives
$$
 r_iw_i=\frac{2r_i^2(r_i^2-1)}{D}.
$$
Put $y_i=1-r_i^2$, so $\sum_i y_i=1$. The lengths $|r_iw_i|$ are proportional to $|y_i(1-y_i)|$. When all $y_i\ge0$, the triangle inequalities follow from $y_j(1-y_j)+y_k(1-y_k)-y_i(1-y_i)=2y_jy_k$. If $y_i<0$, the other two are positive. The two triangle inequalities with a positive $y$ on the left follow from $-2y_i y_j\ge0$ and $-2y_i y_k\ge0$. The third follows from $\sum_i y_i(1-y_i)=2\sum_i\lambda_{*,i}^2-2>0$. Choose three planar vectors with norms $|r_iw_i|$ summing to zero, divide vector $i$ by $r_i$, and take their Gram matrix for $X$.

For arbitrary $u$, the linear combination $\operatorname{Tr}(XL)+w^{\mathsf T}Rw$ cancels the variable diagonal. At $\lambda_*$ it is zero by evaluating at $L_*=rr^{\mathsf T}$, $R_*=K-L_*$. At $\lambda=c\lambda_*$, the terms in $H$ scale by $c$ and the term in $\lambda\lambda^{\mathsf T}$ scales by $c^2$. The combination therefore equals
$$
 (1-c)\big(2\|w\|^2+2c(\lambda_*^{\mathsf T}w)^2\big)<0.
$$
This contradicts (3), proving the reverse direction for all full-rank Pauli channels.

For a nonunital channel, first diagonalize the Bloch linear part by input and output unitaries, then average over conjugation by the four Paulis simultaneously at input and output. This preserves the diagonal linear part, removes the translation, and preserves complete shadowing by the same mixture closure. The unital result applies to the averaged channel.

### 2. Compressing the known qutrit example

For a general qubit channel with affine Bloch data $(t,T)$ and normalized Choi state $J_{AB}$, Pauli orthogonality gives
$$
 \operatorname{Tr}J_{AB}^2=\tfrac14(1+|t|^2+\|T\|_F^2),\qquad
 \operatorname{Tr}J_B^2=\tfrac12(1+|t|^2).
$$
Thus $\|T\|_F^2\le1$ suffices for antidegradability by the two-qubit symmetric-extension criterion, including equality.

Let the image plane of $V$ be $S$. It contains a real unit vector $e$, since the complex orthogonality condition defining $S$ gives at most two real homogeneous linear conditions in three variables. Choose a unit vector $v\in S$ orthogonal to $e$. Then both $v$ and $\bar v$ are orthogonal to $e$. Use $(v,e)$ as input basis and write $a=1-x$, $b=x/2$. On traceless matrices $\Lambda_x$ is $X\mapsto aX-bX^{\mathsf T}$. Its outputs on the input $X$ and $Y$ Pauli observables have the off-diagonal form $|w\rangle\langle e|+|e\rangle\langle w|$ with $w=av-b\bar v$ and $w=-i(av+b\bar v)$, respectively. Each has eigenvalues $\|w\|,-\|w\|,0$. On the $Z$ Pauli the output is $a|v\rangle\langle v|-b|\bar v\rangle\langle\bar v|-(a-b)|e\rangle\langle e|$, with trace norm at most $a+b+|a-b|=2\max(a,b)$.

A CPTP map contracts trace norm on Hermitian inputs, by decomposing into positive and negative parts. A qubit Pauli input has compressed output trace norm $2\|T_i\|$ for the corresponding Bloch column $T_i$. The first two squared column bounds sum to $2(a^2+b^2)$ by the parallelogram identity; the third contributes at most $\max(a,b)^2$. For $0\le x\le2/3$, the total is bounded by $3(1-x)^2+x^2/2$, at most one when $x\ge(6-2\sqrt2)/7$. On $[2/3,1]$ the bound is $2(1-x)^2+3x^2/4$, which is convex and at most $3/4$ at its largest endpoint. The bound on $[1/2,1]$ is at most $7/8$, by the two convex quadratics and their endpoint values.

To remove the isometry condition from the antidegradability conclusion, write the encoder Kraus operators as $K_i=V_i\sqrt{M_i}$ by polar decomposition, extending each partial isometry to an isometry $V_i:\mathbb C^2\to\mathbb C^3$. Here $M_i=K_i^\dagger K_i$ and $\sum_iM_i=I$. For each branch, the antidegradable channel $\mathcal R\circ\Lambda_x\circ\operatorname{Ad}_{V_i}$ has a channel extension $\mathcal B_i$ with two equal receiver marginals. This is equivalent to symmetric extendibility of its Choi state. The map
$$
 \rho\longmapsto\sum_i\mathcal B_i(\sqrt{M_i}\rho\sqrt{M_i})
$$
is completely positive and trace preserving by $\sum_i M_i=I$. Both marginals equal the channel with the original encoder. This proves its antidegradability and applies to any source for which all isometric qubit restrictions with the fixed decoder are antidegradable.

Hirche's region $2b\ge a\ge0$, $a+2b\le1$ consists of mixtures of $\mathcal L_{1/2,1/4}$, a half-erasure channel $\mathcal L_{0,1/2}$, and a replacer, with weights $2a,2b-a,1-a-2b$. The first is a qubit restriction of $\Lambda_{1/2}$ and obeys the bound just proved. For the half-erasure term, compression has the linear Bloch part of a qubit channel scaled by $1/2$. Each of its columns has norm at most $1/2$ by trace-norm contraction, giving a squared bound of $3/4$. The replacer contributes zero. Convexity of the squared Frobenius norm gives the uniform bound $7/8$ of Claim 3.

## Verification

I checked (4) directly and verified the dual calculation in exact rational arithmetic at boundary points from both triangle cases. The check below parameterizes rational points on the sphere $\sum_i r_i^2=2$ by lines through $(1,1,0)$. It checks the null-vector identity and the sign of the dual certificate at each retained test point. The algebra above supplies the universal proof.

```python
from fractions import Fraction as F
from itertools import product

h = [(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)]
cases = set()
for d in product(range(-4, 5), repeat=3):
    if d == (0,0,0):
        continue
    t = F(-2 * (d[0] + d[1]), sum(x*x for x in d))
    r = [abs(x+t*u) for x,u in zip((1,1,0),d)]
    lam = [r[1]*r[2], r[0]*r[2], r[0]*r[1]]
    if min(r) == 0 or sum(x*x for x in lam) <= 1 or 1 in r:
        continue
    b = [sum(a*x for a,x in zip(row,r)) for row in h]
    if 0 in b:
        continue
    cases.add(max(r) > 1)
    w = [sum(F(row[i], 4)/z for row,z in zip(h,b)) for i in range(3)]
    D = b[0]*b[1]*b[2]*b[3]
    assert sum(x*y for x,y in zip(r,w)) == 1
    assert [x*y for x,y in zip(r,w)] == [2*x*x*(x*x-1)/D for x in r]
    a = [(x*y)**2 for x,y in zip(r,w)]
    G = [[a[i] if i == j else (a[3-i-j]-a[i]-a[j])/2
          for j in range(3)] for i in range(3)]
    assert all(sum(row) == 0 for row in G)
    assert all(G[i][i]*G[j][j] >= G[i][j]**2 for i in range(3) for j in range(3))
    X = [[G[i][j]/(r[i]*r[j]) for j in range(3)] for i in range(3)]
    c = F(101,100)
    for k in (F(1), c):
        H = [[0 if i == j else k*r[i]*r[j] for j in range(3)] for i in range(3)]
        L = [[H[i][j] + (r[i]**2 if i == j else 0) for j in range(3)] for i in range(3)]
        R = [[H[i][j] - 2*k*k*lam[i]*lam[j] + (2-r[i]**2 if i == j else 0)
              for j in range(3)] for i in range(3)]
        value = sum(X[i][j]*L[j][i] + w[i]*R[i][j]*w[j] for i in range(3) for j in range(3))
        assert value == (1-k)*(2*sum(x*x for x in w) + 2*k*sum(x*y for x,y in zip(lam,w))**2)
        if k == 1:
            assert all(sum(x*y for x,y in zip(row,w)) == 0 for row in R)
        else:
            assert value < 0
assert cases == {False, True}
```

The frozen `Statement` uses the ordinary, regularized unassisted capacity of two `QuantumChannel 2 2` factors and their specified tensor realization. Neither theorem assumes that all zero-capacity channels satisfy shadowing. Neither provides a complete answer to that statement. The proofs here are mathematical and have no corresponding Lean certificate.

## Dead ends

Unitalization loses information about antidegradability. For an explicit example use diagonal $T=(17/20,1/2,1/2)$ and translation along the third axis with squared length $u=51/400$. The two Choi block determinants before the $1/4$ Choi normalization are $171/400-u$ and $51/400-u$, and their diagonal entries are positive, so this defines a channel at both $u=0$ and $u=51/400$. At $u=0$, the symmetric-extension inequality is $89\le\sqrt{171\cdot51}$ after rescaling. At $u=51/400$, the Choi determinant is zero and the unscaled purity difference has positive numerator $89-51$. Thus the translated channel fails antidegradability even though its unitalization passes. The unital result alone cannot decide complete shadowing for this channel.

The latest constructions I checked do not provide two factors of the required dimensions and capacity notion. Parentin et al. and Xiong et al. use a PPT factor with a larger local dimension. Zhu and Wang's Corollary S26 does give positive ordinary quantum capacity from two factors of zero private capacity, with dimensions $4\to4$ and $6\to9$. Shcherbakov treats one-shot zero-error quantum capacity. The December PPT composition result concerns two-way assistance. No tensor-product witness with both factors qubit-to-qubit and zero ordinary capacity was found.

## References

- Earlier attempts [2026-11-28-claude-opus-5-5-zero-capacity-mechanisms-survey.md](2026-11-28-claude-opus-5-5-zero-capacity-mechanisms-survey.md), [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), and the [Choi-rank-three Pauli calculation](../quantum-capacity-two-pauli/2026-12-03-codex-attack-two-pauli.md).
- C. Zhu and X. Wang, “Quantum incapacity from observable shadows,” Definitions S3, Proposition S18 and Corollary S26. [arXiv v3](https://arxiv.org/html/2607.24693v3).
- C. Hirche, “Quantum estimation, channel orders, and private capacity,” Propositions 3.3–3.4 and Example 5.4. [arXiv v1](https://arxiv.org/html/2610.03706v1).
- J. Chen, Z. Ji, D. Kribs, N. Lütkenhaus, and B. Zeng, “Symmetric Extension of Two-Qubit States,” *Phys. Rev. A* 90, 032318, 2014. [Author version](https://arxiv.org/abs/1310.3530). [Antidegradable channel characterization](https://arxiv.org/abs/1712.03399).
- M. B. Ruskai, S. Szarek, and E. Werner, “An analysis of completely-positive trace-preserving maps on $M_2$,” *Linear Algebra Appl.* 347, 159–187, 2002. [Published paper](https://doi.org/10.1016/S0024-3795(01)00547-X).
- G. Smith and J. Yard, “Quantum Communication With Zero-Capacity Channels,” *Science* 321, 1812–1815, 2008. [Author version](https://arxiv.org/abs/0807.4935).
- [Parentin, Bergh, Datta and Wilde](https://arxiv.org/abs/2604.27042), [Xiong et al.](https://arxiv.org/html/2611.09594v1), [Shcherbakov](https://arxiv.org/abs/2611.34040), and [the PPT composition preprint](https://arxiv.org/abs/2612.02372).

I searched “complete observable shadowing unital Pauli antidegradability,” “variance-dominating Pauli antidegradability,” and “qutrit Werner Holevo qubit compression antidegradable.” Hirche's Proposition 3.4 compares two unital qubit output experiments and relates measured discrimination bounds to signed lifts. Here the experiments are a qubit-output Pauli channel and its generally four-dimensional complement. I found no full-rank Pauli result equating complete observable shadowing and antidegradability, or an exclusion of the noisy Werner–Holevo construction under arbitrary qubit-input CPTP encoding and qubit-output CPTP decoding.
