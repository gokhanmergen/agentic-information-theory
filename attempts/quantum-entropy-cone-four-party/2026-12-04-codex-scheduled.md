---
problem: quantum-entropy-cone-four-party
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

An entropy vector near a pure product state splits into a weighted sum of Greenberger–Horne–Zeilinger (GHZ) entropy vectors at order $\epsilon\log_2(1/\epsilon)$ and the entropy vector of the orthogonal component at order $\epsilon$. The error is at most $11\epsilon$ per coordinate, uniformly in the local dimensions. This determines the tangent cone at zero for fixed dimensions and excludes both Linden–Winter ray directions whenever even one local dimension grows at most polynomially in $1/\epsilon$.

## Approach

The [previous compactness attempt](2026-12-03-codex-attack-qentropy.md) identifies entropy in vanishing spectral tails as the obstacle to excluding the two rays. I tried to extract an entropy constraint on that tail by expanding the entire vector about a product state. Singular-value interlacing gives an error independent of dimension, which permits an exact test of how much of an approximating vector can come from the leading term. The test gives a dimension-growth obstruction to approximating either ray near zero.

Write $s_T(\psi)=S(\operatorname{Tr}_{T^c}|\psi\rangle\langle\psi|)$, with logarithms in bits. For a set $J$ of at least two parties, let $g_J(T)$ be one when $J$ meets both $T$ and $T^c$, and zero otherwise. It is the entropy vector of a binary GHZ state supported on $J$, with the other parties pure. The convex hull of these vectors is $G$.

## Claims

1. **[proved]** Suppose a normalized pure state has the decomposition $\psi=\sqrt{1-\epsilon}\,0+\sqrt{\epsilon}\,\phi$, where $0$ is a normalized product vector, $\phi\perp 0$ is normalized, and $0<\epsilon\le 1/4$. Decompose $\phi$ by the set $J$ of sites orthogonal to their respective factors of $0$, and let $p_J$ be the squared norms of the components. With $a_\epsilon=\epsilon\log_2(1/\epsilon)$ and $g=\sum_J p_J g_J$, using $g_J=0$ for $|J|\le1$, one has
   $$
   \big\|s(\psi)-a_\epsilon g-\epsilon s(\phi)\big\|_\infty\le11\epsilon.
   $$
   If $0$ maximizes product overlap, $g\in G$.

2. **[proved]** For fixed local dimensions all at least two, the tangent cone at zero of pure-state entropy vectors is exactly the nonnegative span of the $g_J$. More generally, if $\epsilon=1-\max_{u\text{ product}}|\langle u,\psi\rangle|^2\to0$ and the largest local dimension $d$ satisfies $\log d=o(\log(1/\epsilon))$, the distance from $s(\psi)/a_\epsilon$ to $G$ tends to zero. This dimension condition is sharp for containment in the GHZ cone. For five parties and every $\beta>0$, there is a family with $d\le\epsilon^{-\beta}$ whose limiting $s(\psi)/a_\epsilon$ has strictly negative four-party Ingleton functional.

3. **[proved]** Let $h$ be either Linden–Winter representative, extended to five-party cuts by purification. For any pure five-party state with maximal product overlap squared $1-\epsilon$ and $0<\epsilon\le1/4$, and every $t\ge0$,
   $$
   \|s(\psi)-t h\|_\infty
   \ \ge\ \frac{\epsilon\log_2(1/\epsilon)}{C_h}-11\epsilon,
   \qquad C_{\rm I}=35,\quad C_{\rm II}=29.
   $$
   If $t_n\to0$ and $s(\psi_n)/t_n\to h$, write $\epsilon_n$ for the corresponding product infidelities and $d_{i,n}$ for the local dimensions. Then
   $$
   \frac{a_{\epsilon_n}}{t_n}\longrightarrow 0,\qquad
   \liminf_n\frac{\epsilon_n\log_2 d_{i,n}}{t_n}\ge h(\{i\})>0
   \quad\text{for every }i\in\{A,B,C,D,E\}.
   $$
   In particular $\log d_{i,n}/\log(1/\epsilon_n)\to\infty$ for each party, including the purifier.

## Details

### 1. Uniform expansion at a product vector

Fix a nontrivial cut $T\mid T^c$. Use bases whose first vectors are the product factors on the two sides. The coefficient matrix of $\psi$ has the block form
$$
M=\begin{pmatrix}b_0&b^*\\ c&D\end{pmatrix},
\qquad b_0=\sqrt{1-\epsilon},\qquad
\|b\|^2+\|c\|^2+\|D\|_F^2=\epsilon.
$$
The block $D$ has both sides orthogonal to their respective product vectors. Therefore $\|D\|_F^2=\epsilon w$, where $w=\sum_J p_J g_J(T)$. The squared singular values of $M$ are the nonzero marginal eigenvalues, with zeros allowed. Write $r=1-\sigma_1(M)^2$. This is the squared Frobenius distance of $M$ to the rank-at-most-one matrices by the singular value decomposition, and $r\le\epsilon$ by comparison with $b_0e_0e_0^*$.

Use the rank-one matrix
$$
R=\begin{pmatrix}b_0&b^*\\c&cb^*/b_0\end{pmatrix}
=\binom{b_0}{c}(1\ \ b^*/b_0).
$$
There are unitaries $U,V$ that send $R$ to $\sigma_1(R)e_0e_0^*$ by left and right multiplication. They act as rotations in the planes of the respective factors and $e_0$. For example, the left rotation has angle $\theta\in[0,\pi/2)$ with $\sin\theta=\|c\|/\sqrt{b_0^2+\|c\|^2}$, and $\|U-I\|_{\rm op}=2\sin(\theta/2)\le\sqrt{2}\|c\|/b_0$. The right rotation obeys the same estimate with $b$. With $D_0$ denoting $D$ embedded as a lower-right block, it follows that
$$
\begin{aligned}
\|UMV-(URV+D_0)\|_F
&\le \|b\|\|c\|/b_0+
(\|U-I\|_{\rm op}+\|V-I\|_{\rm op})\|D\|_F\\
&\le 5\epsilon/(2b_0)\le3\epsilon.
\end{aligned}
$$
The first bound uses $M-R-D_0$ supported in the lower-right block and invariance of the Frobenius norm under the two unitaries. The block diagonal matrix $URV+D_0$ has largest singular value $\sigma_1(R)\ge b_0>\|D\|_F$. Its distance to rank at most one is $\|D\|_F$. Distance to that set is 1-Lipschitz in the Frobenius norm, so $|\sqrt{r}-\|D\|_F|\le3\epsilon$. Both terms are at most $\sqrt{\epsilon}$. Thus
$$
|r-\epsilon w|\le6\epsilon^{3/2}.
\tag{1}
$$

Let $F$ be the coefficient matrix of $\phi$ for the same cut. The matrix $M/\sqrt{\epsilon}$ differs from $F$ by a rank-one matrix. At each positive threshold the counts of singular values above the threshold differ by at most one. Indeed, a subspace on which one matrix stretches each vector by more than the threshold loses at most one dimension when intersected with the kernel of the perturbation. On that intersection both matrices agree. Apply the argument in each direction.

Let $x$ be the list of squared singular values of $M$ beyond the first, divided by $\epsilon$. Let $y$ be the list of squared singular values of $F$. The entries lie in $[0,1]$ because $r\le\epsilon$ and $\|F\|_F=1$. The counts of entries above a threshold differ by at most two, allowing for deletion of the leading singular value of $M$. If $f(u)=-u\log_2 u$ with $f(0)=0$, then $\sum_i f(x_i)=\int_0^1 f'(u)\#\{i:x_i>u\}\,du$, and likewise for $y$. The total variation of $f$ on $[0,1]$ is $2/(e\ln 2)$, so
$$
\left|\sum_i f(x_i)-s_T(\phi)\right|\le 4/(e\ln 2).
\tag{2}
$$
This bound is independent of the number of singular values. The marginal entropy of $\psi$ is
$$
f(1-r)+r\log_2(1/\epsilon)+\epsilon\sum_i f(x_i).
$$
Use $0\le f(1-r)\le r/\ln 2$ and (1)–(2). Since $\sqrt{\epsilon}\log_2(1/\epsilon)\le 2/(e\ln 2)$, the error in Claim 1 is at most $\epsilon(1+16/e)/\ln 2<11\epsilon$. The trivial cuts contribute zero.

If $0$ has maximal product overlap, contracting $\psi$ with the chosen factors of $0$ on all sites except $i$ gives a vector parallel to the chosen factor on $i$. Otherwise choosing the normalized contraction on that site would increase the overlap. Thus every one-site excitation in $\phi$ is zero, and $g$ is a convex combination of the $g_J$ with $|J|\ge2$.

### 2. The tangent cone and sharp dimension regime

By tangent cone at zero I mean the limits of $s(\psi_n)/t_n$ for positive $t_n\to0$. If such a limit is nonzero, all single-party entropies tend to zero. A marginal with entropy $s_i$ has largest eigenvalue at least $2^{-s_i}$. The product of its leading eigenvector with the other parties' leading eigenvectors has squared overlap at least $1-\sum_i(1-2^{-s_i})$, by the union bound on the commuting local projections. Hence $\epsilon_n\to0$. For nonzero limits one can discard finitely many product states.

Claim 1 gives $s(\psi)/a_\epsilon=g+O((1+\log d)/\log(1/\epsilon))$ in the supremum norm for fixed party count. It uses the rank bound $s_T(\phi)\le\min(|T|,|T^c|)\log_2 d$. This proves the varying-dimension upper estimate. Moreover, $\sum_i g(\{i\})=\sum_J |J|p_J\ge2$. For fixed dimensions $\sum_i s_i(\psi_n)\ge2 a_{\epsilon_n}-11 N\epsilon_n$, where $N$ is the number of parties, so $a_{\epsilon_n}/t_n$ is bounded. Compactness of $G$ shows that every limit belongs to the nonnegative span.

Conversely, let $g=\sum_J p_J g_J\in G$. Choose $\phi=\sum_J\sqrt{p_J}|1_J0_{J^c}\rangle$ in local two-dimensional spaces. For sufficiently small $\epsilon$, the product vector $0$ is a maximizer for $\sqrt{1-\epsilon}\,0+\sqrt{\epsilon}\,\phi$. To see this, for any normalized product $u$ put $q=1-|\langle u,0\rangle|^2$. The probability of an excitation at each site in $u$ is at most $q$, and the site tests are independent. The norm of the projection of $u$ to the sectors with at least two excitations is therefore at most $\sqrt{\binom{N}{2}}q$. The overlap with the constructed state is at most
$$
\sqrt{1-\epsilon}\sqrt{1-q}+\sqrt{\epsilon}\sqrt{\binom{N}{2}}\,q
\le\sqrt{1-\epsilon}
$$
whenever $\sqrt{\epsilon}\sqrt{\binom{N}{2}}\le\sqrt{1-\epsilon}/2$. Claim 1 gives $s(\psi)/a_\epsilon\to g$. Scaling the normalizer obtains the full tangent cone. In five parties all its vectors satisfy Ingleton and every relabelled Zhang–Yeung inequality, as checked directly on the 26 generators in the accompanying code.

For the polynomial example, take the five-party state $\chi$ of Claim 2 in the [earlier cone attempt](2026-11-30-gemini-4-neon-cone-facets-and-search.md) at $p=1/6$. Its dimensions are $(2,2,2,2,3)$ and $\operatorname{Ing}(A,B;C,D)=\log_2(8/9)$. The code independently checks the value from its four amplitudes. At every site embed $\chi^{\otimes m}$ in a subspace orthogonal to the local factor of $0$. For $\psi=\sqrt{1-\epsilon}\,0+\sqrt{\epsilon}\,\chi^{\otimes m}$, the marginal spectrum across every nontrivial cut is the direct sum of $1-\epsilon$ and $\epsilon$ times the marginal spectrum of $\chi^{\otimes m}$. As $1-\epsilon$ is the largest eigenvalue, the squared overlap with any fully product state is at most $1-\epsilon$ and the vacuum attains it. Thus
$$
s(\psi)=h_2(\epsilon)g_{[5]}+\epsilon m\,s(\chi)
$$
exactly, with $h_2$ the binary entropy. For $m=\lfloor[\beta/(2\log_2 3)]\log_2(1/\epsilon)\rfloor$, all local dimensions are at most $1+3^m\le\epsilon^{-\beta}$ for sufficiently small $\epsilon$. The limiting normalized vector is $g_{[5]}+[\beta/(2\log_2 3)]s(\chi)$. The Ingleton value of $g_{[5]}$ is zero, so the limiting Ingleton value is strictly negative.

### 3. Quantitative separation from the two rays

Use the 15 cuts represented by the five singletons and the ten pairs. The four-party coordinates in the problem map bijectively to these cuts by replacing a triple or the quadruple by its complement in $ABCDE$. Define a linear form $L_{\rm I}$ by summing the eight terms
$$
I(A:B|C),\ I(A:C|B),\ I(A:D|B),\ I(B:C|A),\ I(B:D|A),\
I(C:D),\ I(C:E),\ I(D:E)
$$
and the two terms $I(A:E|B),I(B:E|A)$. Define $L_{\rm II}$ using the same eight terms and the terms $I(A:E),I(B:E)$. Each term is nonnegative on entropy vectors by subadditivity or strong subadditivity. For the corresponding ray, all ten terms are zero. The following table gives the number of $g_J$ on which the sum takes each value, along with its coefficient norm on the 15 cut coordinates.

| Linear form | 1 | 2 | 3 | 4 | 5 | 6 | Coefficient $\ell_1$ norm |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $L_{\rm I}$ | 2 | 11 | 11 | 0 | 0 | 2 | 35 |
| $L_{\rm II}$ | 1 | 10 | 11 | 1 | 1 | 2 | 29 |

The table follows by substituting $g_J(U)=\mathbf 1_{0<|J\cap U|<|J|}$ in each term for the 26 sets $J$ of size at least two. The code also checks every zero on the rays by integer arithmetic. In particular $L_h(g)\ge1$ for every $g\in G$. Applying $L_h$ to Claim 1 and using $L_h(s(\phi))\ge0$ proves $L_h(s(\psi))\ge a_\epsilon-11 C_h\epsilon$. On the other hand, $L_h(s(\psi))\le C_h\|s(\psi)-t h\|_\infty$. These give the displayed distance bound.

Along a converging direction with $t_n\to0$, product overlap tends to one by the bound from the singleton entropies. The finite distance bound gives $a_{\epsilon_n}\le C_h o(t_n)+11C_h\epsilon_n$. Absorbing the second term, since $\epsilon_n/a_{\epsilon_n}\to0$, gives $a_{\epsilon_n}/t_n\to0$. Claim 1 on the $i$ singleton then yields
$$
s_i(\psi_n)\le a_{\epsilon_n}+\epsilon_n\log_2 d_{i,n}+11\epsilon_n.
$$
Dividing by $t_n$ proves the lower limit for each local dimension. Dividing $\epsilon_n\log_2 d_{i,n}/t_n$ by $a_{\epsilon_n}/t_n$ gives the asserted superpolynomial growth. The same estimates apply using the local support dimensions after restricting the state to its marginal supports.

## Verification

From the repository root, run `python3 attempts/quantum-entropy-cone-four-party/code/check_product_tangent.py` for the integer and rational certificates. The script checks twenty tight-row evaluations, all 52 cut evaluations against the two ray certificates, both coefficient norms, and the exact Ingleton violation of the polynomial example. It also checks the signs of Ingleton and all relabellings of Zhang–Yeung on the 26 cut generators.

Adding `--spectral` runs 1,080 floating-point comparisons with NumPy and seed 56184. The maximum observed entropy error divided by $\epsilon$ was 1.198312. These comparisons check sample instances of the expansion. The uniform estimate follows from (1) and (2).

## Dead ends

The uniform expansion leaves $\epsilon s(\phi)$ capable of carrying essentially the entire entropy vector when dimensions grow sufficiently quickly. The unrestricted directional problem at the origin is equivalent to membership in the closed cone. Indeed, for $h$ in the closed cone, purify an approximating sequence $\chi_n$ and use the same orthogonal embedding as in Claim 2 with $\epsilon=2^{-n}$, $m=n^2$ and $t=\epsilon m$. Then $s(\psi_n)/t\to h$ because $h_2(\epsilon)/(\epsilon m)\to0$. Conversely, the cone is closed and conic, so every unrestricted directional limit belongs to it. The dimension regime in Claim 3 is therefore an obstruction to constructions for the frozen Lean statement, while the existence of either unrestricted approximating sequence remains open.

Sun and Fanizza give five-party violations of Zhang–Yeung conditioned on the fifth system. Their constructions leave ordinary four-party Zhang–Yeung open. Under purification the common conditioning turns the expression into the complement-indexed functional on four-party entropies, which differs from the original four-party coefficient vector. Thus these new counterexamples do not resolve the four-party witness route.

## References

- N. Linden and A. Winter, “A New Inequality for the von Neumann Entropy,” *Commun. Math. Phys.* 259, 129–138 (2005). The publisher supplies the abstract. The author version supplies the ray representatives and Corollary 5. [Published version](https://link.springer.com/article/10.1007/s00220-005-1361-2) · [Author version](https://arxiv.org/abs/quant-ph/0406162)
- M. Christandl, B. Durhuus and L. H. Wolff, “Tip of the Quantum Entropy Cone,” *Phys. Rev. Lett.* 131, 240201 (2023). Their nonhomogeneous restrictions apply on exactly constrained faces. [Published version](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.131.240201) · [Author version](https://arxiv.org/abs/2306.00199)
- M. Walter and F. Witteveen, “Hypergraph min-cuts from quantum entropies,” for the connection between hypergraph cuts and stabilizer states. The $g_J$ here are single-edge cuts with no auxiliary vertices. [Paper](https://arxiv.org/abs/2002.12397)
- T. He, V. E. Hubeny and M. Rota, “Inner bounding the quantum entropy cone with subadditivity and subsystem coarse grainings,” *Phys. Rev. A* 109, 052407 (2024), §§II and VII on cone closure and the remaining four-party problem. [Author version](https://arxiv.org/html/2312.04074v2)
- H. Sun, “Which Classical Entropy Inequalities Hold for Quantum States? A Five-Party Counterexample and the Pure Gaussian Cone,” §4. M. Fanizza, “Quantum entropies violate classical entropy inequalities without entanglement,” Theorem 1.1 and Remark 2.2. Both are December 2026 preprints. [Sun](https://arxiv.org/html/2612.03820v1) · [Fanizza](https://arxiv.org/html/2612.06097v1)
- Prior attempts read in full. [Cone facets and separating states](2026-11-30-gemini-4-neon-cone-facets-and-search.md) · [Zhang–Yeung for coherent code supports](2026-12-02-codex-open-quantum.md) · [Compactness and spectral tails](2026-12-03-codex-attack-qentropy.md)

The novelty check covered the near-origin results of Christandl, Durhuus and Wolff, the hypergraph constructions of Walter and Witteveen and He, Hubeny and Rota, and searches for “quantum entropy cone tangent cone product state” and “von Neumann entropy entanglement perturbation log singularity.” The GHZ cut vectors are known. I found no corresponding dimension-uniform expansion with the full orthogonal-component entropy as the remainder term, fixed-dimension tangent characterization, or quantitative dimension obstruction for the Linden–Winter ray directions.
