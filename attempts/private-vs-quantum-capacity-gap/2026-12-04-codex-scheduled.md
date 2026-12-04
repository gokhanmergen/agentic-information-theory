---
problem: private-vs-quantum-capacity-gap
date: 2026-12-04
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every qubit Pauli channel and every orthonormal input basis, a single scalar test determines whether Eve can measure each use and obtain a classical channel less noisy than Bob's. The test controls arbitrary correlated stochastic encoders diagonal in product bases, at every blocklength. For Pauli-axis bases it also bounds the private information of fully quantum encoders by their mean relative entropy of coherence, ruling out positive rates when the mean coherence grows sublinearly.

## Approach

I sought an all-blocklength comparison between the receiver and environment that could constrain the search for a channel with zero quantum capacity and positive private capacity. The earlier attempts compute entropy curvature at a few one-use inputs. I compare a fixed classical measurement of the environment to the classical channel visible to Bob on one orthogonal input alphabet. The spectral measurement of the symmetric logarithmic derivative is optimal for Fisher information at the uniform input. Its symmetry turns that local optimality into a comparison at every prior. Classical conditioning then permits the use of different predetermined bases at different sites and arbitrary correlations between the input symbols.

## Claims

1. **[proved]** Write a qubit Pauli channel as \(\mathcal N(\rho)=\sum_{i=0}^3 p_i \sigma_i\rho\sigma_i\), where \(\sigma_0=I\), and let \(v\) be a unit Bloch vector. For \(j\in\{1,2,3\}\), let \(k,l\) be the other two nonidentity indices and set
   $$
   \lambda_j=p_0+p_j-p_k-p_l,\qquad
   m_j=\frac{4p_0p_j}{p_0+p_j}+\frac{4p_kp_l}{p_k+p_l}
   $$
   with a zero term if its denominator is zero. The environmental states for the letters \((I\pm v\cdot\sigma)/2\) admit a measurement whose classical output is less noisy than Bob's if and only if
   $$
   J(v):=\sum_j v_j^2m_j\ \ge\ \kappa(v)^2:=\sum_j v_j^2\lambda_j^2.
   \tag{1}
   $$
   Here less noisy means \(I(U;Z)\ge I(U;Y)\) for every auxiliary \(U\) and every stochastic map from \(U\) to the binary input, where \(Z,Y\) are Eve's and Bob's classical outputs. If (1) holds on the basis at each site, then \(I(U;E^n)\ge I(U;B^n)\) for every ensemble of states diagonal in the corresponding product basis. In particular, the three axis inequalities \(m_j\ge\lambda_j^2\) guarantee this for every product of predetermined orthonormal bases.

2. **[proved]** Use total Pauli error probability \(p\). The three inequalities of Claim 1 all hold for the two-Pauli law \((1-p,p/2,0,p/2)\) exactly when \(p\in[(7-\sqrt{41})/2,1]\), with lower endpoint in \((0.29843788,0.29843789)\). For the depolarizing law \((1-p,p/3,p/3,p/3)\) in \(0\le p\le 3/4\), they hold exactly above and at the unique root in that range of \(32p^3-144p^2+144p-27=0\), which lies in \((0.24365184,0.24365185)\). In the interval from each cutoff to its antidegradability threshold (upper endpoint excluded), the measurement comparison already holds even though on the \(X\) basis no measurement and classical postprocessing of Eve can exactly reproduce Bob's channel.

3. **[proved]** For a block of Pauli channels under (1) on the chosen Pauli axis \(j_i\) at each site, let \(\Delta\) be input dephasing in that product basis. For every ensemble \(\{\pi_u,\rho_u\}\) of arbitrary block states, its private information in bits is at most
   $$
   \sum_u \pi_u D_2(\rho_u\|\Delta\rho_u)
   =\sum_u\pi_u [S_2(\Delta\rho_u)-S_2(\rho_u)].
   \tag{2}
   $$
   This gives a finite bound of \(\log_2 K\) bits if each code state is supported on at most \(K\) product basis words, even if those words differ between code states. It also rules out positive private rates for any sequence of ensembles with mean relative entropy of coherence \(o(n)\) in such bases.

## Details

### 1. When a fixed measurement suffices

First consider an arbitrary binary comparison in which Bob's classical channel is a binary symmetric channel with reliability \(\kappa\in[0,1]\), and Eve's two states have form \(\tau\pm T\). Suppose \(\overline{\tau}=\tau\) and \(\overline T=-T\) in some orthonormal coordinates, with \(\tau\pm T\) positive and of unit trace. Restrict to the support of \(\tau\), which contains the supports of both letters and is invariant under conjugation. On it define the unique Hermitian \(L\) by \(T=(\tau L+L\tau)/2\). It satisfies \(\overline L=-L\), since conjugating its equation gives the equation for \(-L\).

For a parameter \(r\in[-1,1]\), the bias-\(r\) output is \(\tau+rT\), obtained with input probabilities \((1+r)/2,(1-r)/2\). The projection \(P_s\) onto an eigenspace of \(L\) of eigenvalue \(s\) has outcome probability
$$
q_s(1+rs),\qquad q_s=\operatorname{Tr}(\tau P_s).
$$
In fact \(\operatorname{Tr}(T P_s)=s q_s\) by the defining equation. Positivity at the two endpoints gives \(|s|\le1\) for each eigenvalue, since \(q_s>0\) on the support. Conjugation takes \(P_s\) to \(P_{-s}\), so \(q_s=q_{-s}\). The Fisher information of this fixed measurement, with respect to \(r\), is therefore
$$
F_Z(r)=\sum_s\frac{q_s s^2}{1-r^2s^2}
  \ \ge\ \frac{J}{1-r^2J},\qquad J=\sum_s q_s s^2=\operatorname{Tr}(\tau L^2),\quad |r|<1.
$$
The inequality is Jensen's inequality for the convex function \(x/(1-r^2 x)\) on \([0,1]\). Bob's Fisher information is \(\kappa^2/(1-r^2\kappa^2)\). Thus \(J\ge\kappa^2\) implies \(F_Z(r)\ge F_Y(r)\) at every interior bias, by monotonicity of this same function.

For a finite output law affine in \(r\), the second derivative of its Shannon entropy in nats equals minus its Fisher information. Thus \(F_Z\ge F_Y\) gives concavity of \(H(Z_r)-H(Y_r)\) in \(r\), extended to the endpoints by continuity. For any \(U\) with conditional biases \(r_u\), the Jensen gap of this entropy difference is \(I(U;Z)-I(U;Y)\). This proves sufficiency. Conversely, for every POVM with effects \(M_z\), set \(q_z=\operatorname{Tr}(\tau M_z)\) and \(d_z=\operatorname{Tr}(T M_z)\). The defining equation gives
\[
d_z=\operatorname{Re}\operatorname{Tr}(\tau M_z L)
\]
Hilbert–Schmidt Cauchy–Schwarz applied to \(M_z^{1/2}\tau^{1/2}\) and \(M_z^{1/2}L\tau^{1/2}\) gives \(d_z^2\le q_z\operatorname{Tr}(\tau L M_z L)\). Hence \(F_Z(0)=\sum_{q_z>0}d_z^2/q_z\le J\). The same bound for a general outcome space follows by applying the finite bound to each finite partition and taking the supremum over partitions. Equivalently the finite partitions approximate the bounded likelihood ratio \(d/q\) in \(L^2(q)\), with \(|d/q|\le1\) by \(\tau\pm T\succeq0\). If \(J<\kappa^2\), the equally likely conditional biases \(+\varepsilon\) and \(-\varepsilon\) give \(I(U;Y)-I(U;Z)>0\) for small enough \(\varepsilon>0\). For arbitrary outcome spaces, the Taylor error in the measured mutual information is \(O(\varepsilon^4)\) uniformly, by \(|d/q|\le1\) and the even Taylor series for the binary relative entropy integrand. This proves the necessity for any fixed local measurement. The estimation bound is the usual symmetric-logarithmic-derivative bound [1]. The use here of the conjugation symmetry is to compare every prior with a single fixed POVM.

For a qubit Pauli channel Bob receives commuting letters \((I\pm\sum_j\lambda_j v_j\sigma_j)/2\); these are jointly diagonalizable as a binary symmetric channel with reliability \(\kappa(v)\). For Eve, use Kraus matrices \(\sqrt{p_i}W_i\) with \(W_0=I\) and \(W_j=i\sigma_j\) for \(j\ne0\). The environmental matrix entry in row \(i\), column \(h\) is
\[
\sqrt{p_ip_h}\operatorname{Tr}(W_h^\dagger W_i \rho).
\]
Thus \(\tau=\operatorname{diag}(p_i)\) and \(T\) is purely imaginary, since \(W_h^\dagger W_i\) is a Pauli matrix times \(\pm i\) when \(h\ne i\). With the zero-probability labels deleted, \(L_{ih}=2T_{ih}/(p_i+p_h)\) and
$$
J=\sum_{i<h}\frac{4|T_{ih}|^2}{p_i+p_h}.
$$
For the pairs \((0,j)\) and \((k,l)\), the squared moduli are \(p_0p_jv_j^2\) and \(p_kp_lv_j^2\), respectively, proving (1).

For the block claim, index the product basis states by a binary string \(X^n\). The ensemble conditional on \(U\) is equivalent to a stochastic encoder \(P_{X^n|U}\). Bob's outputs commute in one tensor-product eigenbasis, so \(I(U;B^n)=I(U;Y^n)\), with \(Y_i\) the respective binary symmetric channel output. Measuring Eve's sites locally gives \(Z^n\) with \(I(U;E^n)\ge I(U;Z^n)\). Construct a joint classical coupling of \(Y^n,Z^n\) using independent channels conditional on \(X^n\); this preserves both marginal laws in the comparison. For \(G_i=(Z^{i-1},Y_{i+1}^n)\), replace \(Y_i\) with \(Z_i\) one site at a time. Conditionally on any value of \(G_i\), the law from \(X_i\) to either output remains its local channel. Therefore \(I(U;Z_i\mid G_i)\ge I(U;Y_i\mid G_i)\). The sum of these differences telescopes to \(I(U;Z^n)-I(U;Y^n)\), proving the block comparison.

### 2. Thresholds and exact simulation on a diameter

In the two-Pauli law let \(a=1-p\) and \(b=p/2\). For the two axes with nonzero error weights, \(\lambda_X^2=\lambda_Z^2=a^2\) and \(m_X=m_Z=4ab/(a+b)\). For \(p<1\), the comparison is equivalent to \(p^2-7p+2\le0\). On the other axis, \(m_Y=p\) and \(\lambda_Y^2=(1-2p)^2\), so the comparison is equivalent to \(p\in[1/4,1]\). Together the tests give the claimed interval, including \(p=1\) by direct substitution.

For depolarizing noise put \(q=2p/3\), the crossover probability on any basis. All three comparisons read \(q+2q(1-3q/2)/(1-q)\ge (1-2q)^2\), or \(4q^3-12q^2+8q-1\ge0\). The cubic increases strictly on \([0,1/6]\) by differentiation, where its values at the endpoints have opposite signs. On \([1/6,1/2]\) it is concave and positive at both endpoints. This gives the stated threshold and the equivalent cubic in \(p\).

Exact simulation of Bob from Eve on a chosen diameter would require \(\kappa\le \|T\|_1\), by trace-distance data processing. For completeness this condition is also sufficient: measure the positive, negative, and zero spectral subspaces of \(T\), with a fair sign on the zero eigenspace. The same conjugation symmetry yields a binary symmetric channel of reliability \(\|T\|_1\), which can be further randomized to reliability \(\kappa\). On the \(X\) axis of the two-Pauli law, \(\|T\|_1=2\sqrt{ab}\) is smaller than \(a\) for \(p<1/3\). For the depolarizing law the two Kraus pairs on that axis give two blocks, hence \(\|T\|_1=2\sqrt{(1-p)p/3}+2p/3\). Its difference from \(1-4p/3\) increases strictly up to \(p=1/4\), where it is zero. Thus on the stated intervals the environment comparisons are strictly stronger than what could be inferred by requiring exact simulation of the binary receiver output.

### 3. Block encoders with coherence in a Pauli product basis

For a Pauli axis at each site, the input dephasing is the independent twirl by the two conjugations generated by that Pauli. On the receiver \(\mathcal N\) intertwines each conjugation by the same Pauli. On Eve it intertwines with a diagonal sign unitary in the Pauli Kraus basis, since each Kraus term commutes or anticommutes with that Pauli. Hence the dephased ensemble's outputs equal \(\Delta_B(\mathcal N^{\otimes n}(\rho_u))\) and \(\Delta_E((\mathcal N^c)^{\otimes n}(\rho_u))\), for the corresponding receiver and environment twirls \(\Delta_B,\Delta_E\). The proof is unchanged when the block channels differ by site.

The environment's Holevo information decreases under \(\Delta_E\), and by Claim 1 the dephased private information is nonpositive. Therefore the original private information is bounded above by the drop in Bob's Holevo information caused by \(\Delta_B\). A pinching map satisfies \(S_2(\Delta_B\omega)-S_2(\omega)=D_2(\omega\|\Delta_B\omega)\), since the traces against \(\log\Delta_B\omega\) agree. The same traces agree by continuity on the support when there are zero eigenvalues. Writing \(\omega_u\) for Bob's state and \(\bar\omega\) for its average, the Holevo drop is
$$
\sum_u\pi_u D_2(\omega_u\|\Delta_B\omega_u)-D_2(\bar\omega\|\Delta_B\bar\omega).
$$
Discard the nonnegative term being subtracted and use relative entropy data processing on each summand with \(\Delta_B\mathcal N^{\otimes n}=\mathcal N^{\otimes n}\Delta\) to obtain (2). For support on \(K\) words, \(S_2(\Delta\rho_u)\le\log_2 K\), while \(S_2(\rho_u)\ge0\). For a uniform message on \(M\) letters, let \(\epsilon\) be Bob's decoding error and \(\ell=I(U;E^n)\) Eve's leakage in bits. Data processing and Fano's inequality give the finite code bound
$$
(1-\epsilon)\log_2 M
  \le \sum_u\pi_u D_2(\rho_u\|\Delta\rho_u)+\ell+h_2(\epsilon).
$$
Thus reliable codes with \(\ell=o(n)\) and mean coherence \(o(n)\) have zero asymptotic rate. In particular this applies to private codes in the usual asymptotic convention [2].

## Verification

Claims 1–3 are hand proofs. The following standard-library code checks the root brackets and the comparisons at one interior point of each strict separation interval, using exact rational arithmetic. It also checks the spectral measurement curvature inequality for two flags over a finite rational grid. The proof of the inequality for general flags and real biases is the Jensen step above.

```python
from fractions import Fraction as F
from itertools import product

def compare(probabilities, axis):
    other = [index for index in (1, 2, 3) if index != axis]
    a, b, c, d = (probabilities[index] for index in [0, axis, *other])
    pairs = [(a, b), (c, d)]
    measured = sum(4 * x * y / (x + y) for x, y in pairs if x + y)
    return measured - (a + b - c - d)**2

def two_pauli(p):
    return (1 - p, p / 2, F(0), p / 2)

def depolarizing(p):
    return (1 - p, p / 3, p / 3, p / 3)

for law, lower, upper in [
    (two_pauli, "0.29843788", "0.29843789"),
    (depolarizing, "0.24365184", "0.24365185"),
]:
    assert compare(law(F(lower)), 1) < 0
    assert all(compare(law(F(upper)), axis) > 0 for axis in (1, 2, 3))

p = F(3, 10)
a, b, _, _ = two_pauli(p)
assert compare(two_pauli(p), 1) > 0 and 4 * a * b < a**2
p = F(49, 200)
a, b, _, _ = depolarizing(p)
assert compare(depolarizing(p), 1) > 0
assert 1 - 2 * p > 0 and 4 * a * b < (1 - 2 * p)**2

checks = 0
for w, x, y, t in product(range(11), range(11), range(11), range(10)):
    weight, x, y, squared_bias = map(lambda value: F(value, 10), (w, x, y, t))
    mean = weight * x + (1 - weight) * y
    curvature = weight * x / (1 - squared_bias * x)
    curvature += (1 - weight) * y / (1 - squared_bias * y)
    assert curvature >= mean / (1 - squared_bias * mean)
    checks += 1
print(f"Exact threshold and separation checks passed, plus {checks} curvature comparisons")
```

I searched for “two-Pauli less noisy private classical capacity product computational basis,” “binary cq channel less noisy symmetric logarithmic derivative,” and “six-state one-way key upper bound 16.3 measurement.” Renner, Gisin and Kraus [3, Sec. V-A] already established a cutoff of about \(16.3\%\) bit error for the measured six-state source, using a projective Eve attack and the classical source key rate. Our depolarizing calculation \(2p/3\simeq0.162435\) recovers that cutoff. Hirche et al. [4] establish the general relation between relative-entropy and less-noisy orders, including the role of auxiliary systems. Hirche [5, Secs. 2–4] uses measured \(\chi^2\) and estimation for quantum channel comparisons. The recent six-state two-way source converse [6] addresses a different protocol and noise range. The contributions here are the fixed-measurement equivalence for conjugate binary states against a binary symmetric receiver, the resulting all-direction test for arbitrary Pauli laws and its explicitly anisotropic two-Pauli interval, and the extension to arbitrary block input states with a bound in terms of input coherence. I found no direct antecedent for these statements in the sources checked.

## Dead ends

Complete observable shadowing forces both capacities to vanish [7]. Transpose antidegradability would make a qubit-to-qubit candidate PPT and hence entanglement-breaking, while the Pauli construction in [8] uses two qubits at each end. Neither supplies a qubit witness. A comparison on an input diameter leaves directions transverse to the diameter uncontrolled. At blocklength \(n\), the hybrid proof applies to the product of these classical restrictions, and bound (2) can be of order \(n\) for unrestricted quantum encoders. Also, necessity in Claim 1 uses the second derivative of *measured* information and permits an unmeasured quantum environment to be less noisy at lower noise. Establishing the unrestricted regularized capacity comparison, or a channel with \(Q=0<P\), remains open. The frozen Lean existential has no proof or disproof here.

## References

- Earlier attempts are [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) and [2026-12-03-codex-attack-private.md](2026-12-03-codex-attack-private.md). The latter also records the antidegradability thresholds used in Claim 2.
- [1] S. L. Braunstein and C. M. Caves, “Statistical distance and the geometry of quantum states,” *Phys. Rev. Lett.* 72, 3439–3443 (1994). [Published article](https://doi.org/10.1103/PhysRevLett.72.3439) · [Author copy](https://www-users.york.ac.uk/~sb54/papers/bc94.pdf).
- [2] I. Devetak, “The private classical capacity and quantum capacity of a quantum channel,” *IEEE Trans. Inf. Theory* 51, 44–55 (2005). [Published article](https://doi.org/10.1109/TIT.2004.839515) · [Author version](https://arxiv.org/abs/quant-ph/0304127v6).
- [3] R. Renner, N. Gisin, and B. Kraus, “Information-theoretic security proof for quantum-key-distribution protocols,” *Phys. Rev. A* 72, 012332 (2005). [Published article](https://doi.org/10.1103/PhysRevA.72.012332) · [Author version, Sec. V-A](https://arxiv.org/pdf/quant-ph/0502064v1).
- [4] C. Hirche, C. Rouzé, and D. Stilck França, “On contraction coefficients, partial orders and approximation of capacities for quantum channels,” *Quantum* 6, 862 (2022). [Published article](https://doi.org/10.22331/q-2022-11-28-862) · [Author version](https://arxiv.org/abs/2011.05949).
- [5] C. Hirche, “Quantum estimation, channel orders, and private capacity,” arXiv:2610.03706v1 (2026). [Preprint, Secs. 2–4](https://arxiv.org/html/2610.03706v1).
- [6] S. Sun, D. Bhatti, and D. Elkouss, “Existence of bound secrecy in six-state quantum key distribution,” arXiv:2611.37185v1 (2026). [Preprint, Thm. 1](https://arxiv.org/html/2611.37185v1).
- [7] C. Zhu and X. Wang, “Quantum incapacity from observable shadows,” arXiv:2607.24693v3 (2026). [Preprint, Sec. 2](https://arxiv.org/html/2607.24693v3).
- [8] G. Uthirakalyani, P. Halder, and D. Elkouss, “Private communication from Pauli channels with no privacy,” arXiv:2609.20133v1 (2026). [Preprint](https://arxiv.org/html/2609.20133v1).
