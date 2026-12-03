---
problem: quantum-reverse-shannon-non-catalytic
date: 2026-12-03
attempter: codex-wave-quantum-simulation
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

For any list of qubit Pauli channels with largest Pauli probabilities \(f_i\),
the minimum number of Bell pairs for exact, noncatalytic LOCC simulation is
\(\lceil\sum_i\log_2\max(1,2f_i)\rceil\). The formula holds both for joint
parallel inputs and for adaptive sequential tests. It follows from a
finite-field decomposition that also gives exact costs for phase channels
and isotropic depolarizing channels in prime-power dimensions. The results
concern zero-error simulation. The frozen statement concerns the asymptotic
cost with vanishing error.

## Approach

I first checked whether the sources proving the vanishing-error equality
could yield an unconditional kernel proof through the existing Choi bridge.
The two hypotheses on that bridge remain open as Lean obligations, as
described below. For the zero-error problem I instead used the known
identification of exact state formation with Schmidt number, then sought
a matching construction for teleportation-covariant channels.

Yue and Chitambar's Eq. (18) supplies the qubit dephasing rank lower bound.
Their Theorems 1–2 compute the first rank threshold and give an asymptotic
interval that collapses at \(c=2^{1/n}-1\). The construction here attains
the lower rate for every coherence parameter \(c\), with an exact Bell-pair
count at every blocklength and for different channel parameters in each
slot. I checked their paper, Fang's and Dong et al.'s recent qubit state and channel
papers, and searched for regularized zero-error coherence cost of qubit
dephasing, exact LOCC cost for tensor powers of Bell-diagonal states, and
exact Bell-pair simulation of Pauli channels. These sources and searches
did not yield the all-blocklength LOCC formula below. The exact one-use
protocol in Fang's Theorem 1 optimizes the entropy of a shared pure
resource, which is a different constraint from provisioning a fixed
number of Bell pairs.

## Claims

1. **[proved]** Let \(q\) be a prime power and
   \(N_i=c_i\operatorname{id}+(1-c_i)\Delta\) with \(0\le c_i\le1\), where
   \(\Delta\) dephases in a fixed \(q\)-dimensional basis. Set
   \(f_i=c_i+(1-c_i)/q\). The optimal number of initially shared
   \(q\)-dimensional maximally entangled pairs for exact LOCC simulation
   is \(\lceil \sum_i\log_q(qf_i)\rceil\), in both the parallel and
   adaptive sequential settings.
2. **[proved]** For arbitrary qubit Pauli channels the optimal number of
   Bell pairs for exact LOCC simulation is
   \(\lceil \sum_i\log_2\max(1,2f_i)\rceil\), where \(f_i\) is the
   largest Pauli probability of the \(i\)-th channel. For isotropic
   depolarizing channels in prime-power dimension \(q\), the optimal
   number of \(q\)-dimensional pairs is
   \(\lceil \sum_i\log_q\max(1,qf_i)\rceil\), where \(f_i\) is the
   isotropic Choi state's overlap with the standard maximally entangled
   vector. Both assertions hold in the parallel and adaptive sequential
   settings. For repeated qubit Pauli channels the regularized exact rate
   is \(\log_2\max(1,2f)\) even with arbitrary maximally entangled
   resource dimension and cost measured by its base-two logarithm.
3. **[proved]** For two qubit phase channels of coherence parameters
   \(c_1,c_2\in[0,1]\), suppose the single shared maximally entangled
   resource may have arbitrary integer Schmidt rank \(K\). The minimal
   \(K\) is \(1\) if both parameters are zero, \(2\) if
   \(1<(1+c_1)(1+c_2)\le2\), \(3\) if \((1+c_1)(1+c_2)>2\) and
   \(c_1^2+c_2^2\le1\), and \(4\) otherwise. In particular, on the
   continuum of pairs with \(c_1=c_2>\sqrt{1/2}\) and
   \(c_1\le\sqrt3-1\), the overlap bound rounded up to an integer gives
   \(3\), whereas the optimum is \(4\).

## Details

### 1. Finite-field construction

Let \(V=\mathbb F_q^n\). Independently activate coordinate \(i\) with
probability \(\theta_i\), obtaining a subset \(S\subseteq[n]\). Conditional
on \(S\), choose an element uniformly from the coordinate subspace \(V_S\).
Write \(p\) for the resulting distribution. For an integer \(0\le h\le n\),
the following implication drives the construction:
\[
p(0)=\mathbb E[q^{-|S|}]\le q^{-h}
\quad\Longrightarrow\quad
p\text{ is a mixture of uniforms on linear subspaces of dimension }\ge h.
\]

First, the laws of \(S\) conditioned on any two attainable sizes \(r<s\)
have a coupling with \(S_r\subseteq S_s\). Remove coordinates whose
activation is deterministic, reinserting all always-active coordinates
after coupling the remainder. On the remaining coordinates, the law
conditioned on a size is proportional to \(\prod_{i\in S}w_i\), with
\(w_i=\theta_i/(1-\theta_i)>0\). Use induction on the number of coordinates
and consider consecutive sizes \(r,r+1\). The inclusion probability of
the last coordinate at size \(r\) is
\[
b_r=\frac{w_n e_{r-1}}{e_r+w_n e_{r-1}},
\]
where \(e_j\) is the elementary symmetric polynomial of degree \(j\) in
the other weights, with \(e_0=1\) and out-of-range \(e_j=0\).
Newton's inequalities give \(e_r^2\ge e_{r-1}e_{r+1}\), so \(b_r\)
is nondecreasing, including the endpoint values \(0\) and \(1\).
Couple the two indicators using the same uniform random variable.
If they agree, the two remaining sets have consecutive sizes and the
induction applies. If they disagree, the smaller layer excluded the last
coordinate and the larger layer included it. The two remaining sets then
have the same size and can use a common sample. Within each case each
remaining-set marginal is the weighted law specified by its own size and
indicator. This proves the coupling. Composing its transition kernels
handles nonconsecutive sizes.

Now write \(p_r=\Pr(|S|=r)\), \(d_r=q^{-r}-q^{-h}\). The assumption
is \(\sum_r p_r d_r\le0\). Allocate each \(p_r d_r\) with \(r<h\)
among indices \(s>h\), whose capacities are \(-p_s d_s\). Such an
allocation exists because the sum of the capacities is at least the
sum of the demands. A portion \(x\) allocated to \((r,s)\) uses
masses \(x/d_r\) and \(x/(-d_s)\) from the respective layers.
Within this portion couple \(S_r\subseteq S_s\) as above. For each
realization, the normalized weighted mixture of the two uniforms on
\(V_{S_r}\) and \(V_{S_s}\) has mass \(q^{-h}\) at every point of
\(V_{S_r}\) and vanishes outside \(V_{S_s}\). Replace it by the uniform
mixture over all dimension-\(h\) subspaces between these two subspaces,
with uniform sampling inside each intermediate subspace. This new
distribution has the same mass on \(V_{S_r}\), vanishes outside
\(V_{S_s}\), and is constant on \(V_{S_s}\setminus V_{S_r}\) by the
transitive action of the linear automorphisms of \(V_{S_s}\) preserving
\(V_{S_r}\). Hence the new mass there is fixed by normalization
and agrees with the old distribution. All remaining layers already have
dimension at least \(h\). This proves the implication.

For the phase-channel product put \(\theta_i=1-c_i\). Choose a
nontrivial additive character \(\chi\) of \(\mathbb F_q\), and write
\(\langle a,z\rangle=\sum_i a_i z_i\). Then the \(i\)-th coordinate
of a sample \(a\) from \(p\) equals zero with probability
\(f_i=c_i+(1-c_i)/q\), and
\[
\mathbb E_p\,\chi(\langle a,x-y\rangle)=
\prod_i \big[c_i+(1-c_i)\mathbf 1_{x_i=y_i}\big].
\]
The normalized Choi state of the channel product has the right-hand
side divided by \(q^n\) as its matrix entry between
\(|x,x\rangle\) and \(|y,y\rangle\), and is supported on their span.
Set \(m=\lceil\sum_i\log_q(qf_i)\rceil\), \(h=n-m\).
As \(p(0)=\prod_i f_i\le q^{-h}\), the implication yields the subspace
mixture. The Fourier transform of the uniform on a \(k\)-dimensional
linear subspace \(W\) is \(\mathbf 1_{x-y\in W^\perp}\).
Indeed if the field-linear functional on \(W\) is nonzero its image is
all of \(\mathbb F_q\), over which \(\chi\) averages to zero.
The corresponding Choi state is the equally weighted mixture of the
\(q^k\) pure states
\[
\frac{1}{q^{(n-k)/2}}\sum_{x\in C}|x,x\rangle,
\qquad C\text{ a coset of }W^\perp .
\]
These are maximally entangled of Schmidt rank \(q^{n-k}\le q^m\).
Shared classical randomness samples a subspace and coset. Local
relabelling of \(n-k\) shared pairs then prepares the term. The averaged
state is the exact product Choi resource.

Each phase channel is a mixture of Weyl phase operators. Teleportation
using its Choi state applies that mixture to the input, and thus realizes
the channel also on entangled inputs. The prepared resource is the product
state on the slots, so consuming the next slot by teleportation upon
receipt of its input realizes the correct adaptive process. For the lower
bound, supplying one locally prepared maximally entangled input to each
use forces the protocol to produce the same product Choi state across
the laboratories. A pure state of Schmidt rank at most \(K\) has overlap
with a fixed maximally entangled projector of local dimension \(D\) at most
\(K/D\), by the bound \((\sum_j s_j)^2\le K\sum_j s_j^2=K\) on its
Schmidt coefficients and the bound of the matrix trace by the trace norm.
This extends to ensembles of such states. An LOCC protocol from the
rank-\(K\) maximally entangled resource stays within that convex set,
since each local Kraus branch has at most the initial Schmidt rank.
The set is compact in finite dimensions, so the conclusion also holds
for limits of such protocols. With \(D=q^n\), the overlap of the product
Choi state is \(\prod_i f_i\), so \(K\ge\prod_i(qf_i)\). Integer
rounding for \(K=q^m\) yields the matching lower bound.

### 2. Pauli and isotropic extension

The normalized Choi state of a qubit Pauli channel is Bell diagonal.
An output Pauli can move its largest Bell weight \(f_i\) onto the
standard maximally entangled projector. If \(f_i\ge1/2\), start from
the phase Choi state with this \(f_i\), namely the mixture of the
standard and \(Z\)-shifted Bell states with weights \(f_i,1-f_i\).
Each local conjugation \(\bar U\otimes U\) fixes the standard state,
and it can send the \(Z\)-shifted state to the \(X\)-, \(Y\)-, or
\(Z\)-shifted state by choosing \(U\) that sends \(Z\) to the
corresponding Pauli. Randomizing with the target conditional error
weights gives the desired Choi state. If \(f_i\le1/2\), its probability
vector lies in the polytope \(\{p:0\le p_j\le1/2,\sum_jp_j=1\}\).
The vertices have two entries \(1/2\) and two zero entries, since two
interior coordinates could be perturbed with opposite signs and a
single interior coordinate is incompatible with the sum constraint.
Each vertex is locally equivalent to the Choi state of complete
dephasing and can be prepared for free. Teleportation by these Choi
states applies the corresponding Pauli channels. The overlap converse
uses the entangled slots alone, so the separable slots contribute zero.

For isotropic Choi states replace the qubit bilateral conjugation by
the isotropic twirl \(U\mapsto\bar U\otimes U\). It preserves the
overlap \(f_i\) with the standard maximally entangled vector, and maps
the input to the state with eigenvalue \(f_i\) there and a common
eigenvalue \((1-f_i)/(q^2-1)\) on its orthogonal complement. This
follows from the decomposition of conjugation on matrices into the
scalar and irreducible traceless subspaces. The twirled state belongs
to the convex hull of the compact unitary orbit in a finite-dimensional
real space, so it can be prepared by a finite ensemble of local
unitaries. For \(f_i\ge1/q\), take as input the phase Choi state from
Claim 1 with \(c_i=(q f_i-1)/(q-1)\). For \(f_i\le1/q\), use a
product-state input \(a\otimes b\) with
\(|\langle\bar a,b\rangle|^2=q f_i\). These states are diagonal in
the generalized Weyl Bell basis, so teleportation realizes their
channels just as for qubit Paulis. The lower bound again uses only
the slots with positive contribution. For repeated qubit Pauli
channels the general-rank lower bound and the Bell-pair construction
differ by less than one ebit per whole block, establishing the
claimed regularized rate.

For comparison with the frozen objective, let \(c=2f-1\) for
\(1/2<f<1\). The exact rate \(\log_2(1+c)\) is the Rényi entropy of
order \(1/2\) of the Schmidt probabilities
\((\lambda,1-\lambda)\), \(\lambda=(1+\sqrt{1-c^2})/2\).
Fang's vanishing-error rate is the Shannon entropy of these
probabilities by the Choi formula and Wootters' concurrence formula.
The strict Rényi entropy inequality gives a strict exact-cost gap on
this interval.

### 3. Two-use arbitrary-rank threshold

The product Choi state for two qubit phase channels lives in the
span of \(|x,x\rangle\) indexed by \(x\in\mathbb F_2^2\). Every
pure member of any positive-weight ensemble for this state lies in
this span, since the expectation of its orthogonal projection is
zero. Within this span the Schmidt rank is the size of the coefficient
support. Let \(X_i\) be the coordinate flip on the coefficient space
(\(x\mapsto x+e_i\)). The three moments associated to \(X_1,X_2\)
and \(X_1X_2\) are \(c_1,c_2,c_1c_2\) for the target state.

For a pure state supported on at most three coefficients, the
expectation of \(t_1X_1+t_2X_2\) is at most
\(\sqrt{t_1^2+t_2^2}\) for real \(t_1,t_2\). On any three vertices
the compression is an adjacency matrix of a weighted path with one edge
of each weight, giving eigenvalues \(0,\pm\sqrt{t_1^2+t_2^2}\).
Supports of smaller size are contained in one of those triples.
Thus an ensemble of rank at most three requires
\(t_1 c_1+t_2 c_2\le\sqrt{t_1^2+t_2^2}\). Take \(t_i=c_i\)
to obtain \(c_1^2+c_2^2\le1\).

For sufficiency on the boundary \(c_1^2+c_2^2=1\), place
amplitudes \(1/\sqrt2,c_1/\sqrt2,c_2/\sqrt2,0\) at
\(00,10,01,11\), respectively. Averaging both laboratories over
the same translation of \(\mathbb F_2^2\) yields a matrix whose
entries depend only on the coordinate difference. Its three moments
remain \(c_1,c_2,c_1c_2\), determined directly by the products
of the displayed amplitudes. A difference-dependent normalized
matrix has one coefficient \(1/4\) on the diagonal and these
three moments divided by four off the diagonal, so this mixture
is the target state. The vector is preparable from a maximally
entangled state of dimension three by deterministic pure-state LOCC
(Nielsen's majorization criterion). For \(0<r=\sqrt{c_1^2+c_2^2}<1\),
use the boundary pair \(c_i/r\) and then dephase both slots by
coherence multiplier \(r\) on Bob's side. The zero pair is separable.
This proves the threshold for \(K\le3\). Claim 1 gives the
rank-two construction for \((1+c_1)(1+c_2)\le2\), and the overlap
witness rules it out for larger products. Teleporting both inputs
gives the channel result with the same rank thresholds.

## Verification

The upper construction uses finite distributions and exact matrix
identities. For a two-slot check with \(q=2\) and \(c_1=1/2,c_2=1/3\),
the coordinate-subspace weights of dimensions \(0,1,1,2\) are
\(1/6,1/6,1/3,1/3\) in order \(\varnothing,\{1\},\{2\},\{1,2\}\).
The dimension-zero and dimension-two portions balance exactly at
\(2^{-1}\), so their combined mass \(1/2\) can be spread uniformly
over the three lines. The resulting line weights \(1/3,1/2,1/6\)
give point probabilities \(1/2,1/6,1/4,1/12\) in order
\(00,10,01,11\), agreeing with the Fourier product law. The proof
above is analytic and awaits independent review. No formal proof
of the frozen statement is claimed.

## Dead ends

The external MIT-licensed Lin development at commit
1fa0e218f7830087800c40010e47b8c3606575fc uses Lean 4.35 and
Physlib and leaves complex Schatten–Hanner, the Wootters
concurrence/formation identification, and the regularization step
as theorem hypotheses. The local formal bridge in the earlier
entanglement-cost attempt still requires Choi single-use optimality
and the additive Choi lower bound in the catalog's exact convex-roof
definitions. Importing the external development or replaying the
conditional bridge alone leaves these proof obligations open.
The zero-error construction bounds formation using maximum rank and
does not supply the entropy lower bound needed by the bridge.

## References

- Repository attempts: [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md) and [2026-12-03-codex-attack-entanglement-cost.md](2026-12-03-codex-attack-entanglement-cost.md).
- Q. Yue and E. Chitambar, “The Zero-error Entanglement Cost is Highly Non-Additive,” *J. Math. Phys.*, vol. 60, no. 11, Art. 112204, 2019, Theorems 1–2 and Sec. V. [Published DOI](https://doi.org/10.1063/1.5087815), [author preprint](https://arxiv.org/html/1808.10516).
- K. Fang, “Entanglement cost of simulating qubit channels,” Theorem 1, 2026. [arXiv:2612.03467v1](https://arxiv.org/html/2612.03467v1).
- D.-D. Dong et al., “Entanglement Cost of an Arbitrary State of Two Qubits,” 2026. [arXiv:2611.40180v1](https://arxiv.org/html/2611.40180v1).
- D. Lin, “Entanglement cost of every two-qubit state,” 2026. [Zenodo record](https://zenodo.org/records/24399843), [Lean code](https://github.com/LeoLam233/two-qubit-entanglement-cost/tree/1fa0e218f7830087800c40010e47b8c3606575fc).
- M. M. Wilde, “Entanglement cost and quantum channel simulation,” for sequential channel simulation and the resource-state protocol. [arXiv:1807.11939](https://arxiv.org/abs/1807.11939).
- M. A. Nielsen, “Conditions for a Class of Entanglement Transformations,” *Phys. Rev. Lett.*, 1999. [Published DOI](https://doi.org/10.1103/PhysRevLett.83.436).
