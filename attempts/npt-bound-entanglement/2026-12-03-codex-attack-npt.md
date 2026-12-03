---
problem: npt-bound-entanglement
date: 2026-12-03
attempter: codex-attack-npt
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

Faisal's November 25 preprint gives an explicit all-copy-undistillable NPT Werner state on $8\times8$. The December 1 revision adds two-qutrit certificates and an analytic existence proof in large dimension. I checked the all-copy argument against the frozen Schmidt-rank-two criterion and replayed the eight-dimensional certificate with the independent NPTEnt checker.

I then used a single two-qutrit bound-entangled seed to extend the Bandyopadhyay–Roychowdhury construction with several kernel vectors. There is an explicit Hilbert–Schmidt ball of all-copy-undistillable states around each such boundary state whenever the kernel vectors have Schmidt rank at least three and disjoint supports on Alice's side. The ball permits perturbations with off-diagonal terms between the supports.

## Approach

I first tried to establish the full existential statement by checking Faisal's one-copy certificate and its all-copy implication. The certificate uses complete copositivity of an auxiliary map and order bounds on its Choi matrix. It covers arbitrary Schmidt-rank-two witnesses, including the witnesses with cross-copy entanglement left open by the [prior attempt](2026-12-02-codex-open-quantum.md).

For a new result I focused on the multiple-vector family that Faisal v2 leaves open. The proof uses a separate filtered version of one common seed in each local support block. Each block contributes a separable remainder. Reserving a small multiple of the global identity allows that remainder to absorb perturbations across any blocks.

## Claims

1. **[proved]** *(External proof and computer-assisted certificate.)* The Werner state
   $$
   \omega_8=(23I-3F)/1448
   $$
   on $\mathbb C^8\otimes\mathbb C^8$ has NPT and has nonnegative partial-transpose expectation on every Schmidt-rank-at-most-two vector for every positive copy number. This is Faisal v1, with the all-copy formulation also formalized in the external NPTEnt project. The reindexing of the quadratic form is given below.
2. **[proved]** Let $\omega$ be a two-qutrit state undistillable at all copy numbers, with $\langle u_3,\omega^\Gamma u_3\rangle<0$, where $u_3=\sum_{j=1}^3|jj\rangle$ and $\Gamma$ transposes Bob. Let $A_i$ for $1\le i\le m$ be pairwise orthogonal subspaces of $A$, and let $\varphi_i\in A_i\otimes B$ be unit vectors of Schmidt rank at least three. Put $D=\dim(A)\dim(B)$, $P=\sum_i|\varphi_i\rangle\langle\varphi_i|$ and $\pi=(I-P)^\Gamma/(D-m)$. Then for an explicit $r>0$, every trace-one Hermitian $X$ with $\|X-\pi\|_2\le r$ is an all-copy-undistillable density matrix. This holds in particular using Faisal v2's $\omega=(1579I-543F)/12582$ as the seed.
3. **[proved]** Under Claim 2's assumptions, if $\sigma$ is a density matrix and $P\sigma^\Gamma P$ is negative on any vector in $\operatorname{ran}P$, the Bandyopadhyay–Roychowdhury ray $(1-\epsilon)\pi+\epsilon\sigma$ is NPT bound entangled for every $0<\epsilon\le\min(1,r/\sqrt2)$. In their original multiple-vector construction the vectors have disjoint supports on both parties, and their choice of $\sigma$ has a negative expectation on at least one $\varphi_i$.

## Details

### Claim 1. The all-copy witness and the frozen criterion

In dimension eight, $F$ is the Hermitian swap involution, so $23I-3F$ is positive definite and has trace $23\cdot64-3\cdot8=1448$. Since $F^\Gamma=|u_8\rangle\langle u_8|$, the partial transpose of $\omega_8$ has eigenvalue $-1/1448$ on $u_8$.

Faisal v1 prepares an unnormalized multiple of $\omega_8$ by applying $C=L\otimes M$ to $|u_8\rangle\langle u_8|$ with $L(X)=5\operatorname{Tr}(X)I-3X^{\mathsf T}$ and $M(X)=18\operatorname{Tr}(X)I+37X$. The Choi matrix $J$ of $C$ and the Hermitian Appendix A matrix $Q$ obey $J\pm Q\succeq0$, $Q^{\Gamma_{\mathrm{in}}}\succeq0$, and $(J-Q)(u_8\otimes I)=0$. Here $\Gamma_{\mathrm{in}}$ transposes the full input of $C$ in the Choi matrix. The last equality gives agreement of the maps of $J$ and $Q$ on $|z\rangle\langle u_8|$ for all $z$, since $u_8$ is real in the fixed basis. Hermiticity gives agreement on the adjoints. Both agreements tensorize by linearity on the tensor basis. In addition, writing $J_\pm=(J\pm Q)/2$, the difference $J^{\otimes n}-Q^{\otimes n}$ expands as twice the sum of tensor terms with an odd number of $J_-$ factors, so it is positive semidefinite. Complete copositivity of the map of $Q$ tensorizes because $Q^{\Gamma_{\mathrm{in}}}$ is positive semidefinite. Applying $K^{\otimes n}\circ T$ to the blocks of the full transpose of the rank-one block Gram matrix for $(u_8^{\otimes n},z)$ gives the reversed-block inequality for $K^{\otimes n}$, where $K$ is the map of $Q$. Replacing the bottom-right block by that of $C^{\otimes n}$ preserves positivity by the tensor difference above. This is the all-copy step in Faisal v2 Lemma 2, which applies to the v1 certificate too. Lemma 3 of v2 uses this inequality under arbitrary local filters to give a uniform Bell-overlap cap of $3/4$ on all two-qubit outputs of the separable operations. Any entangled two-qubit output could be prepared in independent batches and then distilled to arbitrarily high Bell overlap, contradicting this cap. This uses only nonzero success probability for each fixed batch size.

Specifically, a negative expectation on $\psi=a_0\otimes b_0+a_1\otimes b_1$ in the $n$-copy partial transpose would give an NPT two-qubit filtered output. Choose local filters with $K_A^\dagger|i\rangle=a_i$ and $K_B^{\mathsf T}|i\rangle=b_i$, and rescale them to be contractions. The negative expectation is then the output partial-transpose expectation on $|00\rangle+|11\rangle$, up to a strictly positive rescaling. The output is nonzero and entangled. This proves the all-copy positive expectation used here. In the frozen code, each basis index $x\in\mathrm{Fin}((d_A d_B)^n)$ has $n$ base-$(d_A d_B)$ digits. Split each digit $j$ into $(\lfloor j/d_B\rfloor,j\bmod d_B)$, then concatenate the Alice and Bob digits separately. This gives a bijection to the party-major basis. The definitions `extractAliceCopyIdx` and `extractBobCopyIdx` are exactly those separated digit values. Under the bijection, each matrix entry of `kronPowerMat` for the single-copy partial transpose is the product of the corresponding party-major entries, and the frozen witness vector is the sum of two party-product vectors. This identifies the copy order, expectation sign and Schmidt-rank qualification.

### Claims 2–3. A separable reserve for arbitrary perturbations

An all-copy-undistillable state stays all-copy undistillable under any separable completely positive map followed by normalization if the trace is nonzero. For the tensor power of such a map, expand its product Kraus operators $K_A\otimes K_B$. In each term, the partial-transpose quadratic form for a test vector $\psi$ equals the input partial-transpose quadratic form for $(K_A^\dagger\otimes K_B^{\mathsf T})\psi$. This vector has Schmidt rank at most two if $\psi$ does. Every term is therefore nonnegative. The assertion also holds for separable completely positive maps that are not trace-nonincreasing, since they may first be scaled by a positive factor. A positive separable operator can occur as a summand in the image of this map by using the product Kraus form of the map that discards the input and prepares that operator. Thus positive combinations of filtered versions of the same seed and separable operators can be normalized and kept undistillable.

Write $D_i=\dim(A_i)\dim(B)$, $I_i=I_{A_i\otimes B}$, $P_i=|\varphi_i\rangle\langle\varphi_i|$ and $W_i=I_i-P_i^\Gamma$. From $\omega$ form an undistillable $\omega_i$ supported in $A_i\otimes B$ as follows. In the Schmidt decomposition $\varphi_i=\sum_j s_j a_j\otimes b_j$, take three positive coefficients. Define $K_A|j\rangle=s_j^{-1}a_j$ and $K_B|j\rangle=\overline{b_j}$ for those three indices, with the bar in the basis of the partial transpose. Then $(K_A^\dagger\otimes K_B^{\mathsf T})\varphi_i=u_3$. With strictly positive success trace and positive normalization, the filtered state $\omega_i$ obeys
$$
\delta_i=-\langle\varphi_i,\omega_i^\Gamma\varphi_i\rangle>0.
$$
For the stated qutrit seed, the eigenvalue on $u_3$ is $(1579-3\cdot543)/12582=-25/6291$.

Let $a_i=2/\delta_i$, $H_i=-I_i-a_i\omega_i$, and $Y_i(t)=W_i+tH_i$. The Gurvits–Barnum separable ball in a bipartite space of total dimension $D_i$ implies the following cone criterion for positive-trace Hermitian $Y$:
$$
\|Y\|_2^2\le\frac{\operatorname{Tr}(Y)^2}{D_i-1}
\quad\Longrightarrow\quad Y\text{ is separable}.
$$
Indeed, after normalizing the trace, the squared distance to $I_i/D_i$ is then at most $1/(D_i(D_i-1))$. Both $\operatorname{Tr}(W_i)$ and $\|W_i\|_2^2$ are $D_i-1$, as partial transpose preserves trace and the Hilbert–Schmidt inner product. Set $f_i(H)=\langle\varphi_i,H^\Gamma\varphi_i\rangle$. Expanding the cone inequality at $W_i$ gives
$$
\begin{aligned}
\frac{\operatorname{Tr}(Y_i(t))^2}{D_i-1}-\|Y_i(t)\|_2^2
 &=2t f_i(H_i)+t^2\left(\frac{\operatorname{Tr}(H_i)^2}{D_i-1}-\|H_i\|_2^2\right)\\
 &\ge 2t-t^2\|H_i\|_2^2 .
\end{aligned}
$$
The first equality follows from $I_i-W_i=P_i^\Gamma$ and $f_i(H_i)=-1+a_i\delta_i=1$. Choose
$$
t=\min\left\{\frac12,\ \min_i\frac{D_i-1}{2(D_i+a_i)},\
                      \min_i\frac{1}{\|H_i\|_2^2}\right\}.
$$
Then each $Y_i(t)$ has trace at least $(D_i-1)/2$ and is separable. Use the block decomposition of the entire space by Alice's subspaces $A_i$ and their orthogonal complement. In each indicated block we have $W_i-tI_i=Y_i(t)+t a_i\omega_i$. On the remaining block the operator is $(1-t)I_{A_\perp\otimes B}$, a positive separable operator. Thus $W-tI$, with $W=(I-P)^\Gamma$, is a sum of positive separable terms and positive multiples of filtered outputs of the same $\omega$.

Take any trace-zero Hermitian $E$ on $A\otimes B$ with $\|E\|_2\le t\sqrt{D/(D-1)}$. By the Gurvits–Barnum ball, $tI+E$ is separable, because its normalized distance to $I/D$ is $\|E\|_2/(tD)\le1/\sqrt{D(D-1)}$. Therefore $W+E=(W-tI)+(tI+E)$ is a separable-map output from $\omega$, up to normalization as above. Its trace is $D-m>0$. This gives Claim 2 with
$$
r=\frac{t}{D-m}\sqrt{\frac{D}{D-1}}.
$$
For example, take $A=\mathbb C^6$ split into two three-dimensional subspaces, $B=\mathbb C^3$, and let each $\varphi_i$ be maximally entangled on $A_i\otimes B$. With the stated qutrit seed we get $t=625/20583153$, since $25H_i$ has eigenvalues $-1061$ and $-2147$ with multiplicities six and three. Here $r=(625/(16\cdot20583153))\sqrt{18/17}>1.95\times10^{-6}$. This case allows the two vectors to share the whole Bob support.

For any two density matrices their Hilbert–Schmidt distance is at most $\sqrt2$, since each has purity at most one and their cross trace is nonnegative. This puts $(1-\epsilon)\pi+\epsilon\sigma$ in the stated ball when $\epsilon\le r/\sqrt2$. For a vector $v\in\operatorname{ran}P$, $\pi^\Gamma v=0$, so its partial-transpose expectation on that ray is $\epsilon\langle v,\sigma^\Gamma v\rangle$. This proves Claim 3.

## Verification

The $8\times8$ certificate replay uses [NPTEnt commit a389bc0](https://github.com/LionSR/NPTEnt/tree/a389bc04faa419705c00e30897b3fdb9835a8c00) and the [v1 arXiv source](https://arxiv.org/src/2611.34921v1). Extract the source's `paper.tex` into `Papers/2611.34921/source/` in a clone of NPTEnt, then run `python3 scripts/check_certificate.py`. The checker reconstructs the three $4096\times4096$ forms from the source's exact integers, checks the $262144$ entries of the kernel identity, and tests all connected components with exact rational LDL and entrywise reconstruction. The run printed ALL CHECKS PASS. The ranks of $J+Q$, $J-Q$ and $Q^{\Gamma_{\mathrm{in}}}$ were $4096$, $4032$ and $4096$.

The qutrit seed was also checked by replaying Faisal v2's own exact arithmetic verifier. Extract the [v2 arXiv source](https://arxiv.org/src/2611.34921v2), enter its `code` directory, and run `python3 verify.py certificates/d3.json`. The run passed all 139 direct and 145 output-transpose blocks and reproduced the stated Werner ratio $543/1579$. This is a replay of the author's implementation.

The external Lean result is `NPTEnt.Main.partialTransposeBob_bipartiteCopies_rho_schmidtRankLE_two_nonneg`, with the negative partial transpose and the density axioms in `NPTEnt.Werner.rho_state_npt`. The local [party-major bridge](lean/PartyMajor.lean) proves the implication from those matrix properties to the frozen proposition for arbitrary finite local dimensions. It uses only standard Lean axioms and passes kernel replay. The bridge leaves the external matrix properties as hypotheses. Its source can be checked with `lake env lean ../attempts/npt-bound-entanglement/lean/PartyMajor.lean` from `lean/`.

## Dead ends

A finite-copy margin at the boundary state $\pi$ can decay exponentially in the copy number. A product vector in the support of $\pi^\Gamma$ has expectation $(D-m)^{-n}$ on its $n$th tensor power. Thus this margin bound gives no uniform radius by ordinary norm continuity. The separable reserve proof constructs the whole perturbed state as the output of the common seed.

The direct port of the external proof needs substantive library integration. Following the imports of its full main module yields 191 NPTEnt/QICLean modules, including operational distillation results. The dependency on two-qubit distillation enters even when keeping only the finite-copy theorem. A 100-module trimmed replay on the local final-4.36.0 toolchain stopped at matrix elaboration failures in QICLean. The bridge compiles on the frozen toolchain. Completing the full import with the local verifier requires porting or replacing the upstream proof chain.

## References

- I. Faisal, “Bound Entanglement with Negative Partial Transpose Exists,” v1, Theorem 1 and Appendix A, and v2, Theorem 2(c), Lemmas 2–3 and Section VIII C. [v1](https://arxiv.org/html/2611.34921v1), [v2](https://arxiv.org/html/2611.34921v2)
- NPTEnt contributors, external Lean formalization and exact verifier, commit a389bc0. [Source](https://github.com/LionSR/NPTEnt/tree/a389bc04faa419705c00e30897b3fdb9835a8c00)
- S. Bandyopadhyay and V. Roychowdhury, “Classes of $n$-copy undistillable quantum states with negative partial transposition,” *Phys. Rev. A* **68**, 022319 (2003), Theorem 2 and concluding discussion. [Published article](https://doi.org/10.1103/PhysRevA.68.022319), [author text](https://arxiv.org/pdf/quant-ph/0302093)
- L. Gurvits and H. Barnum, “Largest separable balls around the maximally mixed bipartite quantum state,” *Phys. Rev. A* **66**, 062311 (2002), Corollary 3. [Author text](https://arxiv.org/abs/quant-ph/0204159)
- V. Blakaj, K. Horodecki, S. Poszwa, T. Theurer, and M. Winczewski, “NPT states with zero distillable secret key.” [Preprint v1](https://arxiv.org/abs/2611.37775)
- [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), for the previous factorized-witness argument.

**Novelty check (2026-12-03).** I read Faisal v1 and v2, including the separate handling of the one-vector Bandyopadhyay–Roychowdhury family in v2, their Theorem 2 and concluding conjecture, and the Gurvits–Barnum separable-ball result. I also checked the current NPTEnt results and searched for “Bandyopadhyay Roychowdhury extension with several vectors Faisal NPT”, “Bandyopadhyay Roychowdhury Generalized Constructions bound entangled all copy”, and “NPT undistillable neighborhood Hilbert Schmidt ball Bandyopadhyay Roychowdhury multivector kernel direct sum”. Faisal explicitly leaves the several-vector extension untreated. I found no treatment of the ball in Claim 2 for those boundary states. The seed itself and the single-vector local filtering construction are due to the cited work. The extension uses a separable reserve to admit an entire ball around the several-vector boundary.
