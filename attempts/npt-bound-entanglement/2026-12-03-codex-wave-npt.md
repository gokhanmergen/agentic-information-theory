---
problem: npt-bound-entanglement
date: 2026-12-03
attempter: codex-wave-npt
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

In every local dimension $d\ge3$ there is an explicit open ball of NPT bound-entangled states whose partial transposes have at least $d^2-8^{\lceil\log_3 d\rceil}$ negative eigenvalues. The proportion of negative eigenvalues tends to one. The ball also has zero distillable secret key, using the certificate class of Blakaj et al. and the two-qutrit certificate of Faisal. For each finite copy cutoff, a separate polynomial construction attains the maximum possible number $(d-2)^2$ of negative eigenvalues while passing every distillation test up to the cutoff.

## Approach

I tried to bring the external all-copy proof into the frozen Lean statement using the [party-major bridge](lean/PartyMajor.lean). The proof depends on a version of Mathlib preceding the locked version. I isolated compatibility failures in the trimmed dependency graph and proved the finite witness properties independently in the local representation.

For the mathematical extension I tensorized the separable reserve in the [December 3 attempt](2026-12-03-codex-attack-npt.md). A tensor power of a two-qutrit PPT boundary state has a large partial-transpose kernel. Preparing that tensor power from copies of the same undistillable seed reserves a small multiple of the full identity. Removing part of the reserved identity creates negative eigenvalues on the entire kernel and leaves a reserve for arbitrary perturbations. To reach the dimension-theoretic upper bound at a finite copy cutoff, I built a full-rank separable state with a minimal-rank partial transpose using two families of polynomial evaluations.

## Claims

1. **[proved]** Let $d\ge3$, $n=\lceil\log_3 d\rceil$, $s=3^n$, and $t=(25/724)^n$. There is a trace-one Hermitian center $X_d$ given below such that every trace-one Hermitian matrix in its closed Hilbert–Schmidt ball of radius $t/(4s^2)$ is a full-rank NPT density matrix undistillable at every copy number. Its partial transpose has at least $\max\{1,d^2-8^n\}$ negative eigenvalues, counted with multiplicity. For $d=3^n$ the number is exactly $9^n-8^n$ throughout the ball.
2. **[proved]** If $\nu_d$ is the maximum number of negative partial-transpose eigenvalues of an all-copy-undistillable state on $\mathbb C^d\otimes\mathbb C^d$, then
   $$4d-4\le d^2-\nu_d\le 8^{\lceil\log_3 d\rceil}
   \le 8 d^{\log_3 8}.$$
   In particular, $\nu_d/d^2\to1$.
3. **[proved]** Every state in the ball of Claim 1 is in the certified class of Blakaj et al. and has zero distillable secret key. Their uniform private-state test bound therefore also applies to these states.
4. **[proved]** For every $d\ge3$ and every finite $m\ge1$, the maximum number of negative partial-transpose eigenvalues for a state undistillable at each of $1,\ldots,m$ copies is $(d-2)^2$. A single explicit separable center for each $d$ has partial-transpose rank $4d-4$ and the kernel of every tensor power of that partial transpose contains only vectors of Schmidt rank at least three, apart from zero.
5. **[proved]** In local Lean, the party-major versions of both the eight-dimensional and the two-qutrit Werner witnesses are positive semidefinite with trace one and have negative partial transpose. These are the finite matrix hypotheses of the existing bridge.

## Details

### Claim 1. A reserve on a tensorized PPT boundary

Write $I_{d^2}$ for the identity on the bipartite space and $F$ for swap on two qutrits. Let $\Gamma$ transpose Bob. Define
$$
\omega=\frac{1579I_9-543F}{12582},\qquad
B=\frac{I_9-F/3}{8},\qquad
\eta=\frac{25}{724}.
$$
Faisal v2, Theorem 2(c), proves all-copy undistillability of $\omega$. This statement applies in the Schmidt-rank-at-most-two convention by the local filter criterion. The two Werner coefficients give the exact identity
$$
B=(1-\eta)\omega+\eta I_9/9.
$$
Indeed $12582=18\cdot699$ and $543\cdot 24=18\cdot724$. The coefficient of $F$ on the right is $-1/24$ and the coefficient of $I_9$ is $1579/(18\cdot724)+25/(9\cdot724)=1/8$.

Group the tensor factors by party. Let $P:\mathbb C^d\to\mathbb C^{s}$ be the coordinate inclusion into the first $d$ words in lexicographic order on $\{0,1,2\}^n$. It has real entries. Put $V=P\otimes P$, $D=d^2$, $\Delta=t/(2s^2)$, and
$$
Y_d=V^\dagger B^{\otimes n}V,\qquad
q_d=\operatorname{Tr}(Y_d)-D\Delta,\qquad
X_d=\frac{Y_d-\Delta I_D}{q_d}.
$$

Expand the tensor power of $B$. The term with every factor maximally mixed is $t I_{s^2}/s^2=2\Delta I_{s^2}$. Each other term is a nonnegative scalar times the output of a product of local identity and discard-and-prepare maps on $\omega^{\otimes n}$. Their sum, followed by compression with $V$, is $Z_d=Y_d-2\Delta I_D$ and is the output of a separable completely positive map applied to that same input. In particular $Z_d\succeq0$, giving $q_d\ge D\Delta>0$. Since $B^{\otimes n}$ has trace one and $V$ is an isometry, $q_d\le1$.

For any trace-zero Hermitian perturbation $H$ with $\|H\|_2\le\Delta/2$, write
$$
X_d+H=Z_d/q_d+\bigl((\Delta/q_d)I_D+H\bigr).
$$
The term in parentheses is positive definite since $\|H\|_{\rm op}\le \Delta/2$ and $q_d\le1$. Its trace is $D\Delta/q_d$. Normalizing its trace puts its Hilbert–Schmidt distance from $I_D/D$ at most $1/(2D)$, inside the Gurvits–Barnum separable radius $1/\sqrt{D(D-1)}$. A separable positive operator can be prepared by a discard-and-prepare map with product Kraus operators. Thus the whole sum is an output of a separable completely positive map from $\omega^{\otimes n}$.

Here the all-copy property is preserved directly under the frozen witness criterion. For each test on $m$ output copies, expanding the $m$th power of the separable map gives product Kraus operators $A\otimes C$ from $nm$ input copies. Transposing Bob carries each corresponding quadratic form back to the input test vector $(A^\dagger\otimes C^{\mathsf T})\psi$. A product linear map preserves the bound of two on Schmidt rank. The input quadratic form is nonnegative by the all-copy property of $\omega$, so their sum is nonnegative.

To track the eigenvalues, let $\Phi_3$ be the rank-one projection onto the normalized vector $3^{-1/2}\sum_{j=0}^2|jj\rangle$. Then $B^\Gamma=(I_9-\Phi_3)/8$ and
$$
Y_d^\Gamma=V^\dagger(B^\Gamma)^{\otimes n}V.
$$
This follows from the product form of $V$ and its real Bob factor. The right side is positive semidefinite of rank at most $8^n$. Its kernel is nonzero even when $d^2\le8^n$. The vector with the first $n-1$ symbols fixed to zero on both parties and with the last pair in the range of $\Phi_3$ lies in the coordinate subspace selected by $V$, and $(B^\Gamma)^{\otimes n}$ kills it. On $\ker Y_d^\Gamma$ the quadratic form of $X_d^\Gamma$ is $-\Delta/q_d$ times squared norm. Partial transpose preserves the Hilbert–Schmidt norm, so the quadratic form of $(X_d+H)^\Gamma$ there is at most $-\Delta/2$ times squared norm. The min–max principle proves at least $\max\{1,D-8^n\}$ negative eigenvalues.

For $d=s$, the positive eigenspace of $(B^\Gamma)^{\otimes n}$ has dimension $8^n$ and eigenvalue $1/8^n$. On this space the quadratic form of $X_d^\Gamma$ is $(1/8^n-\Delta)/q_d$ times squared norm. Since $1/8^n>2\Delta$, perturbation by $H^\Gamma$ leaves this form positive definite there. The positive and negative dimensions sum to $D$, giving the exact count.

### Claim 2. The extremal count

The negative spectral subspace of an all-copy-undistillable state's partial transpose contains only vectors of Schmidt rank at least three, apart from zero. Otherwise one such vector would be a one-copy distillation witness. Cubitt, Montanaro and Winter's maximum-subspace dimension theorem bounds this dimension by $(d-2)^2$, proving the lower bound on $d^2-\nu_d$. Claim 1 gives its upper bound and the limit.

For comparison, the partial transpose of $\omega^{\otimes n}$ has $(9^n-7^n)/2$ negative eigenvalues. A tensor basis vector contributes a negative eigenvalue when an odd number of factors come from the one-dimensional negative eigenspace of $\omega^\Gamma$. The product of the *boundary* matrices followed by subtraction of the reserved identity instead makes every zero mode negative. The remaining gap between the linear lower bound and the subquadratic upper bound is open here.

### Claim 3. The secret-key condition

Faisal v2, Section VII.1, certifies a two-qutrit Werner state $\omega_*$ with a slightly greater swap ratio than $543/1579$. It is obtained as the positive-trace output of a product CP map on a pure ancestor. The four Choi conditions (5a)–(5d) there are precisely the positivity and matching conditions (14)–(15) of Blakaj et al., Lemma 2.2, with the transpose acting on the whole input in both papers. The input vector in Faisal's certificate is real. Hence $\omega_*$ belongs to the trace-one slice of the certified cone $\mathcal G^+$. The paper's mixing interpolation gives $\omega$ as a convex combination of $\omega_*$ and $B$. The state $B$ is separable, also directly from the Gurvits–Barnum ball because $\operatorname{Tr}B^2=1/8$.

Blakaj et al., Proposition 2.3, proves that $\mathcal G^+$ is a convex cone stable under tensor products and separable CP maps, and contains all separable positive operators. It therefore contains $\omega$, and then $X_d+H$ by the construction above. In particular $X_d+H$ is in their closed trace-one class $\mathcal Z_{\mathrm{cert}}$. Their Theorem 1.1 gives $K_D=0$ and bounds the acceptance probability of every private-state test of key dimension $k\ge2$ by $(1+\sqrt k)/(2k)$ for normalized separable outputs on any number of copies.

### Claim 4. The exact negative index at any prescribed finite copy cutoff

Let $v(z)=(1,z,\ldots,z^{d-1})^{\mathsf T}$ and let
$$
\mathcal T=\{x+\mathrm i y: x,y\in\{0,1,\ldots,2d-2\}\}.
$$
Form $\pi$ by normalizing the trace of the sum of the rank-one projectors, with unnormalized vectors,
$$
v(z)\otimes\overline{v(2^e z)}
\qquad(z\in\mathcal T,\ e\in\{0,1\}).
$$
The $e=0$ vectors alone span the whole space. Indeed, a vector orthogonal to all of them supplies a polynomial in $x,y$, of degree at most $2d-2$ in each variable, that vanishes on the Cartesian grid. It vanishes identically by univariate interpolation in each variable. The map $(x,y)\mapsto(x+\mathrm i y,x-\mathrm i y)$ is invertible over $\mathbb C$. In the resulting two independent variables the monomials $z^i\bar z^j$ are therefore linearly independent polynomials, so the orthogonal vector is zero. This proves $\pi$ is positive definite.

Partial transpose changes the spanning vectors of the rank-one terms to $v(z)\otimes v(2^e z)$. For each $e$, expanding in powers of $z$ gives one vector on each matrix antidiagonal $\ell=0,\ldots,2d-2$, with coefficients $2^{ej}$ on coordinates $(i,j)$ with $i+j=\ell$. Interpolating on the real points of $\mathcal T$ shows that these coefficient vectors span the range of the corresponding sum. At the two endpoints the antidiagonal has one coordinate. Each intermediate antidiagonal has at least two coordinates with distinct values of $j$, so the vectors for $e=0$ and $e=1$ are independent there. Thus $\operatorname{rank}\pi^\Gamma=2+2(2d-3)=4d-4$.

For arbitrary copy number $r\ge1$, suppose a nonzero Schmidt-rank-at-most-two vector lies in the kernel of $(\pi^\Gamma)^{\otimes r}$. Its Schmidt factors, with conjugation in the inner product absorbed into their coefficients, give polynomials $a_0,a_1,b_0,b_1$ in $r$ variables, of degree at most $d-1$ in each variable. Orthogonality to the tensor products of the spanning vectors implies
$$
a_0(z)b_0(2^e z)+a_1(z)b_1(2^e z)=0
\qquad(z\in\mathcal T^r,\ e\in\{0,1\}^r).
$$
Here $2^e z$ means multiplying coordinate $j$ by $2^{e_j}$. The polynomial at each fixed $e$ has degree at most $2d-2$ in each variable. Restricting to real grid points and interpolating in every variable gives these as polynomial identities. If the vector has Schmidt rank one, the single product identity with $e=0$ is impossible for two nonzero polynomials. For Schmidt rank two, the $a_i$ are independent, as are the $b_i$. The $e=0$ identity gives $b_0/b_1=-a_1/a_0$ as rational functions. Taking the $r$ choices of $e$ with exactly one nonzero coordinate gives invariance of $b_0/b_1$ under doubling each coordinate independently.

To see why this implies constancy, view the ratio as a rational function in one coordinate over the field of rational functions of the others. Over its algebraic closure, a finite nonzero root or pole would generate infinitely many distinct roots or poles under doubling. A nonzero invariant function is therefore a constant times an integer power of that coordinate. Invariance forces the exponent to be zero. Thus the ratio is independent of every coordinate, which contradicts independence of the $b_i$. This proves the kernel assertion for every $r$.

Consider $\pi_\epsilon=(1+\epsilon)\pi-\epsilon I_D/D$ for small $\epsilon>0$. Full rank of $\pi$ ensures this remains a density matrix. Its partial transpose has negative eigenvalue $-\epsilon/D$ on the kernel and retains the positive eigenvalues' signs on the range for sufficiently small $\epsilon$. The negative count is then $(d-2)^2$. For each $r$, the set of unit vectors of Schmidt rank at most two on the $r$-copy cut is compact by the vanishing-minor characterization of rank. At $\epsilon=0$ the expectation on that set has a strictly positive minimum by the kernel assertion. Polynomial dependence of $(\pi_\epsilon^\Gamma)^{\otimes r}$ on $\epsilon$ gives a positive window for the $r$-copy test. Intersecting the windows for $r=1,\ldots,m$ and the spectral sign conditions gives the claimed state. The upper bound follows from the same negative-subspace argument as in Claim 2.

### Claim 5. Local matrix certificate

The [Lean module](lean/Werner.lean) proves the finite density and NPT properties using the fact that swap is a Hermitian involution. It computes the quadratic form of the partial transpose on the unnormalized diagonal Bell vector as $(a-bd)d/z$ for the Werner matrix $(aI-bF)/z$. The two conditional reduction theorems need only the all-copy nonnegativity inequality for the chosen witness.

## Verification

The exact spectral, scalar and polynomial arguments above concern every $d\ge3$. The only all-copy external input for Claims 1–2 is Faisal v2's Theorem 2(c), with certificate replay documented in the [previous attempt](2026-12-03-codex-attack-npt.md). Claim 3 uses the specific equality of the certificate conditions and the closure rules in Blakaj et al.; it invokes the uniform private-test theorem of that class.

I built the frozen problem module and replayed both local modules with Lean 4.36.0. The bridge and the two conditional reductions use exactly the standard axioms. Run the following commands from the repository root.

```sh
cd lean
lake build InfoTheory.Problems.NptBoundEntanglement
module_dir="$(cd ../attempts/npt-bound-entanglement/lean && pwd)"
scratch="$(mktemp -d)"
lake env lean --root="$module_dir" -o "$scratch/PartyMajor.olean" "$module_dir/PartyMajor.lean"
lake env sh -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  lean --root="$2" -o "$1/Werner.olean" "$2/Werner.lean" &&
    leanchecker PartyMajor &&
    leanchecker Werner
' sh "$scratch" "$module_dir"
```

## Dead ends

The trimmed upstream dependency graph for the all-copy theorem contains 100 source modules. The two Apache-2.0 upstream revisions used here are NPTEnt `a389bc04faa419705c00e30897b3fdb9835a8c00` and its pinned QICLean `a90eea7c34b8b7c184b2b7a08e111e91424088d8`. They target Lean and Mathlib 4.36.0-rc1. The frozen catalog verifier targets 4.36.0. On the final toolchain, elaboration proceeds past `MatrixAux` after qualifying the multiplication expansion and using `Matrix.mul_diagonal`. `MatrixReindex` also needs to account for the new generic Mathlib declarations named `reindexStarAlgEquiv` and its composition/symmetry lemmas. In the trace-pairing module, the newer trace identities for a rank-one outer product and a matrix unit replace entrywise expansions. After those changes, the replay reaches `MatrixUnitaryBetween`, where the inherited simplifications leave identity-matrix entries unreduced in the inclusion lemmas. The local kernel has not yet replayed the unconditional all-copy theorem. The frozen statement was left intact.

For the polynomial centers, the positive minimum for the $r$-copy test tends to zero: the norm of $(\pi^\Gamma)^{\otimes r}$ is $\|\pi^\Gamma\|_{\rm op}^{r}$ with $\|\pi^\Gamma\|_{\rm op}<1$, since its positive rank exceeds one and its trace is one. Compactness at each finite copy number does not provide a uniform perturbation. The polynomial construction currently gives the exact finite-cutoff extremum and the separate reserve argument gives the all-copy bound in Claim 2.

## References

- I. Faisal, “Bound Entanglement with Negative Partial Transpose Exists in Every Local Dimension at Least Three,” Theorem 2(c) and Section VII.1. [arXiv v2](https://arxiv.org/html/2611.34921v2)
- V. Blakaj, K. Horodecki, S. Poszwa, T. Theurer and M. Winczewski, “NPT states with zero distillable secret key,” Theorem 1.1, Lemma 2.2 and Proposition 2.3. [arXiv v1](https://arxiv.org/html/2611.37775v1)
- L. Gurvits and H. Barnum, “Largest separable balls around the maximally mixed bipartite quantum state,” *Phys. Rev. A* **66**, 062311 (2002), Corollary 3. [Published article](https://doi.org/10.1103/PhysRevA.66.062311), [author text](https://arxiv.org/abs/quant-ph/0204159)
- T. S. Cubitt, A. Montanaro and A. Winter, “On the dimension of subspaces with bounded Schmidt rank,” *J. Math. Phys.* **49**, 022107 (2008), Theorem 11. [Published article](https://doi.org/10.1063/1.2862998), [author text](https://arxiv.org/abs/0706.0705)
- S. Bandyopadhyay and V. Roychowdhury, “Classes of $n$-copy undistillable quantum states with negative partial transposition,” *Phys. Rev. A* **68**, 022319 (2003), Theorems 1–2. [Published article](https://doi.org/10.1103/PhysRevA.68.022319), [author text](https://arxiv.org/html/quant-ph/0302093)
- S. Das, S. Bäuml and K. Horodecki, “The composition of any two PPT channels is key breaking,” Propositions S3 and S19. [arXiv v1](https://arxiv.org/html/2612.02372v1)
- N. Johnston, B. Lovitz and D. Puzzuoli, “The Non-m-Positive Dimension of a Positive Linear Map,” *Quantum* **3**, 172 (2019), Theorem 6. [Published article](https://quantum-journal.org/papers/q-2019-08-12-172/)
- NPTEnt and QICLean contributors. [NPTEnt source](https://github.com/LionSR/NPTEnt/tree/a389bc04faa419705c00e30897b3fdb9835a8c00), [QICLean source](https://github.com/LionSR/QICLean/tree/a90eea7c34b8b7c184b2b7a08e111e91424088d8)
- [2026-12-03-codex-attack-npt.md](2026-12-03-codex-attack-npt.md), for the earlier separable-reserve proof and certificate replay.
- [2026-12-02-codex-open-quantum.md](2026-12-02-codex-open-quantum.md), for the restricted factorized-witness inequality.

**Novelty check (2026-12-03).** I checked Faisal v2's full-dimensional single-vector ball and Blakaj et al.'s stability results. I searched for “NPT bound entangled negative eigenvalues Faisal largest local dimension state tensor perturbations”, “bound entangled negative eigenvalues partial transpose number NPT Faisal Blakaj maximum many”, and “undistillable interior tensor product Gurvits Barnum Faisal rank partial transpose kernel tensor”. Das–Bäuml–Horodecki Proposition S3 also uses a maximally mixed reserve around Werner states with one negative partial-transpose direction. Their result and the earlier single-vector and disjoint-local-support balls motivate using tensorized boundaries to reach many negative directions. I did not find the near-total negative index bound or an open ball preserving that index in the all-copy-undistillable and zero-key class. For the finite-cutoff construction I also checked Bandyopadhyay–Roychowdhury’s generalized kernel and Cubitt–Montanaro–Winter’s extremal subspace construction, and searched for “tensor stable subspaces Schmidt rank at least three orthogonal complement tensor powers Vandermonde” and “negative eigenvalues n-copy undistillable maximum (d-2)^2 rank 4d-4 tight kernel PPT state”. Bandyopadhyay–Roychowdhury use disjoint local supports. Cubitt–Montanaro–Winter give the single-space rank bound. Johnston–Lovitz–Puzzuoli attain the negative-index bound for general block-positive operators. The construction in Claim 4 attains it with a partial transpose of a density matrix and satisfies every test through an arbitrary finite copy cutoff. I found no proof of exact finite-cutoff attainment or the tensor-power polynomial kernel argument. The specific seed and its certificate are external results.
