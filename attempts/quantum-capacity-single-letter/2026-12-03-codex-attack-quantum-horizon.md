---
problem: quantum-capacity-single-letter
date: 2026-12-03
attempter: codex-attack-quantum-horizon
model: gpt-6.2-sol
type: new-bound
status: unverified
---

## Summary

Refining the switch-count estimate of Cubitt et al. gives channels that have positive capacity but zero coherent information through blocklength $n$, with input and output dimensions at most $2^{O(n2^n\log^3(n+1))}$. This improves the explicit dimension cost of their construction and gives a quantitative lower bound on any possible dimension-dependent horizon. A separate definability test describes the behavior that a finite horizon would force along semialgebraic channel families.

## Approach

I tried to use the switched PPT and erasure construction to keep the dimension fixed as the last zero blocklength tends to infinity. The published proof has a sufficient short-block inequality finer than the final noise bound used in its theorem. Keeping that inequality saves a factor of $n$ in the number of shield copies at fixed erasure parameter. Choosing the other erasure parameter close to $1/2$ further reduces the number of shield copies. Comparing the two inequalities also determines why tuning the parameters alone cannot give a fixed-dimensional counterexample.

## Claims

1. **[proved]** For every integer $n\ge2$, a rational Choi matrix defines a channel $\mathcal M_n$ with input dimension $D_n/2$ and output dimension $D_n$, where
   $$
   \log_2 D_n=O\bigl(n2^n\log_2^3(n+1)\bigr).
   $$
   Its optimized coherent information vanishes through blocklength $n$ and $Q(\mathcal M_n)\ge 1/[2n(N+1)]$, with the explicit shield count $N=O(2^n\log(n+1))$ defined below. For arbitrary sufficiently large $D$, any common exact horizon $k(D,D)$ for channels of input and output dimension $D$ satisfies
   $$
   k(D,D)\ge \log_2\log_2 D - O(\log_2\log_2\log_2 D).
   $$
   The same witness rules out every horizon through $n$ at any additive tolerance strictly smaller than $1/[2n(N+1)]$ in dimensions at least $D_n$.

2. **[proved]** Within the Cubitt et al. construction, requiring that each mixed switch count be certified nonpositive by its flagwise entropy coefficient and that the published shield witness be certified positive forces $N>2^{n-2}$ for $n\ge2$. With the published $q=1/3$ shield parameters, this forces $\log_2 D_n=\Omega(n2^n)$ within these certificates.

3. **[proved]** At fixed input dimension, output dimension and blocklength $k\ge1$, the graph of normalized optimized coherent information is uniformly definable in the real exponential field $\mathbb R_{\exp}$ using the Choi matrix coordinates. If an exact common horizon exists at fixed dimensions, a semialgebraic family of channels in those dimensions has a finite uniform bound on the number of connected components of its capacity superlevel sets in any one real parameter. Here the superlevel threshold itself may vary definably, and the other family parameters are arbitrary. Under decidability of $\mathbb R_{\exp}$, the finite-block strict and nonstrict threshold problems are decidable for algebraic Choi matrices and algebraic thresholds. This would give exact threshold decisions in a fixed pair of dimensions with a finite common horizon by hard-coding that horizon.

## Details

### 1. Exact flag count and explicit parameters

Use $F_j(\mathcal M)=Q^{(j)}(\mathcal M)/j$ in the notation of the problem. In the published supplementary material of Cubitt et al., the normalized quantity is denoted $Q^{(j)}$. Let $\Gamma$ be their PPT-binding channel and let $\widetilde\Gamma_\kappa=\mathcal E_\kappa\circ\Gamma$, where $\mathcal E_u$ erases with probability $u$. Their channel $\mathcal M$ is a switch between $\widetilde\Gamma_\kappa$ and $\mathcal E_p$ with orthogonal switch flags at both outputs of the Stinespring dilation. Lemma 1 of the supplement reduces the block maximization to one switch string. For $\ell$ uses of the first branch and $j=n-\ell$ uses of the second, Eq. (43) bounds the coherent information of any input $\rho$ by
$$
[1-(1+\kappa^\ell)p^j]S(\rho).
\tag{1}
$$
Indeed, all $n$ uses erase with probability $\kappa^\ell p^j$ and then contribute $-S(\rho)$. On the event that all $j$ uses of the second branch erase but the first branch has at least one surviving output, the channel is an output postprocessing of a PPT channel on the full input, so its coherent information is at most zero. Every remaining event has coherent information at most $S(\rho)$. These flag probabilities are input independent. The all-first-branch case is PPT for every $\kappa$, and the all-second-branch case is antidegradable for $p\ge1/2$.

For $n\ge2$ choose
$$
\begin{aligned}
\kappa&=\frac{n-1}{2n}, & x&=\frac{\kappa^{n-1}}4, & p&=1-x,\\
B&=\lceil\log_2(4n)\rceil, &
N&=\lceil B/x\rceil, & L&=\lceil\log_2(2048n)\rceil,\\
m&=16L, & r&=2m+\lceil\log_2 m\rceil, & d&=2Nr .
\end{aligned}
\tag{2}
$$
The PPT channel parameter $q$ of Cubitt et al. is $1/3$. For the mixed switches, $1\le j\le n-1$ and $j\kappa^{j-1}\le j2^{1-j}\le1$. Bernoulli's inequality gives
$$
p^j\ge1-jx\ge1-\frac{\kappa^\ell}{4},
\qquad
(1+\kappa^\ell)(1-\kappa^\ell/4)\ge1.
$$
Thus (1) is nonpositive for every mixed switch. Pure inputs give zero coherent information, so $F_n=0$. A shorter positive coherent information would extend to $n$ by tensoring pure inputs for the remaining uses and using entropy additivity. It follows that $F_j=0$ for all $1\le j\le n$.

The PPT condition (21) of the supplement is $(d/(d-1))^{rN}\le (1-q)/q=2$. With $d=2Nr$, Bernoulli gives $(1-1/d)^{rN}\ge 1/2$, proving this condition. Also $p^N\le e^{-xN}\le 2^{-B}\le1/(4n)$. The supplement's trace norm estimate $16\sqrt m\,2^{-m/4}$ is no larger than $72m^{3/2}2^{-m/4}$. This last expression satisfies
$$
72m^{3/2}2^{-m/4}
=4608L^{3/2}2^{-4L}
\le512\cdot2^{-L}
\le \frac1{4n}.
$$
The middle inequality follows from $L\ge3$ and $L\le2^L$, which imply $9L^{3/2}\le 2^{3L}$. In particular, the trace norm estimate is below $1/2$, so Eq. (56) of the supplement applies and gives $\Delta\le 1/(4n)$. The witness from Lemma 4 then gives
$$
(N+1)F_{N+1}\ge(1-\kappa)(1-p^N-\Delta)-\kappa
=\frac1n-(1-\kappa)(p^N+\Delta)\ge \frac1{2n}.
$$

The input consists of a switch bit, a key qubit and $Nrm$ systems of dimension $d$. The output adds the erasure flag, so $D_n=8d^{Nrm}$. The published Choi state of $\Gamma$ is a normalized rational combination of tensor products of normalized symmetric and antisymmetric projectors, and the other channel operations are rational in the parameters of (2). Hence the switched channel has a rational Choi matrix. Using $(1+1/(n-1))^{n-1}\le e$, we obtain $1/x\le 4e2^{n-1}$, so $N=O(2^n\log(n+1))$, $r,m=O(\log(n+1))$ and $\log_2 d=O(n)$. This proves the dimension estimate. The published concrete choice $\kappa=1/4$, $N=2n4^n$ already implies $\log_2 D_n=O(n^2 4^n)$ with a fixed $m$.

To pad any channel to larger input and output dimensions, use an input channel that retracts to the original input subspace, and an isometric output embedding. The optimized coherent information at every blocklength is preserved. In one direction any original input is still available. In the other, a purification of a larger input becomes a possibly mixed joint state of the reference and the original input after the retraction. Since $-S(R|B)$ is convex in the output joint state by strong subadditivity, the maximum over joint states is attained among pure states. Those are allowed in the original optimization, after reducing the reference to its Schmidt support if necessary. The output isometry leaves conditional entropy unchanged. This argument also applies to the tensor powers. In particular, $k(D,D)>n$ whenever $D\ge D_n$. For $u=\log_2\log_2 D$, one may take $n=\lfloor u-C\log_2 u\rfloor$ for a sufficiently large fixed $C$ and all large $D$, because $\log_2\log_2 D_n\le n+O(\log n)$. This gives the asserted lower bound.

### 2. Size obstruction for the same proof

For $\ell=n-1$ and $j=1$, nonpositivity of the coefficient in (1) requires $p(1+\kappa^{n-1})\ge1$. Thus $1-p\le\kappa^{n-1}$. Positivity of the lower bound in Eq. (55) of the supplement requires $1-p^N>\kappa/(1-\kappa)\ge\kappa$, since the penalty $\Delta$ is nonnegative. Combining these bounds gives
$$
\kappa<1-p^N\le N(1-p)\le N\kappa^{n-1},
\qquad
N>\kappa^{2-n}\ge2^{n-2}
$$
for $0<\kappa<1/2$. With $q=1/3$, the PPT certificate requires $Nr[-\ln(1-1/d)]\le \ln 2$, so $d\ge Nr/\ln 2$ by $-\ln(1-1/d)\ge 1/d$. Since $r,m\ge1$, this gives $\log_2 D_n\ge N\log_2 d=\Omega(n2^n)$ as $n$ grows. The construction in Claim 1 reaches this scale up to logarithmic factors. It cannot give arbitrarily long delays at fixed dimension when coupled to this positive witness.

### 3. Finite-block computation and definability

With real and imaginary matrix entries as coordinates, valid Choi matrices $J$ and normalized pure input vectors $\psi$ satisfy polynomial conditions. For fixed $k$, the entries of
$$
\omega_{RB^k}=(\operatorname{id}_R\otimes\mathcal N^{\otimes k})(|\psi\rangle\langle\psi|)
$$
are polynomial in those coordinates, and $\dim R=(\dim A)^k$ suffices by purification. The ordered eigenvalues of $\omega$ and its marginal $\omega_{B^k}$ are definable by their order and by matching the characteristic polynomial coefficients with those of the product of linear factors. A positive eigenvalue $s$ has a unique real logarithm $z$ specified by $\exp z=s$. The term $-s\log_2 s$ has definable graph using this relation and the branch $s=0$. Thus $[S(\omega_{B^k})-S(\omega_{RB^k})]/k$ is definable. The graph of its maximum uses the condition that this value occurs for one input and all inputs have value at most that large. Compactness of the unit sphere and continuity of entropy give attainment.

If $Q=F_k$ at fixed dimensions, substituting a semialgebraic channel family into this graph gives a definable function. Wilkie's o-minimality theorem for $\mathbb R_{\exp}$ and cell decomposition imply a uniform finite bound on the number of connected components in the fibers of the definable set $\{(s,t):Q(\mathcal N_{s,t})>R(s,t)\}$ for any definable $R$. Here each fiber varies $t\in\mathbb R$ with $s$ fixed. This yields a test for failure of a common horizon, if a fixed-dimensional family producing unbounded numbers of components can be found.

For algebraic entries and threshold, substitute the defining polynomials and rational isolating intervals into the formula. The existence of an input whose coherent information satisfies the threshold is then a first-order sentence, for either strict or weak inequality. If the theory is decidable, this is a threshold algorithm. Macintyre and Wilkie obtain decidability assuming the real Schanuel conjecture. The fixed-dimensional consequence uses an exact horizon for those dimensions as a program constant. It does not provide one algorithm that finds a horizon uniformly over dimensions.

## Verification

I used the published supplementary Eqs. (18), (21), (43), (54)–(56), which correspond to (S15), (S19), (S41), (S52)–(S54) in the author PDF. The parameter bounds above use exact inequalities. I checked the quantifier order against the frozen Lean statement. The constructed dimensions vary with $n$, and no Lean resolution is claimed.

## Dead ends

The fixed-dimensional attack would require a different construction or a positive witness that grows its shield across uses of a fixed channel. Optimizing the published parameters cannot circumvent Claim 2. The November result on regularized channel relative entropy proves a finite-attainment dichotomy and an effective approximation rate for a different objective. Replacing a channel by a fixed replacer gives relative entropy with a reference marginal in the denominator. It contains an extra reference entropy and lacks the state-dependent minimization over the output marginal in coherent information. Its proved chain rule therefore does not give the desired quantum-capacity bound by this substitution.

## References

- T. Cubitt, D. Elkouss, W. Matthews, M. Ozols, D. Pérez-García and S. Strelchuk, “Unbounded number of channel uses may be required to detect quantum capacity,” *Nat. Commun.* **6**, 6739 (2015). [Article](https://doi.org/10.1038/ncomms7739) · [Published supplementary information](https://static-content.springer.com/esm/art%3A10.1038%2Fncomms7739/MediaObjects/41467_2015_BFncomms7739_MOESM82_ESM.pdf)
- N. Bhattacharyya, A. Mehta and Y. Zhao, “On the undecidability of quantum channel capacities,” especially corrected v3, §3 and §4. [arXiv:2601.22471v3](https://arxiv.org/html/2601.22471v3)
- Y. Xu and K. Fang, “Finite attainment and efficient computation of regularized quantum channel relative entropy,” Theorems 3.1 and 7.3. [arXiv:2611.02425](https://arxiv.org/abs/2611.02425)
- A. J. Wilkie, “Model completeness results for expansions of the ordered field of real numbers by restricted Pfaffian functions and the exponential function,” *J. Amer. Math. Soc.* **9**, 1051–1094 (1996). [Published paper](https://doi.org/10.1090/S0894-0347-96-00216-0)
- A. Macintyre and A. J. Wilkie, “On the decidability of the real exponential field,” *Kreiseliana*, 1996, pp. 441–467. [Wilkie's account of the conditional theorem](https://doi.org/10.1007/978-94-015-8923-9_11) · [Recent derivation, arXiv:2603.08365v3](https://arxiv.org/abs/2603.08365v3)
- The compactness result and effective approximate-horizon equivalence are treated in the [previous attempt](2026-12-02-codex-open-quantum.md). For novelty I checked the published explicit parameter choices of Cubitt et al., Bhattacharyya–Mehta–Zhao, Wu–Wang and Xu–Fang, and searches for “Cubitt shield dimension coherent information blocklength” and “quantum capacity o-minimal real exponential.” The improvement concerns the sufficient dimensions of an existing construction. The definability argument applies to each fixed block and yields a necessary condition for exact uniform attainment. I found no primary source proving a fixed-dimensional counterexample or an effective upper horizon for ordinary quantum capacity.

- Z. Wu and X. Wang, “Quantum capacity amplification via privacy,” §§I, III and VI. [arXiv:2510.04527v2](https://arxiv.org/html/2510.04527v2)
