---
problem: quantum-capacity-two-pauli
date: 2026-12-01
attempter: codex
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The oscillator limit of the two-Pauli channel at a tilted spin pole has a
quantum output and a classical Gaussian outcome. A symmetric extension that
retains this outcome excludes a range of poles from the bounded-excitation
capacity search. At $p=0.260$, the excluded range starts at
$40.50093^\circ$ from the nearer of the two $Y$ poles.

## Approach

Apply the three-parameter qubit local asymptotic normality theorem to the
outputs of spin-coherent states. The radial derivative gives the classical
outcome. For an upper bound, construct two quantum output modes with a
common classical outcome, and check complete positivity before mixing the
modes on a balanced beam splitter.

## Claims

1. **[proved]** Rotate the Pauli frame so the original $Y$ axis is the $z$
   axis. Set $a=1-p$, $b=1-2p$, and $0<p<1/2$. For a pole at angle
   $\theta\in[0,\pi/2]$ from the nearer $Y$ pole, set
   $r^2=a^2\sin^2\theta+b^2\cos^2\theta$ and
   $d=(a^2-b^2)\sin\theta\cos\theta/r$. The limiting channel
   $\mathcal G_{p,\theta}$ from one oscillator to one oscillator and a
   real classical outcome is Gaussian. With vacuum quadrature covariance
   $I_2$, its gain $X$ and added covariance $Y$ are
   $$
   X=\begin{pmatrix}
   ab/r^{3/2}&0\\[2pt]
   0&a/\sqrt r\\[2pt]
   d&0
   \end{pmatrix},
   \qquad Y=\operatorname{diag}(r^{-1},r^{-1},1-r^2)-XX^{\mathsf T}.
   $$
   For any fixed finite Fock cutoff, coherent information of the Dicke
   embeddings about the chosen pole converges uniformly over input states
   to that of $\mathcal G_{p,\theta}$. The same convergence holds for a
   fixed finite product of such embeddings with joint inputs.

2. **[proved]** If
   $$
   a^2(a^2-b^2)\sin^2\theta\ \ge\ (1-b^2)(2a^2-1),
   \tag{1}
   $$
   then $\mathcal G_{p,\theta}$ has a symmetric two-output extension that
   shares the classical outcome. Its quantum capacity is zero, and any
   finite product of limits satisfying (1) has nonpositive coherent
   information on inputs with a finite-dimensional reference. At
   $p=13/50$, (1) is $\sin^2\theta\ge 952/2257$. Equatorial poles,
   including the original $X$ and $Z$ axes, satisfy (1) for $p\ge 1/5$.
   Every pole satisfies (1) for $p\ge 1-1/\sqrt 2$ in the range of Claim 1.

## Details

### 1. Two-way channel limit

In the rotated frame the Bloch matrix is $M=\operatorname{diag}(a,a,b)$.
Axial rotations and a rotation by $\pi$ about an equatorial axis give the
stated range of $\theta$. Use input axes
$$
e=(\sin\theta,0,\cos\theta), \quad
v_1=(\cos\theta,0,-\sin\theta), \quad v_2=(0,1,0).
$$
The output axes are $e'=Me/r$, $w_1=(b\cos\theta,0,-a\sin\theta)/r$,
and $w_2=v_2$. In these frames,
$$
Mv_1=(ab/r)w_1+d e',\qquad Mv_2=a w_2 .
$$

Encode Fock levels $0,\ldots,n$ by the Dicke isometry in the input frame,
and replace the part above level $n$ by the pole state to make a channel
$\mathcal E_n$. Write $\mathcal B_n=\mathcal N_p^{\otimes n}\mathcal E_n$.
For fixed $\alpha$, the encoded coherent projector is $o(1)$ in trace norm
from the product of $n$ copies of
$(|0\rangle+\alpha|1\rangle/\sqrt n)/\sqrt{1+|\alpha|^2/n}$ in the input
frame. The binomial Dicke coefficients converge entrywise to their
coherent-state values, and the norm-one coefficient vectors then converge
in norm. This is the same input approximation as in
[2026-12-01-codex-oscillator-transfer.md](2026-12-01-codex-oscillator-transfer.md).

Put $m_\alpha=(2\Re\alpha,2\Im\alpha)^{\mathsf T}$. The output of one
copy has Bloch vector
$$
r e' + \frac{(ab/r) (m_\alpha)_1 w_1
          + a(m_\alpha)_2 w_2 + d(m_\alpha)_1 e'}{\sqrt n}
          +O(n^{-1}).
$$
In the parametrization of Guță, Janssens and Kahn [1, Eq. (3.2)], take
$\mu=(1+r)/2$. The local eigenvalue parameter $u_{n,z}$ converges to
$d(m_\alpha)_1/2$. Indeed, the Bloch length is
$r+d(m_\alpha)_1/\sqrt n+O(n^{-1})$. Use the actual azimuth and
$\sqrt n$ times half the polar angle as the magnitude of the local
rotation parameter. The limiting displacement parameter
$-u_{n,y}+i u_{n,x}$ before the factor $\sqrt r$ in their Eq. (3.6) is
$((ab/r)(m_\alpha)_1+i a(m_\alpha)_2)/(2r)$. These actual rotation and
eigenvalue parameters stay bounded, so the uniform two-way
approximation in [1, Thm. 3.1] applies.

The oscillator limit is a displaced thermal state of covariance
$r^{-1}I_2$. Rescale the classical variable in [1, Eq. (3.3)] by 2.
Its limit then has mean $d(m_\alpha)_1$ and variance
$4\mu(1-\mu)=1-r^2$. The oscillator and the real variable are independent
on a coherent input. Thus the joint limiting state has mean $Xm_\alpha$
and covariance $D=\operatorname{diag}(r^{-1},r^{-1},1-r^2)$.

For clarity, the state convergence gives a channel on arbitrary inputs.
Let $T_n,S_n$ be the channels in [1], including the change of classical
units. The span of coherent projectors is dense in trace class because
a bounded operator with zero diagonal coherent-state expectations has
every Fock matrix entry zero. The mixed derivatives of
$e^{|\alpha|^2}\langle\alpha|A|\alpha\rangle$ at zero extract those
entries. Contractivity and completeness extend the pointwise limit of
$T_n\mathcal B_n$ from this span to all trace-class inputs, and the
extension is CPTP by convergence on matrix entries with a finite
reference. The Weyl characteristic function of its action on a coherent
input is the Gaussian function with mean $Xm_\alpha$ and covariance $D$.
A coherent input has covariance $I_2$, so the unique extension of these
characteristic functions by linearity is the Gaussian channel with
$Y=D-XX^{\mathsf T}$. Here the output commutation matrix is
$\Omega\oplus 0$, with $\Omega=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$
and with the same covariance convention on both sides.

On each coherent projector $A$, the two-way approximation and norm
continuity in the limiting displacement and classical mean give
$$
\|T_n\mathcal B_n(A)-\mathcal G_{p,\theta}(A)\|_1\longrightarrow 0,
\qquad
\|\mathcal B_n(A)-S_n\mathcal G_{p,\theta}(A)\|_1\longrightarrow 0.
$$
Density and contractivity also extend the second convergence to arbitrary
trace-class inputs. The hybrid output trace norm is the integrated trace
norm on its operator-valued density. Both convergences are uniform on
states supported at a fixed cutoff, even after tensoring with a fixed
reference. Expand in the finitely many matrix units of the input and
reference spaces to see this. For a fixed product of embeddings, telescope
the channel differences on the corresponding finite product of matrix
units and use contractivity on the other factors.

For a purification with finite reference $R$, write coherent information
as $-S(R|B)$ or $-S(R|BF)$ for hybrid conditioning. For the latter, the
conditional entropy is the average of $S(R|B)$ in the conditional
states given the classical outcome $F$. Winter's bound [2, Lemma 2] is
uniform for fixed $\dim R$. It also applies to the hybrid conditioning by
taking nested finite partitions of the classical outcome, since the
coarse-grained deviations are bounded by the original trace norm and
conditional entropy converges to its average. Applying data processing
in both directions and using a reference of dimension equal to the
cutoff subspace proves the claimed convergence.

### 2. Symmetric extension with a shared outcome

Write $u=ab/r^{3/2}$, $v=a/\sqrt r$, $C=1-r^2$, and $f=C-d^2$.
The Gaussian channel complete-positivity criterion with a commuting
classical output is
$$
Y+i(\Omega_{\rm out}-X\Omega_{\rm in}X^{\mathsf T})\succeq 0
$$
in the above covariance units, by the Gaussian case of [3, Prop. 24].
Consider a proposed extension with a mode $B_+$ of gain
$\sqrt 2\operatorname{diag}(u,v)$, the same classical output $F$ of
gain $(d,0)$, and an independent squeezed vacuum mode $B_-$ of covariance
$\operatorname{diag}(s,1/s)$. Mix $B_+,B_-$ on the balanced beam splitter
to give $B_1,B_2$, retaining $F$. The required added covariance on
$(B_+,F)$ has quantum block
$2Y_{BB}-\operatorname{diag}(s,1/s)$, cross block $\sqrt 2 Y_{BF}$, and
classical variance $f$. This gives $(B_i,F)$ the gain and noise of
$\mathcal G_{p,\theta}$ for each $i$. Swapping $B_1,B_2$ changes only the
sign on $B_-$, under which the squeezed vacuum is invariant.

In the positivity matrix of $(B_+,F)$, the $qF$ and $kF$ entries are
$-\sqrt 2 u d$ and $i\sqrt 2 v d$, respectively. The $qk$ entry is
$i(1-2uv)$. For $f>0$, the Schur complement of its $F$ block is
$$
\begin{pmatrix} L_q-s & i(1-2z)\\ -i(1-2z)&L_k-1/s\end{pmatrix},
\quad
L_q=2(1/r-u^2 C/f),\quad L_k=2(1/r-v^2 C/f),\quad z=uvC/f.
$$
For $L_q,L_k>0$, choose $s=\sqrt{L_q/L_k}$. The matrix is positive
semidefinite if $\sqrt{L_q L_k}\ge 1+|1-2z|=2\max(z,1-z)$.

To verify this inequality, write $t=r^2$, $m=a^2$, $\ell=b^2$. Then
$$
d^2=(m-t)(t-\ell)/t,\qquad
f=1-m-\ell+m\ell/t\ge 1-m>0 .
$$
The desired comparisons follow from the exact identities
$$
\begin{aligned}
\frac{L_q L_k}{4}-z^2
 &= \frac{1-2m-\ell+mt+m\ell}{tf},\\
\frac{L_q L_k}{4}-(1-z)^2
 &= \frac{C(1-b)(1+b-2m)}{tf}.
\end{aligned}
$$
The first numerator is
$(1-\ell)(1-2m)+m(m-\ell)\sin^2\theta$, so it is nonnegative
under (1). Equivalently, $f\ge m(1+\ell/t)C$.
This last inequality gives $L_q,L_k>0$ because it bounds the sum of the
two positive terms being subtracted from $1/r$ in their definitions
by $1/r$. The second numerator is nonnegative since $1+b=2a$ and
$0<a<1$. These inequalities hold at equality in (1) as well.
The classical variance on a coherent input is $C>0$, so the
constructed Gaussian output has a density in the classical coordinate.
Linearity and trace-norm contractivity extend this property from coherent
projectors to all trace-class inputs.

For each outcome $F$, weak monotonicity gives
$S(R|B_1)+S(R|B_2)\ge0$ in the conditional tripartite state.
This entropy inequality for finite $R$ extends to the oscillator outputs
by trace-norm approximation on finite truncations. Averaging and using
the two identical marginals gives $S(R|BF)\ge0$. The construction
tensorizes with one shared classical outcome per use, so the conclusion
holds for joint inputs. In particular a decoder on either marginal cannot
produce coherent information approaching that of high-fidelity
transmission of a qubit, by data processing and continuity with a
two-dimensional reference. This proves the capacity claim.
At the equator, the first numerator reduces to
$(1-m)(1-m-\ell)=(1-m)(1-p)(5p-1)$. For $p\ge1-1/\sqrt 2$ its
value at $\theta=0$ is already nonnegative. For $p=13/50$,
$(1-\ell)(2m-1)/(m(m-\ell))=952/2257$.

## Verification

The conclusions apply to oscillator limits and to coherent information
in the limit of bounded-excitation Dicke embeddings. The distinction
matters when the limit is zero, because small positive values at finite
blocklength are then still possible. For a fixed cutoff, uniformity in
Claim 1 allows the codeword coefficients to vary with blocklength.

I checked the novelty against the three previous attempts below, the
depolarizing-channel oscillator theorem of Ahmed et al. [4], and the
Gaussian extendibility and hybrid-channel literature [3, 5].
Searches included “two Pauli quantum capacity symmetric Dicke spin codes
Gaussian local asymptotic normality tilted pole oscillator classical flag”
and “quantum local asymptotic normality limiting channel Pauli noise tilted
coherent spin Gaussian broadcasting classical outcome.” The sources give
the statistical limit and complete-positivity tools. I did not find
the tilted two-Pauli channel with its outcome retained or the angular
criterion (1) in those sources. This attempt has yet to receive an
independent review.

## Dead ends

The proof for the $Y$ pole in the oscillator-transfer attempt can discard
the classical outcome because its limiting distribution is independent
of the input. At intermediate angles, the radial change is of order
$n^{-1/2}$ and the limiting classical mean depends on the input. Bounding
only the oscillator marginal there would leave out part of the receiver
output. A direct Gaussian postprocessing from the $Y$-pole oscillator
with the same input coordinates also fails. Matching gains forces its
noise in the second quadrature to be zero while the commutation defect
between the quantum output quadratures is $1-b^2/r^2>0$. The corresponding
principal minor violates complete positivity.

### Rank-three search at the $Y$ pole

The earlier curvature attempt left the proposed falsification point $p=0.260$
open. I ran a bounded continuation check from its stored $p=0.256$ rank-three
state. The check dephases the state between photon-number residues modulo 3,
keeps the three largest eigenpairs, and optimizes their amplitudes within
the corresponding residues. It uses the phase-insensitive channel and
entropy derivative in the earlier attempt. The joint state with the reference
is block diagonal in output photon number minus the input residue indexed by
the reference, modulo 3. The script checks its blockwise entropy and
gradient against the full calculation at the initial point.

Run from the repository root with NumPy and SciPy installed. I used
NumPy 2.5.5 and SciPy 1.18.1 with one OpenBLAS thread.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B attempts/quantum-capacity-two-pauli/code/tilted-oscillator/search_y_pole.py
```

The run used input levels $0$ through $M$ for $M=72,102$, output levels
$0$ through $M+64$, and 70 L-BFGS iterations at each of $p=0.257,0.260$.
The final floating-point coherent information was about $-1.6\times10^{-7}$
bits at $p=0.257$ and $-1.0\times10^{-6}$ bits at $p=0.260$ for both cutoffs.
The absolute trace residual was below $3\times10^{-13}$ in all runs.
The numerical conclusion is limited to these runs at the $Y$ pole with
one starting point, one symmetry class and rank, and one optimization budget.

## References

- [2026-11-30-claude-opus-5-5-symmetric-rank2.md](2026-11-30-claude-opus-5-5-symmetric-rank2.md).
- [2026-12-01-claude-opus-5-5-curvature.md](2026-12-01-claude-opus-5-5-curvature.md).
- [2026-12-01-codex-oscillator-transfer.md](2026-12-01-codex-oscillator-transfer.md).
- [1] M. Guță, B. Janssens, and J. Kahn, “Optimal estimation of qubit states with continuous time measurements,” [arXiv:quant-ph/0608074](https://arxiv.org/abs/quant-ph/0608074), Thm. 3.1.
- [2] A. Winter, “Tight uniform continuity bounds for quantum entropies,” [arXiv:1507.07775](https://arxiv.org/abs/1507.07775), Lemma 2.
- [3] L. Dammeier and R. F. Werner, “Quantum-Classical Hybrid Systems and their Quasifree Transformations,” [arXiv:2208.05020](https://arxiv.org/abs/2208.05020), Prop. 24.
- [4] R. G. Ahmed et al., “A depolarizing choir sings in Gaussian harmony,” [arXiv:2609.39747](https://arxiv.org/abs/2609.39747).
- [5] L. Lami et al., “Extendibility of bosonic Gaussian states,” [arXiv:1904.02692](https://arxiv.org/abs/1904.02692).
