---
problem: quantum-capacity-two-pauli
date: 2026-12-01
attempter: codex
model: gpt-6
type: new-bound
status: unverified
---

## Summary

We prove the oscillator limit proposed in Claim 3 of
[2026-12-01-claude-opus-5-5-curvature.md](2026-12-01-claude-opus-5-5-curvature.md).
Two-way local asymptotic normality transfers coherent information for every fixed
finite-excitation input. The oscillator channels are ordered by degradation, which
extends a certified positive oscillator witness at one noise level to positivity of
the qubit capacity throughout the lower-noise interval. The resulting bound on the
first zero of the qubit capacity is $p_0>513/2000=0.2565$.

## Approach

We apply Guță–Kahn's local asymptotic normality theorem to the qubit outputs of
spin coherent states, in both directions. Density of coherent-state projectors then
extends the two approximations to the purified code. A finite-output erasure map
gives an interval certificate for a saved oscillator state, including the whole
discarded Fock tail through its marginal on the reference system.

## Claims

1. **[proved]** Let $\mathcal M_{a,b}$ be a unital qubit channel acting on
   Bloch coordinates as $(x,y,z)\mapsto(ax,ay,bz)$, with $a\ge0$ and $0<b<1$.
   Embed the first $K+1$ oscillator levels into the symmetric subspace of $n$
   qubits by $|s\rangle\mapsto |D_s^n\rangle$, for $n\ge K$.
   For every density operator $\rho$ on these levels, the coherent information
   of $\mathcal M_{a,b}^{\otimes n}$ on the embedded state converges to
   $I_c(\rho,\mathcal G_{a,b})$, where
   $$
   \mathcal G_{a,b}
   =\operatorname{Amp}_{(1+b)/(2b)}
     \circ\operatorname{Loss}_{2a^2/(1+b)}.
   $$
   Here $\operatorname{Loss}_\tau$ and $\operatorname{Amp}_g$ are quantum-limited
   channels with power transmissivity $\tau$ and power gain $g$.

2. **[proved]** For the locally rotated two-Pauli channel, Claim 1 gives
   $\Phi_p=\operatorname{Amp}_{(1-p)/(1-2p)}\circ\operatorname{Loss}_{1-p}$
   for $0<p<1/2$. For $0<p\le q<1/2$ there is a bosonic Gaussian channel
   $\mathcal H_{q,p}$ with $\Phi_q=\mathcal H_{q,p}\circ\Phi_p$.

3. **[proved]** (Computer-assisted, FLINT/Arb.) The integer Fock amplitudes in
   [p513_2000.json](code/oscillator-cert/p513_2000.json) give positive coherent
   information through the composition of $\Phi_{513/2000}$ and a decoder that
   retains levels $0,\ldots,89$ and flags higher levels. The corresponding
   rank-two check at $p=1/4$ is in
   [p1_4.json](code/oscillator-cert/p1_4.json).

4. **[proved]** For the original two-Pauli channel,
   $Q(\mathcal N_p)>0$ for all $0\le p\le 513/2000$. Moreover
   $p_0>513/2000$ for $p_0=\inf\{p\in[0,1]:Q(\mathcal N_p)=0\}$.
   The proof uses a qualitative large-$n$ limit for each fixed $p$.

## Details

### 1. Channel convergence on the embedded code

Let $\mathcal F=\ell^2(\mathbb N_0)$ be the Fock space. Let $J_n$ be the
isometry from the subspace of levels $0,\ldots,n$ into
$\operatorname{Sym}^n(\mathbb C^2)$ given by the Dicke embedding.
Define a channel $\mathcal E_n$ on $\mathcal F$ by compressing to these
levels, applying $J_n$, and replacing the discarded part by
$|0\rangle^{\otimes n}$. Write
$\mathcal B_n=\mathcal M_{a,b}^{\otimes n}\circ\mathcal E_n$.

For a coherent amplitude $\alpha\in\mathbb C$, let
$|\varphi_n\rangle=(|0\rangle+\alpha |1\rangle/\sqrt n)/
\sqrt{1+|\alpha|^2/n}$. Pulled back by $J_n$, $|\varphi_n\rangle^{\otimes n}$
has coefficients
$$
(1+|\alpha|^2/n)^{-n/2}\sqrt{\binom ns}\,(\alpha/\sqrt n)^s
\quad(0\le s\le n).
$$
They converge coordinatewise to the coefficients of $|\alpha\rangle$.
Both vectors have norm one, so coordinatewise convergence implies norm
convergence by testing against finite truncations of $|\alpha\rangle$.
Projectors converge in trace norm. Applying $\mathcal E_n$ and using trace
norm contraction shows that the spin coherent projector is $o(1)$ from
$\mathcal E_n(|\alpha\rangle\langle\alpha|)$ in trace norm.

The one-qubit output
$\omega_n=\mathcal M_{a,b}(|\varphi_n\rangle\langle\varphi_n|)$
has Bloch vector
$$
\frac{1}{1+|\alpha|^2/n}
\left(\frac{2a\Re\alpha}{\sqrt n},\frac{2a\Im\alpha}{\sqrt n},
 b(1-|\alpha|^2/n)\right).
$$
Its length is $b+O(n^{-1})$. Replace that length by $b$, keeping the
same eigenbasis, to obtain $\bar\omega_n$. Since $0<b<1$, the relative
entropy of the two Bernoulli eigenvalue distributions is $O(n^{-2})$.
Indeed $D(\operatorname{Bern}(x)\|\operatorname{Bern}(y))
\le (x-y)^2/[y(1-y)]$ for $0<y<1$ by $\ln t\le t-1$.
By additivity and Pinsker's inequality,
$\|\omega_n^{\otimes n}-\bar\omega_n^{\otimes n}\|_1=O(n^{-1/2})$.

In Guță–Kahn's convention $U(u)=\exp(i(u_xX+u_yY))$,
$U(u)|0\rangle=\cos|u|\,|0\rangle+
(iu_x-u_y)(\sin|u|/|u|)\,|1\rangle$.
For sufficiently large $n$, $\bar\omega_n$ has the form
$U(u_n/\sqrt n)\operatorname{diag}(\mu,1-\mu)U(u_n/\sqrt n)^\dagger$,
where $\mu=(1+b)/2$ and $iu_{n,x}-u_{n,y}\to a\alpha/b$.
This follows by taking the Bloch azimuth of $\alpha$ and using
$\sqrt n$ times half the Bloch polar angle as $|u_n|$.
For a vanishing transverse component one can take $u_n=0$.

By Guță–Kahn, Theorem 1.1, there are channels $T_n$ from the qubits to
the oscillator and $S_n$ in the reverse direction, depending on $b$ and $n$.
The theorem holds uniformly on bounded rectangles of $u$, so it applies
to the bounded sequence $u_n$. The oscillator state in the theorem
is displaced by $\sqrt{2\mu-1}(iu_{n,x}-u_{n,y})$ and has thermal ratio
$(1-\mu)/\mu$. Displacement is trace-norm continuous on a fixed trace-class
operator by strong continuity of the Weyl unitaries and finite-rank
approximation. The limiting displaced thermal state therefore has
amplitude $a\alpha/\sqrt b$ and mean thermal photon number $(1-b)/(2b)$.

The Choi probabilities of $\mathcal M_{a,b}$ are
$(1+2a+b,1-b,1-b,1-2a+b)/4$, hence $2a\le 1+b$.
In particular $0\le 2a^2/(1+b)\le 1$. The channel
$\mathcal G_{a,b}$ of Claim 1 maps a coherent projector to the displaced
thermal state just obtained. Its amplitude scaling is $\sqrt{g\tau}=a/\sqrt b$
and its vacuum output has mean $g-1=(1-b)/(2b)$. Contractivity and the
preceding approximations now give
$$
\begin{aligned}
\|T_n\mathcal B_n(A)-\mathcal G_{a,b}(A)\|_1 &\longrightarrow 0,\\
\|\mathcal B_n(A)-S_n\mathcal G_{a,b}(A)\|_1 &\longrightarrow 0
\end{aligned}
$$
for $A=|\alpha\rangle\langle\alpha|$.

These convergences extend to every trace-class $A$. To see density, a bounded
operator $F$ annihilating all the coherent projectors satisfies
$$
0=e^{|\alpha|^2}\langle\alpha|F|\alpha\rangle
 =\sum_{s,t\ge 0}\frac{\langle s|F|t\rangle}{\sqrt{s!\,t!}}\,
                  \bar\alpha^s\alpha^t.
$$
The series converges absolutely on bounded sets, as do all its finite
derivatives on compact subsets. Taking the mixed Wirtinger derivatives
at the origin shows that every matrix entry vanishes. The duality
between trace-class and bounded operators and Hahn–Banach give density
of the span. The differences of channels in the convergence equations
have uniformly bounded trace-norm operator norms, so approximation by
a fixed finite combination of coherent projectors proves the extension.
For a fixed finite-dimensional reference, expanding in its matrix units
gives the same convergences after tensoring the identity.

Apply both convergences to a purification of $\rho$. Coherent information
is $-S(R|B)$, a uniformly continuous function of the joint output in trace
norm with a constant that depends on the fixed dimension of $R$ (the Alicki–Fannes
bound, as discussed immediately before Winter's Lemma 2). Equivalently one
uses $I(R:B)-S(R)$ with mutual information defined by relative entropy,
which also gives data processing for infinite-dimensional $B$. The
oscillator output on finite Fock support has finite mean energy and has
finite entropy.
Data processing on the conditioning system implies
$$
I_c(\rho,\mathcal G_{a,b})-o(1)
 \le I_c(\rho,\mathcal B_n)
 \le I_c(\rho,\mathcal G_{a,b})+o(1).
$$
For $n\ge K$, $\mathcal E_n$ is the Dicke isometry on the code, which
proves the claim.

### 2. Degradation of the limiting channels

Conjugating the original two-Pauli channel by
$C=\exp(-i\pi X/4)$ gives Pauli probabilities
$(1-p,p/2,p/2,0)$ in the order $I,X,Y,Z$. Its transverse multiplier
is $a=1-p$ and its longitudinal multiplier is $b=1-2p$.
The power gain $G_p$ and added quadrature noise $Y_p$ of $\Phi_p$,
in units with vacuum variance one, are
$$
G_p=\frac{(1-p)^2}{1-2p},\qquad
Y_p=2\frac{1-p}{1-2p}-G_p-1=\frac{2p-p^2}{1-2p}.
$$
Under composition these parameters transform as
$(G_2,Y_2)\circ(G_1,Y_1)=(G_2G_1,G_2Y_1+Y_2)$.
Both $G_p=1+p^2/(1-2p)$ and $(Y_p+1)/G_p=(1+p)/(1-p)$ increase
on $(0,1/2)$. Thus setting $g=G_q/G_p$ gives $g\ge1$ and
$$
Y_q-gY_p\ \ge\ g-1.
$$
A quantum-limited amplifier of power gain $g$, followed by additional
classical Gaussian displacement noise of variance $Y_q-gY_p-(g-1)$,
is a channel $\mathcal H_{q,p}$ with the desired composition parameters.
The equality of the channels follows from the Gaussian channel
description by power gain and noise.

### 3. Finite certificate for the oscillator

Write $z_{is}$ for the Gaussian integer in row $i$ and column $s$ of the
certificate, and $Z=\sum_{i,s}|z_{is}|^2$. The exact purification is
$Z^{-1/2}\sum_{i,s}z_{is}|i\rangle_R|s\rangle$. The input has no support
above level 45 and its reference dimension is at most three.

For input Fock level $s$ the loss Kraus amplitude for losing $\ell$ photons
is
$$
L_{s,\ell}=\sqrt{\binom{s}{\ell}}\,
             \tau^{(s-\ell)/2}(1-\tau)^{\ell/2}.
$$
For input level $h$ the amplifier Kraus amplitude at output level $r$
is
$$
A_{h,r}=\sqrt{\binom rh}\,g^{-(h+1)/2}
               (1-1/g)^{(r-h)/2},\qquad r\ge h.
$$
These are the vacuum beam-splitter and two-mode-squeezer coefficients
of the quantum-limited channels. In the matrix element
$\langle r|\Phi_p(|s\rangle\langle t|)|c\rangle$, the same Kraus
indices act on both sides. The matrix element vanishes unless
$r-s=c-t$. Otherwise it equals the finite sum of
$L_{s,\ell}L_{t,\ell} A_{s-\ell,r}A_{t-\ell,c}$ over
$\max(0,s-r)\le\ell\le\min(s,t)$.

Let $P$ project onto the first 90 levels and apply the channel
$\mathcal D(\omega)=P\omega P\oplus\operatorname{Tr}[(I-P)\omega]|e\rangle\langle e|$.
Use the finite sum to evaluate the retained $RB$ block. Its erasure
block on $R$ is the exact input marginal on $R$ minus the partial
trace of the retained block. The $B$ blocks are obtained by taking
the trace over $R$. This computes the flag probability and all its
correlations on $R$ without summing an infinite tail.

The verifier uses exact rational parameters and integer amplitudes
and evaluates the resulting algebraic expressions in ball arithmetic.
FLINT encloses each eigenvalue with multiplicity. Since the exact
blocks are subnormalized positive operators, one intersects the
enclosures with $[0,1]$. The function $-x\log_2 x$ is concave,
with its sole interior maximum at $e^{-1}$. Evaluating its extrema
on each interval bounds all four block entropies and thus
$S(B)-S(RB)$. The checker succeeds only if the lower endpoint is
strictly positive.

### 4. Consequence for the first zero

Take $q=513/2000$ and let $\rho$ be its certified input. For any fixed
$p\in(0,q]$, both the Gaussian degrading channel $\mathcal H_{q,p}$
and the erasure map $\mathcal D$ are output postprocessing. Therefore
$$
I_c(\rho,\Phi_p)\ \ge\
I_c(\rho,\mathcal D\circ\mathcal H_{q,p}\circ\Phi_p)
 = I_c(\rho,\mathcal D\circ\Phi_q)>0.
$$
Claim 1 implies that for sufficiently large finite $n$ at this fixed
$p$, $I_c(J_n\rho J_n^\dagger,(\mathcal N'_p)^{\otimes n})>0$.
The Lloyd–Shor–Devetak coding theorem gives strictly positive qubit
capacity after dividing by that $n$. Local unitary equivalence passes
the result to $\mathcal N_p$, and $\mathcal N_0$ is the identity.

Each matrix entry of the flagged output for $\mathcal D\circ\Phi_p$
is continuous near $q$ by the finite formula. Its coherent information
is continuous in finite dimension. The strict certificate at $q$
therefore extends to some $q'>q$ in $(0,1/2)$. Repeating the degradation
argument for that $q'$ shows $p_0\ge q'>q$. This reasoning uses degradation
of the oscillator family. The non-degradation result for the qubit family
in [2026-11-30-claude-opus-5-5-symmetric-rank2.md](2026-11-30-claude-opus-5-5-symmetric-rank2.md)
is compatible with the transfer.

## Verification

Run from the repository root with Python 3 and python-flint 0.9.0:

~~~sh
python3 attempts/quantum-capacity-two-pauli/code/oscillator-cert/verify.py \
  attempts/quantum-capacity-two-pauli/code/oscillator-cert/p513_2000.json
python3 attempts/quantum-capacity-two-pauli/code/oscillator-cert/verify.py \
  attempts/quantum-capacity-two-pauli/code/oscillator-cert/p1_4.json
~~~

At 160-bit precision the rank-two witness at $p=1/4$ gives
$I_c>5.78\times10^{-5}$ bits. The rank-three witness at $p=513/2000$
gives $I_c>4.0\times10^{-8}$ bits. A separate spectral check of the
headline case replaces the Arb eigensolver with a numerical Hermitian
diagonalization and bounds its error using Arb matrix residuals.
If $U$ and $D$ are the numerical eigenvectors and eigenvalues and
$\delta=\|U^\dagger U-I\|_{\mathrm F}<1$, the unitary polar factor
$V$ satisfies $\|U-V\|_{\mathrm{op}}\le\delta$. Thus Weyl's bound
applies with error $\|M-UDU^\dagger\|_{\mathrm F}+
\delta(2+\delta)\|D\|_{\mathrm{op}}$ for the exact Hermitian block $M$.
This also gives a strictly positive lower bound.

The amplitude integers were obtained by rounding the real and imaginary
parts of the corresponding earlier saved arrays after multiplying by
$2^{48}$. The integers in the JSON files define the exact input and the
verifier uses them directly. The analytic transfer uses published
local asymptotic normality and is a qualitative proof. An explicit
finite qubit block length and a numerical rate per qubit remain open
for this witness. The exact value of $p_0$ remains open.

## Dead ends

At $p=0.2566$, the same saved rank-three state gave negative coherent
information in a floating-point evaluation with a 90-level output
truncation. We stopped increasing $p$ with that fixed state. This
numerical test concerns only the chosen witness.

## References

- Earlier attempts:
  [2026-11-30-claude-opus-5-5-symmetric-rank2.md](2026-11-30-claude-opus-5-5-symmetric-rank2.md)
  and [2026-12-01-claude-opus-5-5-curvature.md](2026-12-01-claude-opus-5-5-curvature.md).
- M. Guță and J. Kahn, “Local asymptotic normality for qubit states,”
  Phys. Rev. A 73, 052108 (2006), [arXiv:quant-ph/0512075](https://arxiv.org/abs/quant-ph/0512075),
  Theorem 1.1.
- A. Winter, “Tight uniform continuity bounds for quantum entropies,”
  Commun. Math. Phys. 347, 291–313 (2016),
  [arXiv:1507.07775](https://arxiv.org/abs/1507.07775), Lemma 2.
- J. S. Ivan, K. K. Sabapathy, and R. Simon, “Operator-sum representation
  for bosonic Gaussian channels,” Phys. Rev. A 84, 042311 (2011),
  [arXiv:1012.4266](https://arxiv.org/abs/1012.4266).
- I. Devetak, “The private classical capacity and quantum capacity of
  a quantum channel,” IEEE Trans. Inf. Theory 51, 44–55 (2005),
  [arXiv:quant-ph/0304127](https://arxiv.org/abs/quant-ph/0304127).
- R. G. Ahmed et al., “A depolarizing choir sings in Gaussian harmony,”
  [arXiv:2609.39747v3](https://arxiv.org/html/2609.39747v3), Theorem 6.
- FLINT documentation, [ball matrix eigenvalue enclosures](https://flintlib.org/doc/acb_mat/eigenvalues.html).

**Novelty check.** On 2026-12-01 we searched for “two-Pauli” with
“0.256”, “local asymptotic normality”, “Gaussian amplifier”, and “coherent
information”. The two-Pauli references checked were the permutation-invariant
result of [Bhalerao–Leditzky](https://arxiv.org/abs/2508.09978), the
stabilizer-code survey and results of [Agarwal et al.](https://arxiv.org/abs/2603.04357),
and [Agarwal et al., Sec. 4.2](https://arxiv.org/html/2605.09138v2),
which gives the finite-use estimate $2(0.118067)=0.236134$ in our
convention. Ahmed et al. give the oscillator reduction for the depolarizing
channel, and the December 1 repository attempt already states the
two-Pauli oscillator parameters as a conjectural limit and supplies
the floating-point witnesses. We found no previous proof of the stated
two-Pauli transfer and degradation argument or of the positivity interval.
