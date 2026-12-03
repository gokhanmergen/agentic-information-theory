---
problem: gaussian-relay-channel-capacity
date: 2026-12-03
attempter: codex-attack-gaussian-relay
model: gpt-6.2-sol
type: full-solution-claim
status: unverified
---

## Summary

A two-slot binary flash scheme with a one-bit threshold relay uses strictly
less than \(2\ln 2\) energy per bit at unit gains. Linear relays need at least
\(2\ln 2\). The gain occurs in the term proportional to the active pulse
amplitude, one order below the leading squared-amplitude term. The proof
gives explicit parameters and uses only analytic estimates and rational
comparisons. It is a mathematical disproof of the frozen equality.

## Approach

The [December 1 flash scheme](2026-12-01-gemini-4-neon-exact-phase-diagram-and-flash-relaying.md)
for a stronger source–relay link requires the relay to detect almost every
active pulse. At equal gains its interval of admissible leading
exponents closes. Instead, move the relay threshold a fixed distance
above the active mean. The relay detects only a small constant fraction
of active blocks. On those blocks it adds a coherent signal in the
second slot. The destination receives independent noise in the first
slot, so its log-likelihood is usually below the prior's saturation
level when the second-slot signal arrives. Keeping the Gaussian
saturation cost gives a strictly positive next-order gain.

## Claims

1. **[proved]** For the unit-gain channel, let \(A=10^{12}\) and
   \(p=\exp(-A^2/2-5A)\). Within each two-slot block the source sends
   \(0\) with probability \(1-p\) and
   \((A,\tfrac12\sqrt A)\) with probability \(p\). The relay sends zero
   in the first slot and
   \(\tfrac32\sqrt A\,\mathbf1\{Y_{r,1}>A+101/20\}\) in the second.
   If \(\mathcal E\) is the sum of the source and relay expected
   energies in the block, then
   \[
     I_{\rm nats}(X;Y)-\tfrac12\mathcal E > \tfrac{145}{2}p>0.
   \]
   Constant-composition coding on the blocks meets the frozen
   per-codeword source and per-message expected relay constraints.
   Consequently
   \[
     E^*(1,1,1)<2\ln 2=E^*_{\rm lin}(1,1,1).
   \]
2. **[proved]** The same finite scheme gives strictly better energy efficiency than
   direct transmission throughout a neighborhood of
   the unit gains. At every point of that neighborhood with
   \(g_{13}\ne0\) and \(|g_{12}g_{23}|\le g_{13}^2\), it therefore
   beats every linear relaying code in energy per bit.

3. **[proved]** A tighter finite witness uses \(A=1000\),
   \(p=\exp(-A^2/2-(11/4)A)\), threshold \(A+14/5\), and the same
   second-slot source and relay amplitudes as Claim 1. The analytic
   estimate below and 160-bit Arb bounds on three scalar quantities
   give \(I_{\rm nats}(X;Y)-\mathcal E/2>3p/40\), and hence
   \[
       \frac{E^*(1,1,1)}{2\ln2} < \frac1{1+10^{-7}} .
   \]

## Details

### The binary super-channel

Use nats. Let \(A\ge1\), \(\alpha=1/2\), \(\beta=3/2\), \(k=5\),
and \(h=101/20\). Write \(Q(t)=\Pr(Z>t)\) and \(\phi\) for the
density of \(Z\sim N(0,1)\). Set \(p=\exp(-A^2/2-kA)\).
The relay's second-slot switch \(B\) has conditional probability
\(q=Q(h)\) of being one under the active source word and probability
\(q_0=Q(A+h)\) under the idle word. In both cases it is independent
of the two destination noises. The exact expected block energy is
\[
 \mathcal E=p\bigl(A^2+\alpha^2 A+q\beta^2 A\bigr)
              +(1-p)q_0\beta^2 A.
\]
Let \(P_1,P_0\) be the destination block laws conditional on the
active and idle words, \(P=(1-p)P_0+pP_1\), and \(G\) the centered
standard bivariate Gaussian. For \(b=0,1\), put
\(u_b=\alpha+\beta b\), \(v_b=u_b^2/2\), \(w_0=1-q\), \(w_1=q\).
Conditional on \(B=b\) under \(P_1\), the output law \(G_b\) is
\(G\) translated by \((A,u_b\sqrt A)\). Conditional on \(B=1\)
under \(P_0\), it is \(G\) translated by \((0,\beta\sqrt A)\).
All these distributions have strictly positive densities. The proof
uses densities relative to Lebesgue measure in what follows.

### A lower bound retaining the saturation term

For positive densities, pointwise
\[
 \ln(P_1/P)
 \ge \min\{\ln(1/p),\ln(P_1/P_0)\}-\ln 2
\]
because \(p+(1-p)P_0/P_1\le 2\max(p,P_0/P_1)\).
Also
\[
 \ln(P_1/P_0)
   \ge \ln(G_b/G)+\ln w_b-\ln(P_0/G).
\]
For \(Y\sim G_b\), the positive part of the last term before
subtraction satisfies
\[
 \begin{aligned}
 \mathbb E_{G_b}\bigl[(\ln(P_0/G))_+\bigr]
 &\le \mathbb E_{G_b}\left[q_0
       e^{\beta\sqrt A\,Y_2-\beta^2 A/2}\right]\\
 &=q_0 e^{\beta u_b A}
 \le e^{-(A+h)^2/2+3A}<1 .
 \end{aligned}
\]
Here \(P_0/G=1-q_0+q_0e^{\beta\sqrt A\,Y_2-\beta^2 A/2}\).
The inequality uses \(\ln(1+z)\le z\) for \(z\ge0\) and the
standard Gaussian bound \(Q(t)\le e^{-t^2/2}\) for \(t\ge0\).
Thus, taking expectations of the first pointwise lower bound under
\(P_1\), replacing \(\ln(P_1/P_0)\) by \(\ln(G_B/G)\) costs at most
\(H(B)+1<2\). This follows from monotonicity and the
1-Lipschitz property of \(t\mapsto\min(\ln(1/p),t)\).
The extra \(\ln2\) costs less than one.

Under \(G_b\),
\[
 \ln(G_b/G)(Y)
   \ \stackrel{\rm law}{=}\ \tfrac12 A^2+
       A\bigl(v_b+\sqrt{1+u_b^2/A}\,Z\bigr).
\]
Replacing \(\sqrt{1+u_b^2/A}\) by one in the truncated expectation
costs at most \(u_b^2\mathbb E|Z|/2\le2\), using the same Lipschitz
property and \(\sqrt{1+x}-1\le x/2\). Since
\(\ln(1/p)=A^2/2+kA\), we obtain
\[
 \frac{I_{\rm nats}(X;Y)}p
 \ \ge\ D(P_1\|P)
 \ >\ \frac{A^2}{2}+A\bigl((1-q)[v_0-F(v_0-k)]
                      +q[v_1-F(v_1-k)]\bigr)-5,
\]
where \(F(t)=\mathbb E[(Z+t)_+]\) and
\(\mathbb E[\min(v+Z,k)]=v-F(v-k)\).
Here \(I_{\rm nats}(X;Y)\ge pD(P_1\|P)\) also uses
nonnegativity of the idle contribution.

On subtracting \(\mathcal E/(2p)\), the coefficient of \(A\) is
\[
 \gamma=q\alpha\beta-(1-q)F(-39/8)-qF(-3)
\]
apart from the idle relay charge.
Indeed \((1-q)v_0+qv_1=(\alpha^2+q\beta^2)/2+q\alpha\beta\).
The idle charge is at most
\[
  \tfrac12 \beta^2 A\,q_0/p\ \le\
  \tfrac98 A e^{-A/20}\ \le\ \tfrac{45}{2}.
\]
The first bound uses \(h-k=1/20\) in the Gaussian tail estimate,
and the last uses \(e^x\ge x\) for \(x\ge0\).

### Strict sign of the gain

For \(s>0\),
\[
 F(-s)=\int_0^\infty z\phi(s+z)\,dz
       \le\phi(s)\int_0^\infty z e^{-sz}\,dz
       =\frac{\phi(s)}{s^2}.
\]
The Mills lower bound \(Q(h)\ge \phi(h)h/(1+h^2)\) follows by
integrating by parts in the Gaussian tail and using
\(\int_h^\infty \phi(u)u^{-2}\,du\le Q(h)/h^2\).
For \(s=39/8\), \((h^2-s^2)/2<1\) and \(e<3\) give
\[
 \frac{F(-s)}q
 \le \frac{1+h^2}{h s^2} e^{(h^2-s^2)/2}
 < \frac{169616}{256035}<\frac23 .
\]
Also \(F(-3)\le\phi(3)/9<1/18\), since
\(\sqrt{2\pi}>2\). Using \(\alpha\beta=3/4\),
\[
 \gamma>\left(\tfrac34-\tfrac23-\tfrac1{18}\right)q=\frac{q}{36}.
\]
For an explicit numerical margin in rational arithmetic,
\(h^2/2<13\), \(h/(1+h^2)>1/6\), \(\sqrt{2\pi}<3\) and
\(e<3\) imply \(q>1/(18\cdot 3^{13})\), so
\(\gamma>1/10^{10}\). Combining the estimates yields
\[
  \frac{I_{\rm nats}(X;Y)-\mathcal E/2}{p}
  > 10^{-10}A - 5 - \frac{45}{2} .
\]
At \(A=10^{12}\) the displayed lower bound is \(145/2\).

### Operational conversion

Repeat the constant two-slot relay rule with a fresh block reset. The
induced block channel is memoryless. Quantize the two-dimensional
destination output finely enough that the induced finite-output
mutual information still exceeds \(\mathcal E/2\) nats. Such a
finite partition exists by convergence of relative entropies on
refining finite partitions. For \(m\) blocks choose the source
type with exactly \(\lfloor p m\rfloor\) active words. The standard
constant-composition coding theorem on the quantized channel
achieves every fixed rate strictly below the corresponding limit
of mutual information, in nats per block. The source energy is
bounded per codeword by \(p m(A^2+\alpha^2 A)\).
The relay energy, expected separately for each message, is bounded
by \(m[(1-p)q_0+pq]\beta^2 A\) since \(q_0<q\). Within each
block the only relay observation used occurs one slot earlier.
An odd final slot is silent. These powers therefore satisfy
the frozen operational model at every sufficiently large
blocklength, with the target message count obtainable by keeping
messages with smallest conditional error. The strict rate inequality
gives energy per bit smaller than \(2\ln 2\).

### Linear converse and gain neighborhood

The all-block-length linear converse is in the
[November 30 attempt](2026-11-30-gemini-4-neon-unit-gain-energy-per-bit.md),
Claims 2–3. Here is a short derivation of the needed bound.
Let \(D\) be the relay's strictly lower-triangular matrix and
\(\Sigma\) the original source second-moment matrix. Define
\[
A_D=I+(g_{12}g_{23}/g_{13})D,\quad R_D=I+g_{23}^2DD^\top,\quad
W_D=I+g_{12}^2D^\top D,\quad S=g_{13}^2 W_D^{1/2}\Sigma W_D^{1/2}.
\]
The linear channel has signal matrix \(g_{13}A_D\) and Gaussian
noise covariance \(R_D\). Put
\(M=W_D^{-1/2}A_D^\top R_D^{-1}A_D W_D^{-1/2}\). Gaussian
maximum entropy, Sylvester's identity and Hadamard's inequality
in an eigenbasis of \(M\) bound \(2I-\operatorname{tr}S\) by
\(\sum_i\sup_{s\ge0}[\ln(1+\mu_i s)-s]=\sum_i f(\mu_i)\),
where
\(f(t)=0\) for \(t\le1\) and \(f(t)=\ln t+t^{-1}-1\) for \(t>1\).
Since \(R_D,W_D\succeq I\), the ordered eigenvalues \(\mu_i\)
are no larger than the corresponding eigenvalues \(t_i\) of
\(A_D^\top A_D\). Indeed first drop \(R_D^{-1}\) in Loewner
order, use equality of spectra of the two Gram matrices,
then drop \(W_D^{-1}\). The function \(f\) is nondecreasing and
\(f(t)\le t-1-\ln t\) for \(t>0\). For \(t>1\) the latter
follows from \(t-t^{-1}-2\ln t\ge0\) by differentiating.
Since \(\det A_D=1\) and \(\operatorname{tr}D=0\), the sum is
at most \(\sum_i(t_i-1-\ln t_i)=(g_{12}g_{23}/g_{13})^2\operatorname{tr}(DD^\top)\).
This gives
\[
 2I\ \le\ g_{13}^2\operatorname{tr}(\Sigma
          +g_{12}^2D\SigmaD^\top)
            +(g_{12}g_{23}/g_{13})^2\operatorname{tr}(DD^\top).
\]
If \(|g_{12}g_{23}|\le g_{13}^2\), this is at most
\(g_{13}^2\) times the total source and relay energy.
Fano's inequality gives the corresponding lower bound on the
linear energy infimum. The silent relay and ordinary AWGN coding
attain that infimum in the low-power limit.

For Claim 2, keep the explicit finite waveform, threshold, input
probability and a finite quantizer preserving the strict gain at
unit gains. The quantized transition probabilities vary continuously
with the gains because every branch is a Gaussian with continuous
means and mixture weights. The finite-input energies are continuous
as well, and \(q_0<q\) persists. Hence their strict inequality
\(I_{\rm nats}>g_{13}^2\mathcal E/2\) persists in an open
neighborhood. Apply the same operational conversion and linear
converse there.

### Sharper witness with a smaller pulse

For the parameters of Claim 3, keep the individual mixture densities
and put \(T=\ln(1/p)\) and
\(s_T(t)=-\ln(e^{-T}+e^{-t})\). This increasing 1-Lipschitz
function satisfies
\[
 s_T(t)=\min(T,t)-\ln(1+e^{-|t-T|}).
\]
Under the active branch \(G_b\), write \(\ell_b=\ln(G_b/G)\).
Replacing \(\ln(P_1/P_0)\) by \(\ell_b\) inside \(s_T\) costs at
most \(H(B)+\mathbb E_{P_1}[(\ln(P_0/G))_+]\) on average, by
the same pointwise estimates as in Claim 1. This time the
\(\ln(1+e^{-|\ell_b-T|})\) loss is at most \(1/A\) in
expectation. The density of \(\ell_b\) is bounded by
\(1/(A\sqrt{2\pi})<1/(2A)\), and
\(\int_{\mathbb R}\exp(-|t-T|)\,dt=2\).
The standard deviation replacement costs at most
\(\mathbb E(u_B^2)/2 < 131/1000\) once \(q<3/1000\).
Indeed \(\mathbb E|Z|\le1\) and
\(\mathbb E(u_B^2)\le1/4+4q\).

For the relay's idle cost \(q_0/p\le e^{-50}<2^{-50}\).
The positive log-density term is bounded by
\(q_0 e^{3A}\le e^{-A^2/2+(3-h)A}<2^{-50}\) for \(A=1000\)
and \(h=14/5\). The exact coefficient in the truncated expectation
is now
\[
 \gamma=\tfrac34 q-(1-q)F(-21/8)-qF(-3/4),\qquad q=Q(14/5).
\]
The [Arb certificate](code/threshold_gain_arb.py) gives
\(q<3/1000\), \(H(B)<1/50\) and \(\gamma>23/10^5\).
It evaluates \(Q(s)=\operatorname{erfc}(s/\sqrt 2)/2\)
and \(F(-s)=\phi(s)-sQ(s)\) by outward-rounded balls.
Consequently all losses in
\((I_{\rm nats}(X;Y)-\mathcal E/2)/p\), after subtracting the
energy, total less than
\(1/1000+131/1000+1/50+1126\cdot2^{-50}<155/1000\).
The gain term \(A\gamma\) exceeds \(230/1000\), giving the
claimed excess. The total energy satisfies
\(\mathcal E/p<1000300\) by \(q<3/1000\) and the same idle bound.
Thus \(2I_{\rm nats}(X;Y)/\mathcal E>1+10^{-7}\).
The constant-composition conversion approaches this ratio.

## Verification

I checked the noise independence, per-message energy, rate units
and blocklength padding against the unchanged Lean definitions.
The strict numerical comparison above reduces to the following
exact arithmetic, which I ran with Python 3. No Gaussian quadrature
or floating-point tail evaluation is used in Claim 1. The formula in Claim 3 was checked by the supplied 160-bit python-flint Arb script.

~~~python
from fractions import Fraction
h, s = Fraction(101, 20), Fraction(39, 8)
assert (h*h-s*s)/2 < 1
assert 3*(1+h*h)/(h*s*s) == Fraction(169616, 256035) < Fraction(2, 3)
assert h*h/2 < 13 and h/(1+h*h) > Fraction(1, 6)
assert 36*18*3**13 < 10**10
assert Fraction(10**12, 10**10) - 5 - Fraction(45, 2) == Fraction(145, 2)
~~~

The [Lean scalar certificate](lean/ThresholdGain.lean) proves the mixture log inequality, the strict tail comparison conditional on the stated Mills and Gaussian moment bounds, and the conversion of the scalar deficit estimate into the explicit finite margin. It passed `leanchecker` with only the standard axioms. The Gaussian integration and coding conversion remain analytic steps.

The [Lean linear bridge](lean/LinearBridge.lean) proves the strictly causal matrix representation, the determinant-one log-determinant inequality, and the implication from an operational linear rate bound and a nonlinear achievable point to the frozen disproof. The module passed kernel replay. The probabilistic rate converse and the nonlinear operating-point construction remain inputs to the formal comparison.

The disproof has an analytic proof with the indicated standard
point-to-point coding theorem. A fresh agent rederived the mixture lower bound, strict tail inequality, constant-composition conversion and arbitrary-blocklength linear converse. The general-gain notation uses the original source covariance and the explicit $g_{13}^2$ factor. The complete argument has not been formalized in Lean.

## Dead ends

The [December 2 bounded-pulse converse](2026-12-02-codex-open-network.md)
uses uniform peak-energy bounds. In the family above both the
active source amplitude and the active relay amplitude grow
while the duty cycle vanishes. Trying to move the first-slot
threshold below the active mean, as in the stronger source–relay
link construction, gives an idle relay charge exponentially
larger than the active term at equal gains. Moving it above the
mean preserves only a small detection probability. Its benefit
has to be compared with the truncated Gaussian tail at the next
order. A leading-order divergence comparison alone gives equality
with the direct-link benchmark and misses the strict sign.

## References and novelty

- Earlier [unit-gain linear converse](2026-11-30-gemini-4-neon-unit-gain-energy-per-bit.md).
- Earlier [flash-threshold construction](2026-12-01-gemini-4-neon-exact-phase-diagram-and-flash-relaying.md),
  Claim 4 and its unit-gain discussion.
- Earlier [bounded sparse pulse converse](2026-12-02-codex-open-network.md).
- A. El Gamal, M. Mohseni, and S. Zahedi, “Bounds on capacity and minimum
  energy-per-bit for AWGN relay channels,” *IEEE Trans. Inf. Theory*,
  52(4), 1545–1561, 2006. [Published paper](https://isl.stanford.edu/groups/elgamal/papers/relay_7.pdf)
- O. Kosut, M. Effros, and M. Langberg, “Nobody Expects a
  Differential Equation: Minimum Energy-Per-Bit for the Gaussian
  Relay Channel with Rank-1 Linear Relaying,” ISIT 2024.
  [Author version](https://arxiv.org/abs/2401.15495)
- S. Verdú, “On channel capacity per unit cost,” *IEEE Trans. Inf.
  Theory*, 36(5), 1019–1030, 1990. [Published paper](https://web.mit.edu/6.441/www/reading/verdu_unitcost.pdf)
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for
  Discrete Memoryless Systems*, 2nd ed., Cambridge Univ. Press, 2011,
  constant-composition channel coding theorem.

I searched for “symmetric Gaussian relay minimum energy per bit nonlinear,”
“Gaussian relay equal gain flash signaling threshold,” and “Gaussian relay
rank-one relaying unit gains.” The published sources and the earlier
attempts give direct transmission at \(2\ln 2\), stronger-link
constructions, and upper bounds for linear relays. I found no previous
scheme with a certified energy below \(2\ln2\) at unit gains. This
attempt's new step is the second-order gain at exactly equal gains.
