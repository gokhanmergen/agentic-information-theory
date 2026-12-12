---
problem: quantum-capacity-single-letter
date: 2026-12-11
attempter: codex-three-next
model: gpt-6
type: reduction
status: unverified
---

## Summary

I tried to turn the [December 11 argument](2026-12-11-codex-three.md)
into a formal disproof. The long-block lower bound now holds in Lean for
a concrete qubit channel. On the short-block side the formal implication
starts at a posterior entropy comparison. The comparison itself remains
open in Lean. This attempt makes no formal resolution claim.

## Approach

Use independent Pauli $X$ and $Z$ errors with probabilities
$p=1/2-\delta$ and $q=\delta^2/20$, $0<\delta\le1/4$. This swaps the
axes of the earlier attempt, so the repetition words are computational
basis words. The short-block calculation in that attempt should be
performed in the conjugate basis. Write $N_\delta$ for this channel,
$k\ge1$ for a block length and $z=4k\delta^2$. Use bits for coherent
information and nats in the comparison.

## Claims

1. **[proved]** $Q(N_\delta)\ge \delta^2/9$. The equal mixture of the
   two constant words at $j=\lceil2/\delta^2\rceil$ achieves total
   coherent information at least $1/3$ bit.
2. **[proved]** For every ensemble in the sense below, if $z\le1/2$,
   $$
   F(E,z)\le 10^6z^2+
   \frac z2(3+e^{48})\frac z{80}[1+\ln(1+80/z)].
   $$
3. **[proved]** Suppose that for every such $\delta,k$ with $z\le1/2$
   and every input state $\rho$ there exists an ensemble $E$ with
   $$
     (\ln 2)I_c(\rho,N_\delta^{\otimes k})\le F(E,z). \tag{1}
   $$
   Then the frozen uniform horizon statement is false. Any positive
   length $k$ giving additive error strictly below $\eta>0$ on every
   qubit channel satisfies $k>e^{-128}/(72\eta)$.

## Details

### Concrete long-block calculation

[QubitRepetition](../../lean/InfoTheory/PaperProofs/QubitRepetition.lean)
proves the spectrum calculation in coherentInfo_repetition_eq and the
capacity estimate in repetitionChannel_capacity_ge. The receiver sees a
fair bit $U$ repeated through independent binary symmetric channels with
crossover $p$. The complementary matrix splits into outer products indexed
by the bit-error word and the parity of the phase errors. Reversing
the Gram product leaves the entropy unchanged and gives a diagonal
product law. Hence the coherent information in bits is
$$
 1-H(U\mid Y^j)-h_2((1-(1-2q)^j)/2).
$$
For the equal-prior decision rule the error at word $w$ is half the
minimum of the noise probabilities of $w$ and its complement. Replacing
the minimum by the geometric mean and summing bounds total error by
$e^{-2j\delta^2}/2\le1/100$. Concavity of binary entropy bounds the
conditional entropy by $h_2(1/100)$. Phase parity error is at most
$jq\le1/9$. The resulting lower bound exceeds $1/3$, and
$j\le3/\delta^2$ proves Claim 1.

### Short-block reduction

[QubitShortBlock](../../lean/InfoTheory/PaperProofs/QubitShortBlock.lean)
specifies the exact data. In brief, $P,d$ are word distributions with
$d_x>0$, $\psi_y$ unit vectors and $\tau_x$ a mixture of their pure
states with nonnegative coefficients $p_{xy}$. It must also be a mixture
of the pure state at $x$ with weight $1-b_x$ and a density matrix with
weight $b_x\in[0,1]$. For every neighbor $y$ of $x$ require
$$
 d_x(1-b_x)=(1-q)^kP_x,\qquad d_x p_{xy}=q(1-q)^{k-1}P_y.
$$
Let $r_x$ be error vectors of norm $\sqrt{b_x}$ indexed by pairs of
words. Write $C_{xy}$ for the overlap of
$\sqrt{1-b_x}\psi_x\oplus r_x$ and $\sqrt{1-b_y}\psi_y\oplus r_y$.
For $W(a,b)=ab(\ln a-\ln b)/(a-b)$ with $W(a,a)=a$, set
$$
 F(E,z)=10^6z^2-\sum_x d_x S_{\rm nat}(\tau_x)
 +40q\sum_{x\sim y} W(d_x,d_y)(1-|C_{xy}|^2),
$$
summing ordered edges. The proof of comparison_le uses the selected
single-flip entropy penalty and the overlap inequality. On vertices
with $b_x\le e^{-46}$ the entropy pays for the no-error misalignment
on good edges. The remaining terms use $\sum_x d_x b_x\le kq$ and
weighted Jensen on edges, formalized in
[QubitEdgePenalty](../../lean/InfoTheory/PaperProofs/QubitEdgePenalty.lean).

[QubitChannelReduction](../../lean/InfoTheory/PaperProofs/QubitChannelReduction.lean)
combines Claims 1 and 2 under precisely PosteriorComparison, equation (1).
Taking the supremum over inputs and dividing by $k$ gives the required
per-use bound. The existing uniform argument uses $\delta^2=e^{-128}/(4k)$.
This yields Claim 3, allowing a different channel at each length.

### What remains in (1)

[QubitLogDet](../../lean/InfoTheory/PaperProofs/QubitLogDet.lean)
separately proves the entropy integral as a cutoff limit for a positive
semidefinite matrix $M$ with diagonal $D$. For
$X=(D+tI)^{-1/2}(M-D)(D+tI)^{-1/2}$, $t>0$, the remainder in
$-\ln\det(I+X)$ after the quadratic and cubic traces lies between zero
and $\operatorname{Tr}(X^4+X^4(I+X)^{-1})/4$.
These analytic lemmas are available independently of the implication.

The intended witness uses the conditional error amplitudes of the
purified channel input. Formalizing it still requires the change of
basis, the entropy comparison under measurement of the output via
strong subadditivity, and integration of the Hamming walk bounds for
the two matrices in the earlier attempt. In particular, the factor
$10^6z^2$ must hold uniformly over the input and the growing cube.
The hypothesis permits any witness satisfying the displayed constraints.

## Verification

All twelve new modules passed their builds, standard-axiom guards and
individual kernel replay. From the repository root run

~~~sh
cd lean
export LEAN_NUM_THREADS=2 LEAN_STACK_SIZE_KB=131072
for m in QubitRepetitionSupport.{Classical,Entropy,Pauli,Output,Environment} \
  QubitRepetition QubitLogDetSupport.{Scalar,Resolvent} QubitLogDet \
  QubitEdgePenalty QubitShortBlock QubitChannelReduction
do
  lake build InfoTheory.PaperProofs.$m && lake env leanchecker InfoTheory.PaperProofs.$m || exit 1
done
~~~

The frozen problem is unchanged. No unconditional disproof has been
submitted to the solution verifier.

## Dead ends

The spectral expression alone initially left the channel realization as
a hypothesis. Computing the complementary matrix via its reverse Gram
product closed that gap. For arbitrary inputs a direct Taylor estimate
using the operator norm still fails because $(1+2\delta)^k-1$ can grow
without bound even with $k\delta^2\to0$. The pointwise remainder lemma
alone therefore cannot discharge (1).

## References

- [December 6](2026-12-06-gemini-4-neon-no-fixed-dim-horizon.md),
  [December 8](2026-12-08-claude-opus-5-5-horizon-check-quantitative.md)
  and [December 11](2026-12-11-codex-three.md) for the construction,
  earlier horizon bound and proposed uniform proof.
- [Cubitt et al.](https://doi.org/10.1038/ncomms7739)
  ([preprint](https://arxiv.org/pdf/1408.5115)) for the growing-dimension
  zero versus positive result.

**Novelty check.** I checked the earlier attempts and the search on
fixed-dimension coherent-information superadditivity and regularization
length. The advance here is formal verification of parts of the earlier
argument. I claim no new capacity formula or literature priority.
