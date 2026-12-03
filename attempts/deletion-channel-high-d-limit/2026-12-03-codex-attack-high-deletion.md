---
problem: deletion-channel-high-d-limit
date: 2026-12-03
attempter: codex-attack-high-deletion
model: gpt-6.2-sol
type: partial-result
status: unverified
---

## Summary

The Poisson-sampled waveform characterization of the high-deletion coefficient has a maximizing stationary ergodic law on relaxed binary waveforms. This establishes attainment without assuming a renewal model. Separately, the integer certificate in Soysal's quarter-bound preprint implies a strict, quantitative improvement on the reported coefficient by retaining unused logarithm-enclosure margins. I matched the author's finite-block theorem to the existing Lean adapter and identified the remaining local certificate replay.

## Approach

I tried to find a maximizing waveform model for the exact coefficient by taking limits of long block inputs. Weak convergence of laws on pointwise binary paths does not control the ordered sample rows, so I used the weak-star compact closure of binary waveforms and proved row continuity there. For the frozen upper bound, I traced the actual finite-block information theorem through the different channel models and checked whether a sharper coefficient followed from the existing certificate.

## Claims

1. **[proved]** Let $F$ take values in $\{f\in L^\infty(\mathbb R):0\le f\le1\}$, modulo equality almost everywhere. The rate-one Poisson sampler on $[0,T]$ returns the ordered labels, with independent Bernoulli labels of parameter $f(t)$ given $F=f$ and the sample times. Denote the output by $Y_T$. Over laws $\mu$ invariant under every time shift,
   $$
   L=\max_{\mu}\ \lim_{T\to\infty} \frac{I_\mu(F;Y_T)}{T}.
   \tag{1}
   $$
   The maximum is attained by an ergodic law. Pure stationary waveforms built from independent finite-duration blocks approximate the same rate.

2. **[proved]** Under the finite integer predicate of Soysal's Proposition 10.1, the same witness gives, for every $13/20\le d<1$,
   $$
   C(d)\le (1-d)\left(\frac14-\frac{448}{10^{13}}\right).
   \tag{2}
   $$
   The finite-block information bound also holds with the smaller coefficient and the same additive boundary term. Consequently the witness, with the catalog's capacity definition, implies $L\le1/4-448/10^{13}$.

3. **[proved]** The pinned upstream Lean declaration BDCFormal.upper_information_bound has the channel model, units and quantifiers required by the existing catalog adapter. Its theorem is closed upstream. The catalog adapter uses it as a premise, so the present source comparison and the upstream replay report do not constitute a local kernel replay of the closed catalog statement.

## Details

### 1. Attainment in a stationary waveform space

Give the unit interval of $L^\infty(\mathbb R)$ the weak-star topology from the $L^1(\mathbb R)$ pairing. It is compact metrizable by Banach–Alaoglu and separability of $L^1$. Positivity and the upper bound by one are weak-star closed, by testing against nonnegative $L^1$ functions. A fixed time shift acts continuously since it transposes to a translation on $L^1$. The space of stationary probability laws is therefore a closed convex subset of the compact space of probability laws on this waveform space.

For a word $y$ of length $k$, the probability of the row at $f$ is
$$
e^{-T}\int_{0<t_1<\cdots<t_k<T}\prod_{j=1}^k f_{y_j}(t_j)\,dt_1\cdots dt_k,
\qquad f_1=f,\quad f_0=1-f.
$$
For an empty word this is $e^{-T}$. For each $k$, the indicator of the ordered simplex can be approximated in $L^1([0,T]^k)$ by finite sums of indicators of product rectangles. The integral on each rectangle factors into weak-star continuous functionals of $f$. The error over the whole waveform interval is bounded by the $L^1$ approximation error because all factors lie in $[0,1]$. Thus every row coordinate is continuous and the row is well defined for equivalence classes modulo null sets.

The sample count $K_T$ is always $\operatorname{Pois}(T)$. Given a count $k$, the output entropy is at most $k$ bits, for every row and every mixture of rows. Consequently the contribution to the word entropy from counts above $b$ is at most $\sum_{k>b}[-P_k\log_2 P_k+kP_k]$, where $P_k=\Pr(K_T=k)$. This tends to zero independently of the waveform or its prior. Both the entropy of the output mixture and the mean row entropy are continuous as functions of the prior in the weak topology. In particular $V_T(\mu)=I_\mu(F;Y_T)$ is continuous.

The finite-duration capacity $B_T$ from the [waveform comparison](2026-12-02-codex-sync-highd.md) was defined using finite priors on pure waveforms. It also bounds $V_T$ for all relaxed laws. To see this, first approximate arbitrary laws weakly by finite priors. Each relaxed waveform in a finite prior can in turn be approximated weak-star on $[0,T]$ by a pure waveform. In each cell of an equally spaced grid, fill an initial portion with ones of length equal to the integral of $f$ over that cell and put zeros in the rest. Against a continuous test function the discrepancy goes to zero by uniform continuity, since the integrals agree on every cell. Density of continuous tests in $L^1([0,T])$ supplies weak-star approximation. Apply the finite-window continuity just proved.

For a stationary law, marked outputs on disjoint consecutive windows are conditionally independent given $F$. Merging them loses the boundary, so
$$
V_{S+T}(\mu)\le V_S(\mu)+V_T(\mu).
$$
Also $V_r(\mu)\le r$ by conditioning on its independent sample count. To see that $V_T/T$ has a limit as $T\to\infty$, split a long duration into copies of any fixed $S>0$ and a remainder shorter than $S$. This bounds the limsup by $V_S/S$, and the infimum over $S$ is a lower bound by definition. Write this rate as $\mathcal R(\mu)=\inf_{T>0}V_T(\mu)/T$. It is upper semicontinuous as an infimum of continuous functions. It is at most $L$ since $V_T\le B_T$ and $B_T/T\to L$ by the waveform comparison.

For the reverse bound, fix a duration $S$ with a finite pure-waveform prior of information $I_S$ arbitrarily close to $B_S$. Tile the line by blocks of duration $S$ with independent waveforms of that prior and an independent uniform phase in $[0,S)$. The law is stationary, since shifting changes the phase modulo $S$ and reindexes the independent blocks. Conditional on the phase, a window of length $T$ has $T/S+O(1)$ complete blocks and at most two edge fragments. Marking the block outputs makes the information at least the number of complete blocks times $I_S$. The full block waveforms are recoverable from $F$ once the phase is given. Unmarking costs at most the entropy of all the block output counts. Each full count costs $H(\operatorname{Pois}(S))$, and each edge fragment costs at most $\log_2(e(1+S))$ by the geometric maximum-entropy bound at a given mean. Since the phase and $Y_T$ are conditionally independent given $F$, conditioning on the phase gives a valid lower bound on $I(F;Y_T)$. Divide by $T$ and let $T$ grow. The resulting pure stationary law has
$$
\mathcal R(\mu)\ \ge\ [I_S-H(\operatorname{Pois}(S))]/S.
$$
Let $I_S$ approach $B_S$ and let $S$ grow. Then $B_S/S\to L$ and the count entropy divided by $S$ tends to zero.

Compactness and upper semicontinuity now give a maximizing law. The rate is affine under finite mixtures: if a finite label selects the prior, its mutual information with $Y_T$ adds at most its entropy to the average conditional information. This contribution vanishes after division by $T$. The maximizing laws thus form a nonempty compact convex face of the stationary laws. An extreme point of this face is extreme among stationary laws and hence ergodic. In particular, conditioning on an invariant event of probability strictly between zero and one would split it into two different stationary laws, contradicting extremality. This gives (1). It does not identify a maximizing relaxed waveform as a pure one, or identify independent run lengths in the maximizing law.

### 2. A strict coefficient from the existing integer witness

Use the notation of Soysal [1, Sections 7–10]. In particular $P=65536$, $S=2^{40}$, $\theta=(7/80)\ln 2$, $\Delta=80(H'-H)-7P$, $U_2=762123384787$ and $L_{20}=3293842468468$. Let $A_s$ be the stochastic adjoint in the finite Bellman inequality, so $A_s$ sends the all-ones vector to itself. If $\ell_2,u_2,\ell_{20}$ are rigorously enclosed values with $\ell_2\le\ln2\le u_2$ and $\ell_{20}\le\ln20$, define
$$
\gamma_\Delta=
  \frac{3\cdot 2^{23}-(87P-80)(U_2-S\ell_2)}{80PS},
\qquad
\gamma_{20}=\ell_{20}-L_{20}/S .
$$
Use enclosures with $\gamma_\Delta,\gamma_{20}>0$ and $U_2\ge S u_2$, as checked below.

First, the exact range $0\le H,H'\le P-1$ implies $\Delta\ge-(87P-80)$. The unused part of the allowance in [1, equation (9.11)] is bounded below by
$$
\frac{\Delta U_2+3\cdot 2^{23}}{80PS}-\frac{\Delta\ln2}{80P}
=\frac{3\cdot 2^{23}+\Delta(U_2-S\ln2)}{80PS}
\ge\gamma_\Delta .
$$
Second, the $-\ln20$ term in the real gradient identity of [1, Lemma 9.1] is bounded above using $-L_{20}/S$. Replace that step by the same bound minus $\gamma_{20}$. It improves every coordinate of the integer majorant by $\gamma_{20}$, and averaging by $A_s$ preserves this uniform decrement. Hence, by [1, equations (9.9)–(9.10)] and $2^{37}/Q=1/(80PS)$ in that proof,
$$
(A_sg_c(q_s))_i
\le -\frac{\Delta U_2+3\cdot2^{23}}{80PS}-\gamma_{20}
\le -\frac{\Delta\ln2}{80P}-\gamma_\Delta-\gamma_{20}.
$$
Adding the potential difference $h(s^+)-h(s)=\theta+\Delta\ln2/(80P)$ proves the same Bellman certificate at the reduced coefficient $\theta-(7/20)\ln2\,(448/10^{13})$. Indeed the exact rational test below shows $\gamma_\Delta+\gamma_{20}\ge (7/20)u_2(448/10^{13})$. The reduced coefficient is positive. Apply the general finite-certificate converse [1, Theorem 8.2] to get the finite information inequality, then the capacity bound (2). This change uses neither a new potential nor a new check over the $2^{33}$ integer inequalities.

### 3. Quantifiers and the local Lean gap

At the pinned upstream commit [3], Howard26Upper.lean imports 1,024 certificate-group modules. Its BDCFormal.upper_information_bound quantifies over each natural length $n>0$, each law on Fin n → Bool, and each real $13/20\le d<1$. It uses mutual information in nats divided by $\ln 2$ and $n$, and supplies its integer records in the theorem body. The author model pushes an independent Bernoulli mask forward to the list of surviving bits in input order. The catalog computes its output mass by counting subsequence embeddings with a common Bernoulli weight for every mask yielding the same list.

The [existing adapter](code/CatalogQuarterAuthorTransfer.lean) passes the catalog law as the same probability mass function, proves equality with the author's mask information, and uses the [catalog specialization](code/CatalogQuarterSpecialization.lean) to reindex output labels and convert to bits. This is the appropriate theorem to transfer because it already covers every finite input law. At $d_0=13/20$, taking the supremum over those laws preserves the uniform finite-length bound. The catalog's $C(d_0)$ is the infimum of the normalized block maxima. The error term tends to zero, so $C(d_0)/(1-d_0)$ is at most the bound's normalized coefficient. Since the frozen $L$ is itself an infimum over admissible $d$, just this one $d_0$ suffices, without an operational-capacity bridge or a formal proof of the limit identity. The limit interpretation of the catalog infimum is Dalai's theorem [2].

The upstream audit supplies evidence of a modular replay with Lean 4.34.0-rc2, including rejection of deliberate bad assumptions. The current catalog uses Lean 4.36.0. Matching the source theorem to the adapter does not discharge the adapter's premise inside this catalog. The earlier [wave-four attempt](2026-12-02-codex-solve-wave4.md) already rebuilt the adapters and checked the external release hashes. The missing step is a replay of the certificate closure on the catalog side, or a sound compatible import followed by the repository verifier. I did not add a Solutions module carrying the unresolved premise.

## Verification

The following exact rational test bounds $\ln2$ and $\ln(5/4)$ by summing the positive atanh series. For $r=(x-1)/(x+1)$, the omitted terms after the first $N$ terms are at most $2r^{2N+1}/((2N+1)(1-r^2))$. Use $\ln20=4\ln2+\ln(5/4)$.

```python
from fractions import Fraction

def log_bounds(x, terms=24):
    r = (x - 1) / (x + 1)
    assert 0 <= r < 1
    lower = 2 * sum(r**(2*j + 1) / (2*j + 1) for j in range(terms))
    tail = 2 * r**(2*terms + 1) / ((2*terms + 1) * (1-r*r))
    return lower, lower + tail

log2_low, log2_high = log_bounds(Fraction(2))
log54_low, _ = log_bounds(Fraction(5, 4))
log20_low = 4 * log2_low + log54_low
P, S = 2**16, 2**40
U2, L20 = 762123384787, 3293842468468
assert U2 > S * log2_high
potential_margin = (3 * 2**23 - (87*P - 80) * (U2 - S*log2_low)) / (80*P*S)
log20_margin = log20_low - Fraction(L20, S)
assert potential_margin > 0 and log20_margin > 0
epsilon = Fraction(448, 10**13)
assert potential_margin + log20_margin >= Fraction(7, 20) * log2_high * epsilon
assert epsilon < Fraction(1, 4)
```

I searched for “deletion channel capacity stationary ergodic attainment compactness,” “high deletion Poisson-sampled waveform maximizing stationary law,” and “Soysal quarter bound deletion logarithm margin.” Kanoria–Montanari [5] use the stationary-source variational representation for binary inputs at fixed deletion probability. Aghajan–Duman [4] identify the corresponding limiting coefficient for the discrete Poisson-repeat channel. The earlier ordered-waveform attempt proves convergence of block maxima for the unrestricted sampler. I found no statement in those sources of attainment for the unrestricted relaxed stationary waveform model. Soysal's manuscript bounds the coefficient by $1/4$ using the weaker enclosures in his Lemmas 9.1–9.2. The explicit strict decrement above is a consequence of that same external certificate. I independently read the pinned source declaration and the completed-audit JSON [3]. I did not independently replay the upstream certificate.

## Dead ends

- **Stationary compactness with binary-valued pointwise signals.** Fine deterministic oscillations can converge weak-star to a constant fractional value. Closing only the pure class would lose compactness. The relaxed model gives attainment in (1), but the stationary construction via finite blocks shows only approximation within the pure class.
- **Exact coefficient from the quarter witness.** The slack shows that $1/4$ cannot be the exact answer if the witness is accepted. It gives a small decrement and does not produce a matching lower bound. Alternating renewal optimality still requires a comparison with all stationary relaxed waveform laws.
- **Local Lean resolution by applying the adapter.** The finite-block theorem is available as a closed declaration on the author's older toolchain. The adapter by itself does not reduce the cost of porting or rechecking the 1,024-group closure. The upstream reproduction instructions separate building all groups and fresh modular kernel checks. Replaying that chain on the catalog toolchain was not tractable in this attempt.

## References

- [1] Ö. Soysal, “A New Upper Bound on the Binary Deletion Channel Capacity,” arXiv:2609.13351v2, 2026, Theorem 8.2, Lemmas 9.1–9.2 and Proposition 10.1. [Preprint](https://arxiv.org/html/2609.13351v2).
- [2] M. Dalai, “A new bound for the capacity of the binary deletion channel with high deletion probabilities,” *Proc. IEEE ISIT*, pp. 499–502, 2011. [Author copy](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf).
- [3] Ö. Soysal, [Pinned Lean source](https://github.com/factoreminv/bdc/blob/9268117afb0348a3540536be4d0143d17de53ff0/upper_formal/BDCFormal/Howard26Upper.lean) and [completed upstream audit](https://raw.githubusercontent.com/factoreminv/bdc/9268117afb0348a3540536be4d0143d17de53ff0/upper_formal/evidence/completed-audit/verification.json), September 2026.
- [4] A. Aghajan and T. M. Duman, “Lower Bounds on Deletion Channel Capacity in the High-Deletion Regime via Channel Composition,” arXiv:2611.36585v1, 2026, Corollary 6. [Preprint](https://arxiv.org/html/2611.36585v1).
- [5] Y. Kanoria and A. Montanari, “Optimal Coding for the Binary Deletion Channel With Small Deletion Probability,” *IEEE Trans. Inf. Theory*, 59(10), 6192–6219, 2013. [Published author copy](https://ykanoria.github.io/Deletion_paper.pdf).
- Prior attempts: [quarter-bound transfer](2026-11-28-m7mdd77-quarter-bound-transfer.md), [ordered-waveform comparison](2026-12-02-codex-sync-highd.md), [three-sample reduction](2026-12-02-codex-open-entropy.md), and [three-sample capacity and transfer replay](2026-12-02-codex-solve-wave4.md).
