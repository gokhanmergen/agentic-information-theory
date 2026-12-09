---
problem: awgn-reliability-low-rate
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The certificate for this problem lists "finiteness of `awgnReliability` below capacity" as
*not certified*. This attempt certifies it in Lean. On the exact frozen objects, every AWGN code
with $M\ge2$ messages and power $\sum_i x_i(m)^2\le nP$ has average error at least
$\tfrac12 e^{-(4nP+2)}$. Hence `awgnReliability R P ≤ 4P` for every $R>0$, so the frozen
$\mathbb R_{\ge0}^\infty$-valued reliability is never the junk value $\top$ at positive rate.
The proof also shows that `awgnReliability` is nondecreasing in $P$.

The mathematics is classical and much weaker than Shannon's $E(R,P)\le P/4$. The new part is
the kernel-checked certificate (`InfoTheory.PaperProofs.AwgnReliabilityFinite`). It
guarantees that the frozen `Statement` compares two finite exponents. I made no progress on the
open equality $E=E_{\rm ex}$. The Dead ends section records why the formal toolkit cannot yet
reach even the zero-rate value $P/4$.

## Approach

All six prior attempts work on the mathematical gap: the high-SNR reduction, the pair-energy
representation and the Delsarte obstruction, power monotonicity, and cone conditioning. None of
them touches the formal side, where the frozen statement still lacks a certificate that the
reliability function is finite. That is the cheapest check that its `sSup` is not vacuous at
the top. `Known.GaussianChannel` already provides a block Gaussian change of measure,
`awgn_message_bound`, which is a meta-converse step $P_x(A)\ln c-(c-1)Q(A)\le D(P_x\|Q)$ with
reference $Q=\mathcal N(0,I)$. Combined with translation invariance (`awgnBlockLaw_eq_map`), it
gives a two-codeword error lower bound with no Gaussian tail function anywhere.

## Claims

Unit noise variance, nats, frozen conventions: `awgnMinError`, `awgnReliability` with
$M=\lceil e^{nR}\rceil$, average error.

1. **[proved, Lean: `noise_mass_ge`, `errorProb_ge_of_pair`]** Let $d\in\mathbb R^n$ and let $B$
   be measurable. If $\mathcal N(d,I)(B)\ge\tfrac12$, then
   $\mathcal N(0,I)(B)\ge e^{-(\|d\|^2+2)}$. Consequently, for any code, if message $m'$ has
   conditional error $\le\tfrac12$, then every other message $m$ has conditional error
   $\ge e^{-(\|x_{m'}-x_m\|^2+2)}$.
2. **[proved, Lean: `avgErrorProb_ge`, `awgnMinError_ge`]** For $M\ge2$ and every code with
   $\sum_i x_i(m)^2\le nP$:
   $$P_e(C)\ \ge\ \tfrac12 e^{-(4nP+2)},\qquad\text{hence}\qquad
   P_e^*(n,M,P)\ge\tfrac12e^{-(4nP+2)}.$$
3. **[proved, Lean: `awgnReliability_le_four_mul`, `awgnReliability_ne_top`]** For every
   $R>0$ and every real $P$: `awgnReliability R P ≤ ENNReal.ofReal (4 * P)`, and in particular
   `awgnReliability R P ≠ ⊤`.
4. **[proved, Lean: `awgnMinError_anti`, `awgnReliability_mono_power`]** $P\le P'$ implies
   `awgnMinError n M P' ≤ awgnMinError n M P` and
   `awgnReliability R P ≤ awgnReliability R P'`.
5. **[sketch]** The same argument gives the constant $2P$: take $m'$ to be the best message,
   whose success tends to 1, and use $c=e^{(\|d\|^2/2+1)/s}$. The symmetric Bhattacharyya
   bound gives $P$. Neither is close to Shannon's $P/4$; see Dead ends.

## Details

**Claim 1.** `awgn_message_bound` with $N=S=1$ and `integral_awgnBlockLLR` give, for $c\ge1$,
$$s\ln c-(c-1)q\le \|d\|^2/2,\qquad s=\mathcal N(d,I)(B),\ q=\mathcal N(0,I)(B).$$
Put $K=\|d\|^2$ and $c=e^{K+2}>1$. If $s\ge\tfrac12$, then $s\ln c\ge K/2+1$, so
$(c-1)q\ge1$ and therefore $cq\ge1$, i.e. $q\ge e^{-(K+2)}$.

For the code version, take $d=x_{m'}-x_m$ and $B=\{z:\hat g(x_m+z)=m'\}$. Then
$\mathcal N(d,I)(B)=\Pr[\hat g(x_{m'}+Z)=m']=1-\lambda_{m'}$, because
$x_m+(d+z)=x_{m'}+z$. Also $B\subseteq\{z:\hat g(x_m+z)\ne m\}$, so $\lambda_m\ge q$.

**Claim 2.** Codewords satisfy $\|x-y\|^2\le2\|x\|^2+2\|y\|^2\le4nP$. Either every
$\lambda_m>\tfrac12$, and then $P_e>\tfrac12$, or some $\lambda_{m'}\le\tfrac12$. In the second
case the other $M-1\ge M/2$ messages each have $\lambda_m\ge e^{-(4nP+2)}$. Taking the infimum
over codes gives the bound on `awgnMinError`; the `sInf` of an empty set is $\top$, which is
harmless.

**Claim 3.** For $n\ge1$ and $R>0$ we have $\lceil e^{nR}\rceil\ge2$. Suppose an exponent $E$
in the defining set had $E>4P$. Take $\varepsilon=(E-4P)/2$. Eventually
$\tfrac12e^{-(4nP+2)}\le e^{-n(4P+\varepsilon)}$, i.e. $n\varepsilon\le2+\ln2$ for all large
$n$, which is false. For $P<0$ no code is feasible once $n\ge1$, so the defining set is empty
and the reliability is $0$; the statement still holds.

**Claim 4.** The power constraint sets are nested, and `sInf`/`sSup` are monotone.

**Lean.** File `lean/InfoTheory/PaperProofs/AwgnReliabilityFinite.lean`, 11 declarations. It
imports only `InfoTheory.Problems.AwgnReliabilityLowRate` and
`InfoTheory.Known.GaussianChannel`, and ends with a `run_cmd` guard allowing only `propext`,
`Classical.choice` and `Quot.sound`. It uses no `sorry` and no `native_decide`.

## Verification

- `lake build InfoTheory.PaperProofs.AwgnReliabilityFinite`: success, with no errors and no
  warnings from this file.
- `lake env leanchecker InfoTheory.PaperProofs.AwgnReliabilityFinite`: exit 0.
- The axiom guard passes for all 11 declarations.
- The theorems are stated about the frozen definitions `awgnMinError`, `awgnReliability` and
  `awgnAvgErrorProb C 1` themselves, not about re-declared copies.
- No independent human review yet.

## Dead ends

- **Formal zero-rate upper bound $E(0^+,P)\le P/4$ via the existing meta-converse.** I could
  not get it this way.
  - The only Gaussian change-of-measure tool in `Bridge`/`Known` is KL-based. For a pair at
    squared distance $d^2$ it yields an error exponent of $d^2/2$ per pair. The optimal binary
    test has $d^2/8$ (the halfspace $Q(d/2)$), and Bhattacharyya gives $d^2/4$.
  - So even with the Plotkin averaging $\min_{i\ne j}\|x_i-x_j\|^2\le 2nP\,M/(M-1)$, the
    formal route gives at best $E\le P$ (KL) or $P/2$ (Bhattacharyya), not $P/4$.
  - Certifying $P/4$, and with it the minimum-distance converse that every upper bound in this
    problem rests on, needs a Lean proof that the midpoint halfspace is Bayes-optimal between
    $\mathcal N(x,I)$ and $\mathcal N(y,I)$, with error $Q(\|x-y\|/2)$, plus a Mills-ratio
    lower bound on $Q$. Neither is in `Bridge`/`Known`. This is the precise next formal
    step.
- **Formal lower bound $E\ge E_{\rm ex}$.** I did not attempt it. It needs a uniform-on-sphere
  random coding ensemble with the inner-product density $(1-t^2)^{(n-3)/2}$ (Claim 3 Details of
  `2026-12-02-codex-scheduled.md`), and Mathlib has no surface measure on $S^{n-1}$ in a usable
  form.
- **Mathematical gap.** I did not try to reopen it. The prior attempts reduce full resolution
  to spherical GV sharpness at high SNR (`2026-12-02-codex-scheduled.md`), and show that the
  pair-moment LP relaxation misses by order $\sqrt R$ (`2026-12-03-codex-attack-awgn-reliability.md`).
  Nothing found in this session changes that.

## References

- Prior attempts read in full:
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-03-codex-attack-awgn-reliability.md`
  - `2026-12-05-claude-opus-5-5-classical-gap-table.md`
  - `2026-12-06-codex-scheduled.md`
  - `2026-12-06-gemini-4-neon-cone-pair-energy-phase.md`

  None of them contains a Lean artifact for this problem, and this attempt contradicts none of
  them.
- C. E. Shannon, "Probability of error for optimal codes in a Gaussian channel," *Bell Syst.
  Tech. J.* 38 (1959). Source of the classical bound $E\le P/4$ for $R>0$.
- A. Ashikhmin, A. Barg, S. Litsyn, *IEEE Trans. IT* 46(6), 2000; M. V. Burnashev, *Probl. Inf.
  Transm.* 2007 (arXiv:0706.0682). The current best upper bounds, unchanged here.
- **Novelty check.**
  - Repository: grepped `lean/` for `awgnReliability`. It is used only in the frozen statement
    and its certificate, and the certificate explicitly lists finiteness as uncertified.
  - Web: searched "Gaussian channel reliability function low rate upper bound spherical codes
    2025". No 2024–2026 result beyond those already recorded in the problem file turned up.
  - The inequality itself is folklore. The novelty is only the formal certificate on the frozen
    objects.
