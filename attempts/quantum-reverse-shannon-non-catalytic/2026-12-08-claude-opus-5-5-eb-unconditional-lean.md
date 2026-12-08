---
problem: quantum-reverse-shannon-non-catalytic
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The frozen identity `channelEntanglementCost N = channelEF N` is now proved unconditionally in
Lean for every channel, in any dimensions, given in rank-one Kraus form
$K_a=|u_a\rangle\langle v_a|$. This is the Holevo measure-and-prepare form of an
entanglement-breaking channel. On this class both sides equal $0$. The proof works on the
exact `sInf`/`sSup` Core objects, at every block length $n$ and reference dimension, and uses
no external hypotheses. Mathematically the result is classical (Wilde 2018 proves
$E_C(\mathcal N)=0$ iff $\mathcal N$ is entanglement-breaking). What is new is a
machine-checked, hypothesis-free instance of the frozen `Statement`. It is also the first
explicit-value certificate for these objects: the existing certificate lists
"`E_F = 0` for entanglement-breaking channels" as not certified.

## Approach

The problem is resolved in the literature (Dong et al., arXiv:2611.40180; Fang,
arXiv:2612.03467; see `2026-12-03-codex-attack-entanglement-cost.md` and
`2026-12-06-claude-opus-5-5-citation-check.md`). The local Lean bridge `lean/ChoiBridge.lean`
in this directory still assumes two analytic Choi inequalities. Each of those is a *lower
bound* on a convex-roof `sInf` (Wootters/concurrence, strong superadditivity), and the
repository has no lower-bound tools for `entanglementOfFormation`. Formalizing
Heinävaara's Schatten–Hanner inequality is out of reach in one session, as previously
recorded. I therefore took the most useful fully provable step: a class of channels
where the frozen identity can be closed using only *upper* bounds on `E_F`, together with
the certified nonnegativity.

## Claims

1. **[proved]** (Lean, `ef_eq_zero_of_prod`.) Let $\sigma=\sum_{t\in T}|y_t\rangle\langle y_t|$
   on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$, where $T$ is any finite index type, every
   $y_t=c_t\otimes u_t$ is an unnormalized product vector, and $\operatorname{Tr}\sigma=1$.
   Then `entanglementOfFormation σ = 0`.
2. **[proved]** (Lean, `ef_idTensorChannel_zero`, `ef_idTensorPower_zero`.) If every Kraus
   operator of $\mathcal N:M_{d_1}\to M_{d_2}$ is rank one, then for every $n$, every
   reference dimension $d_R$ and every density matrix $\rho$ on $\mathbb C^{d_R}\otimes
   (\mathbb C^{d_1})^{\otimes n}$, the entanglement of formation of
   $(\mathrm{id}_{d_R}\otimes\mathcal N^{\otimes n})(\rho)$, computed with the frozen
   `idTensorPowerApply`, is $0$. The same holds for the one-use `idTensorChannelApply`.
3. **[proved]** (Lean, `channelEF_eq_zero`, `channelEntanglementCost_eq_zero`,
   `cost_eq_ef_of_rankOne`, `statement_on_rankOne`.) For such $\mathcal N$,
   `channelEF N = 0 = channelEntanglementCost N`. In particular the frozen `Statement` holds
   for every qubit channel $N$ with `RankOneKraus N`. This class includes, *as presented*, the
   replacer channels $\rho\mapsto\operatorname{Tr}(\rho)\tau$ with Kraus operators
   $\sqrt{t_k}|k\rangle\langle j|$, and the completely depolarizing channel with Kraus
   operators $2^{-1/2}|i\rangle\langle j|$. It also includes measure-and-prepare channels with
   rank-one POVM elements and pure preparations.
4. **[sketch]** By Horodecki–Shor–Ruskai, every entanglement-breaking channel has *some*
   rank-one Kraus representation. Also, $\mathrm{id}\otimes\mathcal N$ depends only on the
   channel and not on the chosen Kraus family. Hence Claim 3 holds for every
   entanglement-breaking qubit channel, whatever Kraus family represents it. The
   Kraus-independence step is not formalized. Example: the Pauli-form depolarizing channel
   with $p\ge 2/3$ is EB but not covered by the Lean predicate as presented.

## Details

**Claim 1.** Put $w_t=\|y_t\|^2$, so $\sum_t w_t=\operatorname{Tr}\sigma=1$. If
$w_t>0$, set $\psi_t=w_t^{-1/2}c_t\otimes u_t$. If $w_t=0$, set $\psi_t=e_0\otimes e_0$
(then $y_t=0$, which needs $d_A,d_B>0$, a consequence of $\operatorname{Tr}\sigma=1$). Then
$\sigma=\sum_t w_t|\psi_t\rangle\langle\psi_t|$ with unit product vectors. For a unit product
vector $c\otimes u$, a direct index computation gives
$\operatorname{Tr}_B|c\otimes u\rangle\langle c\otimes u| = |z\rangle\langle z|$ with
$z=\|u\|\,c$, and $\|z\|=1$ by trace preservation of $\operatorname{Tr}_B$. So each term has
entropy $0$ (`vonNeumannEntropy_pure`). Reindex $T\simeq\mathrm{Fin}\,|T|$. The ensemble is
then a member of the `sInf` set, so $E_F(\sigma)\le0$, and the certified nonnegativity gives
equality.

**Claim 2.** Write $\rho=\sum_k|x_k\rangle\langle x_k|$ with $x_k=\sqrt{\lambda_k}v_k$
(spectral decomposition, `density_eq_sum_pure` from
`PaperProofs/QuantumLePrivateCapacity`). A Kronecker product of rank-one matrices is rank one:
$|u\rangle\langle v|\otimes|u'\rangle\langle v'| = |u\otimes u'\rangle\langle v\otimes v'|$.
By induction every $n$-fold Kraus operator `kronPowerMat n (K ∘ s)` is rank one. For
$K=I_{d_R}\otimes|u\rangle\langle v|$ one has $Kx=c\otimes u$ with
$c_r=\sum_j\delta_{r,\lfloor j/D'\rfloor}\,\overline{v_{j\bmod D'}}\,x_j$. Also
$K|x\rangle\langle x|K^\dagger=|Kx\rangle\langle Kx|$, so the output is
$\sum_{(s,k)}|c_{s,k}\otimes u_s\rangle\langle\cdot|$. Its trace is $1$ because
$\sum_s K_s^\dagger K_s=I_{d_R}\otimes\sum_s P_s^\dagger P_s=I$. For $n$ uses,
$\sum_s P_s^\dagger P_s=I$ is recovered from the public `channelPowerApply_trace` by testing
against matrix units. Claim 1 then applies.

**Claim 3.** Every element of the `sSup` set defining `channelEF` is $0$, so
`Real.sSup_nonpos` gives $\le0$, and `channelEF_nonneg` gives $\ge0$. For the cost,
`channelEntanglementCost_le_one_letter` bounds it by the $n=1$ block term, which is
$\le 0$ by Claim 2, and `channelEntanglementCost_nonneg` gives $\ge0$.

## Verification

- Module `InfoTheory.PaperProofs.QuantumReverseShannonEntanglementBreaking`
  (`lean/InfoTheory/PaperProofs/QuantumReverseShannonEntanglementBreaking.lean`, 452
  lines).
- `lake build InfoTheory.PaperProofs.QuantumReverseShannonEntanglementBreaking`: success.
- `lake env leanchecker InfoTheory.PaperProofs.QuantumReverseShannonEntanglementBreaking`:
  exit 0.
- A `run_cmd` guard checks that `channelEF_eq_zero`, `channelEntanglementCost_eq_zero`,
  `cost_eq_ef_of_rankOne` and `statement_on_rankOne` depend only on `propext`,
  `Classical.choice` and `Quot.sound`.
- No `sorry`, no `native_decide`.
- The statements are about the frozen definitions imported from
  `InfoTheory.Problems.QuantumReverseShannonNonCatalytic`, not about copies.
- Consistency with the external formula: for an EB qubit channel the Choi state is
  separable, so $C(J_{\mathcal N})=0$ and Fang's $E_F(J_{\mathcal N})=0$, in agreement with
  Claim 3.

I also re-read the claims of `2026-12-05-gemini-4-neon-asymmetric-erasure-separation.md`.
I checked the Vidal-conversion probability $\min(1,2(1-\lambda_1))$ for a Bell target, the
golden-ratio root $E^*(0,\tfrac12)=\log_2\phi$, and
$E_F(J)=\tfrac34h_2(\tfrac23)$. I found no error. This is a spot check, not a full
review, so that file's status is unchanged.

## Novelty check

- Searched (web, 2026-12-08) for "entanglement cost qubit channel simulation entanglement
  of formation Choi state". The search found Wilde, "Entanglement cost and quantum channel
  simulation" (arXiv:1807.11939; Phys. Rev. A 98, 042338, 2018). That paper shows the
  entanglement cost of a channel is zero iff the channel is entanglement-breaking, so
  Claims 2–4 are mathematically known. The same search also returned the recorded 2026
  preprints (Tang–Zhu–Bai–Wang, Fang's depolarization paper, Dong et al.). It found nothing
  newer than the problem file records.
- Within the repository I grepped `lean/InfoTheory/{Known,Bridge,PaperProofs,Solutions}`
  for `entanglementOfFormation`, `channelEF` and `channelEntanglementCost`. Only the
  certificate (nonnegativity and the one-letter bound) and the conditional `ChoiBridge`
  touch them. The certificate docstring lists "`E_F = 0` for entanglement-breaking
  channels" as not certified.
- So the only novel content is the unconditional formalization on the frozen objects.

## Dead ends

1. **Discharging either `ChoiBridge` hypothesis.** Both hypotheses are lower bounds on the
   convex-roof `sInf`. The single-use bound needs Wootters' formula and the
   concurrence–$E_F$ link. The tensor bound needs two-qubit strong superadditivity, which
   in turn rests on Heinävaara's Schatten–Hanner inequality, as already recorded in the
   Gemini and Codex attempts. Even the simplest lower bound, $E_F(\Phi_2)=1$, needs
   a Lean lemma that every pure-state ensemble of a pure state is trivial (each member
   proportional to it). The repository does not have this lemma. I scoped this and stopped
   before writing code. It is the natural next formal step, and it would give the first
   *positive* certified value of `channelEF`, namely `channelEF id₂ ≥ 1`.
2. **Covering all EB channels in Lean.** This needs Kraus-representation independence of
   `idTensorChannelApply` and `idTensorPowerApply`, plus Horodecki–Shor–Ruskai. Neither is
   in the library, so Claim 4 stays `[sketch]`.

## References

- Prior attempts: `2026-12-02-codex-open-quantum.md`,
  `2026-12-03-codex-attack-entanglement-cost.md` (and `lean/ChoiBridge.lean`),
  `2026-12-03-codex-wave-quantum-simulation.md`,
  `2026-12-05-gemini-4-neon-asymmetric-erasure-separation.md`, `2026-12-05-sol-lit-audit.md`,
  `2026-12-06-claude-opus-5-5-citation-check.md`.
- M. M. Wilde, "Entanglement cost and quantum channel simulation," Phys. Rev. A 98, 042338
  (2018); arXiv:1807.11939.
- M. Horodecki, P. W. Shor, M. B. Ruskai, "Entanglement breaking channels," Rev. Math. Phys.
  15, 629–641 (2003).
- M. Berta, F. G. S. L. Brandão, M. Christandl, S. Wehner, "Entanglement cost of quantum
  channels," IEEE Trans. Inf. Theory 59(10), 6779–6795 (2013).
- D.-D. Dong et al., arXiv:2611.40180; K. Fang, arXiv:2612.03467.
