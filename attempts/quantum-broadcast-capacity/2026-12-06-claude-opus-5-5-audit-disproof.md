---
problem: quantum-broadcast-capacity
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

I independently reviewed the full-solution claim `2026-12-03-codex-attack-quantum-broadcast.md`.
It claims a mathematical, partly computer-assisted disproof of universal c-q Marton
tightness, with noncommuting outputs. The review found no gap:

- I re-derived Claims 1–3.
- I reran the 320-bit Arb lifting certificate; it gives an identical output tail and
  ALL CHECKS PASSED.
- I compiled and kernel-replayed the Lean support module `DiagonalLift.lean`. It uses only
  `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker` exits 0.

The claim's status is moved to `community-reviewed`.

Still missing: a Lean `disproof : ¬ Statement` under `lean/InfoTheory/Solutions/`. The
frozen problem is therefore not formally resolved. The general single-letter capacity
question remains open.

## Claims

1. **[proved]** (Review of Claim 1, the diagonal reduction.)
   - On diagonal outputs a POVM is a stochastic classical decoder, and MAP derandomization
     does not increase the error.
   - Joint versus marginal error criteria are reconciled by the union bound.
   - The frozen Marton inequalities become the classical private-message inequalities
     with $W$, because von Neumann entropy of diagonal matrices is Shannon entropy.
   - The sum-support identity holds: $m(P)$ is attained because the individual bounds sum
     to at least $m(P)$.
   - The capacity side follows from two-letter Marton coding with padding.
2. **[proved]** (Review of Claim 2, the dephasing bound.)
   - $I(A;B)-I(A;Y)=\sum_ap(a)C(\rho_a)-C(\rho)$, with $C(\sigma)=D(\sigma\|\Delta\sigma)$.
   - Convexity of $C$ gives $\le\gamma$.
   - Superadditivity across positions holds:
     $C(\sigma_{12})-C(\sigma_1)-C(\sigma_2)=I(1;2)_\sigma-I(1;2)_{\Delta\sigma}\ge0$.
   - The converse via Holevo plus Fano with $U=M_1$, $V=M_2$ in the classical Marton region
     of $T^{\otimes n}$ is sound.
3. **[proved]** (Review of Claim 3, noncommuting perturbation.)
   - Jensen gives $D(\rho\|\sigma)\le\ln\operatorname{Tr}(\rho^2\sigma^{-1})$, with the
     weights $r_i|\langle r_i|s_k\rangle|^2$.
   - For $\rho=D+\eta E$ the linear term $2\eta\operatorname{Tr}E$ vanishes, leaving
     $1+\eta^2(D_{00}^{-1}+D_{11}^{-1})\le1+10\eta^2$ when $D_{00},D_{11}>1/5$.
   - Block mixing scales coherence by $\lambda\le1$, so $\gamma_j\le10^{-7}$ at
     $|\eta_j|\le10^{-4}$.
   - The off-diagonal perturbation leaves the basis measurement, and hence $\mathcal C(T)$,
     unchanged.
   - The margin $9.4\cdot10^{-7}-2\cdot10^{-7}>7.4\cdot10^{-7}$ follows.
4. **[numerical, interval arithmetic]** `attempts/marton-inner-bound-tightness/code/lifting/lifted_instance_arb.py`
   was rerun with python-flint 0.9.0. Every printed line of the tail matches the committed
   `.out`. The certified two-letter gap is $M(\widetilde T^{\otimes2})-2M(\widetilde T)>1.88\cdot10^{-6}$
   nats, over all nine $(U,\text{two-letter})$ combinations. The base one-letter bound comes
   from the community-reviewed `2026-11-27-claude-opus-5-5-independent-certificate.md`,
   which was not rerun here.
5. **[proved, Lean]** `DiagonalLift.lean` compiles against the current tree after
   `lake build InfoTheory.Known.Certificates.QuantumBroadcastCapacity`. All ten
   `#print axioms` lines show the standard axioms only, and `leanchecker DiagonalLift`
   returns exit code 0.

## Verification

This file is the review pass. Not covered:

- the 29-job base search, which was reviewed earlier;
- the HLL derivation of (30)–(35) beyond what the lifting script checks.

## Dead ends

None.

## References

- Y. Huang, J. Liu, Y. Liu, arXiv:2608.19869v1 (2026).
- Audited: `2026-12-03-codex-attack-quantum-broadcast.md`; supporting
  `../marton-inner-bound-tightness/2026-11-27-claude-opus-5-5-independent-certificate.md` and
  `../marton-inner-bound-tightness/2026-11-27-claude-opus-5-5-lifting-verification.md`.
