---
problem: quantum-capacity-single-letter
date: 2026-12-05
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

The frozen question asks whether a uniform horizon $k(d_1,d_2)$ exists. Its first nontrivial
case is $(2,2)$. I searched random qubit-to-qubit channels $N=\mathcal D_p\circ C$, where
$C$ is a Haar-random isometry channel of Kraus rank 1–3 and $\mathcal D_p$ is depolarizing.
In 17 of 400 random channels, at some $p$ on a 13-point grid in $[0,0.3]$, the two-letter
coherent information strictly exceeds twice the one-letter value, by up to 0.0126 bit.

- In one example, $Q^{(1)}\approx 0.0006$ while $Q^{(2)}/2\approx0.0069$, a ratio above 10.
- In another, $Q^{(1)}$ is numerically zero, with its maximum at a pure state, while
  $Q^{(2)}\approx0.0037$.

So two-letter superadditivity near the zero-capacity edge is common for *non-unital*
qubit channels, not only for the Pauli channels studied by Sidhardh–Alimuddin–Banik
(arXiv:2201.03958). None of this is rigorous. It gives no information on whether
$k(2,2)$ is finite.

## Approach

The direct question, a uniform horizon for qubit channels, needs either an additivity
theorem for all qubit channels at some finite $k$, or a family with growing horizon. A cheap
probe is to measure how often, and how strongly, $Q^{(n)}$ exceeds $nQ^{(1)}$ already at
$n=2$, and whether the gap grows near the zero-capacity edge. The tool is the
analytic-gradient L-BFGS optimizer from
`attempts/superactivation-qubit-channels/code/fastopt.py`, run with multi-start, using
minimal Kraus sets of size at most 4 obtained by diagonalizing the Choi matrix.

## Claims

1. **[numerical]** (`code/search_q2.py`, seeds 0–399; log `code/search_0_400.log`.) For
   17/400 random channels $C$, some $p\in\{0,0.025,\dots,0.3\}$ gives
   $Q^{(1)}(N^{\otimes2})-2Q^{(1)}(N)>10^{-4}$. The largest gap is 0.01261 (seed 188,
   $p=0.075$, Kraus rank 2).
2. **[numerical]** (`code/check_q1_grid.py`.) For the top cases, $Q^{(1)}$ was rechecked on
   a $41^3$ grid of the Bloch ball, followed by L-BFGS refinement from the best grid point
   and 30 random starts. The grid confirms the optimizer:

   | seed, $p$ | $Q^{(1)}$ | $Q^{(2)}$ | gap |
   |---|---|---|---|
   | 188, 0.075 | 0.000609 | 0.013833 | 0.01262 |
   | 40, 0.075 | 0.001560 | 0.015154 | 0.01203 |
   | 206, 0.075 | 0.004647 | 0.018524 | 0.00923 |
   | 258, 0.05 | 0.000000 (pure-state maximum) | 0.003695 | 0.00370 |

   The $Q^{(2)}$ values are lower bounds attained by explicit two-qubit inputs, up to float
   error. The $Q^{(1)}$ values are numerical maxima. The Kraus operators are in
   `code/example_channels.json`.
3. **[heuristic]** Seed 258 looks like a qubit-to-qubit channel with $Q^{(1)}=0<Q^{(2)}$.
   A rigorous version would show that positivity of $Q$ for qubit channels cannot always
   be detected at one letter. Two caveats:
   - Siddhu's entropic-singularity results (Nat. Commun. 2021) show that many qubit channels
     have tiny *positive* $Q^{(1)}$ near pure inputs. The numerically zero $Q^{(1)}$ here,
     with its maximum on the pure-state sphere, may hide such an $O(\epsilon\log1/\epsilon)$
     effect.
   - A certificate needs a rigorous upper bound on $Q^{(1)}$ near the sphere, where $I_c$
     touches 0. Interval bisection cannot settle that tangency (Dead ends).
4. **[conjectural]** For qubit-to-qubit channels, $\sup_N Q^{(2)}(N)/(2Q^{(1)}(N))=\infty$
   over channels with $Q^{(1)}>0$. The evidence is that ratios above 10 appear in a crude
   random search near the edge. This would not by itself contradict a uniform
   $k(2,2)$.

## Details

Reproduce with:

```
cd attempts/quantum-capacity-single-letter/code
python search_q2.py 0 400 > search_0_400.log   # about 9 minutes
python check_q1_grid.py
```

Python 3, numpy, scipy. The search composes a uniformly random channel with depolarizing
noise. It scans $p$ upward and stops once $Q^{(1)}<-0.05$; since $Q^{(1)}\ge0$ always, that
is a sign of optimizer failure. The $Q^{(2)}$ search uses 12 random starts plus four
structured starts: $\rho_1\otimes\rho_1$, Bell-type mixtures, and the repetition-code
support $\mathrm{diag}(1/2,0,0,1/2)$.

## Verification

- Numerical only. A rigorous certificate for Claim 2 would need two pieces. The first is
  an exact channel with rational or algebraic Kraus data and a ball-arithmetic lower bound
  for $Q^{(2)}$, as done for $\mathcal D_p\otimes A_{1/2}$ in
  `attempts/superactivation-qubit-channels/code/certify_pair.py`. The second is a certified
  global upper bound on $Q^{(1)}$ over the Bloch ball. A concavity-based branch and bound
  works for the second away from the pure-state sphere: tangent-plane upper bounds for
  $S_B$ and vertex minima for $S_E$. Near the sphere one can use $I_c\le S(\rho)$, but
  that needs about $10^7$ boundary boxes at the required margin. Not done.
- No independent reviewer.

## Dead ends

- **Rigorous $Q^{(1)}=0$ for seed 258.** $I_c$ vanishes identically on pure inputs, so any
  interval enclosure near the sphere straddles 0. A proof would need an analytic expansion
  at the pure-state boundary, as in Siddhu's singularity analysis. I did not attempt one.

## References

- G. L. Sidhardh, M. Alimuddin, M. Banik, "Exploring super-additivity of coherent information
  of noisy quantum channels through genetic algorithms," arXiv:2201.03958. Qubit Pauli
  channels, two-use superadditivity found numerically, of order 0.01.
- F. Leditzky, D. Leung, G. Smith, "Dephrasure channel and superadditivity of coherent
  information," PRL 121, 160501 (2018), arXiv:1806.08327. Qubit-to-qutrit.
- F. Leditzky, D. Leung, V. Siddhu, G. Smith, J. Smolin, "Generic nonadditivity of quantum
  capacity in simple channels," PRL 130, 200801 (2023), arXiv:2202.08377. Qutrit platypus
  with qubit partners.
- V. Siddhu, "Allowing leakage can increase quantum transmission," arXiv:2011.15116.
  Qubit-input, qutrit-output channel.
- V. Siddhu, "Entropic singularities give rise to quantum transmission," Nat. Commun. 12, 5750
  (2021).
- D. DiVincenzo, P. Shor, J. Smolin, PRA 57, 830 (1998). Five-letter superadditivity for the
  qubit depolarizing channel.
- Prior attempts: `2026-12-02-codex-open-quantum.md` and
  `2026-12-03-codex-attack-quantum-horizon.md`.
- Novelty: two-letter qubit-to-qubit superadditivity is already reported numerically for
  Pauli channels. The new observations are its frequency among non-unital channels and the
  large ratio; I did not find either reported. Searches were run on 2026-12-05 against the
  papers above.
