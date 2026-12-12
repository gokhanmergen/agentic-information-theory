---
problem: von-neumann-noisy-circuit-threshold
date: 2026-12-11
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

This attempt follows up on Conjecture S of `2026-12-08-claude-opus-5-5-restorer-slope.md`.
Conjecture S says that at $\delta\ge1/6$ every self-dual circuit has weak-signal slope $\le1$.
I neither prove nor refute it. I show that a slight generalization, **Conjecture B**,
implies the Statement. Conjecture B allows *balanced* circuits: arbitrary gates, with
output mean $0$ at uniform input.

- **Main reduction [proved].** Let $\Lambda(\delta)$ be the supremum, over all fan-in-3
  circuits (any of the 256 gates, any fan-out, any $n$), of the first-order Fourier mass
  $\Gamma_R=\sum_i\hat F_R(\{i\})$. Then
  $\Lambda(\delta)<\infty\iff$ every balanced circuit has slope $\le1$. Either condition
  implies that $\delta$ does **not** admit reliable computation.
- Hence the Statement $\delta^*(3)=1/6$ follows if, for every $\delta\in(1/6,\delta_{\rm ES})$,
  every balanced fan-in-3 circuit has slope $\le1$ (Conjecture B). Conjecture B implies
  Conjecture S, since self-dual circuits are balanced.
- In the other direction, the 2026-12-08 restorer certificate extends from self-dual to
  balanced circuits [sketch]. So the threshold problem sits between Conjecture B and its
  failure plus a basin condition.
- The core implication is Lean-checked in
  `lean/InfoTheory/PaperProofs/NoisyCircuitLinearResponse.lean`:
  `IsReliablyComputable 3 δ` gives circuits with large correlation to the spin sum. The
  scalar calculus behind the dichotomy and the symmetrization is also checked there.
- **Numerical evidence.** Annealing over general circuits with $\le9$ inputs and $\le10$
  gates found no balanced-slope witness at $\delta=1/6$ or $7/40$. A positive control at
  $\delta=4/25$ finds one: exact $J=64889/62500>1$.

## Approach

Conjecture S is stated for self-dual circuits. Those are natural for restorers, but they are
the wrong class for an *upper* bound on $\delta^*$. A reliable computer may use any gates.
So I asked which linear-response statement is *implied by* reliable computation. The answer
is unboundedness of $\Lambda$, via majority. I then closed the gap between "bounded" and
"$\le1$" with a symmetrization that turns any circuit into a balanced one. That is the
minimal hypothesis under which the composition dichotomy of 2026-12-08 Claim 2 still holds.

## Claims

Notation: $\rho=1-2\delta$, $\eta=\rho^2$, $\delta_{\rm ES}=\tfrac12-\tfrac1{2\sqrt3}$.
For a circuit $R$ on $n$ inputs, $F_R(x)=\mathbb E_\eta[(-1)^{1-R(x;\eta)}]=2p_R(\delta,x)-1$.
Its contrast map is $f_R(t)=\mathbb E_t F_R$ with $x_i$ i.i.d. of mean $t$ in $\pm1$
convention, and $\mu_R=f_R(0)$. Its slope is
$\Gamma_R=f_R'(0)=\sum_i\hat F_R(\{i\})=2^{-n}\sum_xF_R(x)S(x)$ with
$S(x)=\sum_i(\pm1)$. $R$ is *balanced* if $\mu_R=0$. Self-dual circuits are balanced.
$\Lambda(\delta)=\sup_R\Gamma_R$ over all circuits; $\Gamma_{\rm bal}(\delta)$ is the same
supremum over balanced circuits.

1. **[proved, Lean: `reliable_majority_correlation`] Reliable computation forces large
   slope.** If $\delta$ admits reliable computation with margin $\varepsilon_0$ (frozen
   `IsReliablyComputable 3 δ`), then for every $n\ge1$ some circuit $C$ satisfies
   $\sum_x(2p_C(\delta,x)-1)S(x)\ge2\varepsilon_0\sum_x|S(x)|$, that is,
   $\Gamma_C\ge2\varepsilon_0\,\mathbb E|S_n|$.
2. **[proved, standard] Anti-concentration.** $\mathbb E|S_n|\ge\sqrt{n/3}$. Hence a
   reliable $\delta$ has $\Lambda(\delta)=\infty$. Not formalized.
3. **[proved; scalar step Lean: `symmetrized_slope`] Symmetrization.** For any circuit $R$
   let $\bar R$ be its dual: replace every gate $\phi$ by $\phi^d(u)=\lnot\phi(\lnot u)$, on
   a disjoint copy of the inputs. Let $G=\mathrm{MAJ}_3(R,\bar R,x')$ with $x'$ a fresh input
   and one more noisy gate. Then $f_G$ is odd, $G$ is balanced, and
   $\Gamma_G=\rho\Gamma_R+\rho(1+\mu_R^2)/2$.
4. **[proved; scalar step Lean: `iterate_slope`, `slope_le_one_of_bounded`,
   `iterate_slope_unbounded`] Balanced dichotomy.** Either $\Gamma_{\rm bal}(\delta)\le1$
   or $\Gamma_{\rm bal}(\delta)=\infty$.
5. **[proved] Main reduction.** For every $\delta\in(0,\tfrac12)$ the following are
   equivalent: (a) $\Lambda(\delta)<\infty$; (b) $\Gamma_{\rm bal}(\delta)\le1$. They imply
   $\Lambda(\delta)\le\rho^{-1}-\tfrac12$ and that $\delta$ does not admit reliable
   computation.
6. **[proved, given Hajek–Weller and Evans–Schulman] Corollary.** *Conjecture B:* for every
   $\delta\in(1/6,\delta_{\rm ES})$, every balanced fan-in-3 circuit has $f_R'(0)\le1$.
   Conjecture B implies the frozen `Statement`. It also implies Conjecture S of 2026-12-08.
7. **[sketch] Converse direction.** Suppose some balanced circuit has $\Gamma>1$ at some
   $\delta>1/6$. Then Claims 3–4 give circuits with odd $f$ and arbitrarily large slope. If
   one of them also meets the basin condition (b) of 2026-12-08 Claim 1, the Statement is
   false.
8. **[sketch] Above Evans–Schulman.** For $\delta\ge\delta_{\rm ES}$,
   $\Gamma_{\rm bal}(\delta)\le1$, so $\Lambda(\delta)\le\rho^{-1}-\tfrac12$. This recovers
   the Evans–Schulman impossibility through Claim 5.
9. **[heuristic] (numerical evidence) No witness in small circuits.** Simulated annealing on
   $J(R)=\rho\Gamma_R+\rho(1+\mu_R^2)/2$ searched all 256 gates with arbitrary fan-out. By
   Claim 3, $J>1$ witnesses $\Lambda=\infty$. The maximum at $\delta=1/6$ was $J=1$ exactly,
   and at $\delta=7/40$ it was $J=767/800<1$, both verified in exact rationals. At
   $\delta=4/25$ the search found $J=64889/62500>1$, which validates the search.
10. **[heuristic] Read-once formulas.** A grid dynamic program over wire means suggests
    that read-once formulas of all 256 gates have $\Lambda=3\rho/2$ at $\delta=0.17$
    (uniform inputs), and stay bounded for input means $0.5$ and $0.8$. At $\delta=0.16$
    the same program grows geometrically.
11. **[conjectural] Conjecture L.** $\Lambda(\delta)=1$ for every $\delta\ge1/6$. This is
    stronger than B. It is supported by Claims 9–10 and by the 2026-12-08 search over
    general circuits, which also found a maximum of 1.

## Details

**Claim 1.** Take $f=\mathrm{MAJ}_n$ with ties sent to $0$. If $S(x)>0$, reliability gives
$|p-1|\le\frac12-\varepsilon_0$, so $2p-1\ge2\varepsilon_0$ and
$(2p-1)S\ge2\varepsilon_0|S|$. If $S(x)\le0$, it gives $p\le\frac12-\varepsilon_0$, so
$(2p-1)S\ge-2\varepsilon_0S=2\varepsilon_0|S|$. Sum over $x$. This is exactly the Lean
theorem, stated against the frozen `circuitOutputProb` and `IsReliablyComputable`.

**Claim 2.** By Hölder, $\mathbb ES^2\le(\mathbb E|S|)^{2/3}(\mathbb ES^4)^{1/3}$. With
$\mathbb ES^2=n$ and $\mathbb ES^4=3n^2-2n$ this gives
$\mathbb E|S|\ge n^{3/2}/\sqrt{3n^2-2n}\ge\sqrt{n/3}$.

**Claim 3.** By induction over gates with the same noise vector,
$\bar R(x;\eta)=\lnot R(\lnot x;\eta)$. So $F_{\bar R}(x)=-F_R(-x)$ and
$f_{\bar R}(t)=-f_R(-t)$. $\bar R$ has the same linear Fourier coefficients as $R$ and mean
$-\mu_R$. The three inputs of the new gate depend on disjoint inputs and disjoint noise,
so they are independent for i.i.d. inputs. Hence
$f_G(t)=\frac\rho2\bigl(a+b+t-abt\bigr)$ with $a=f_R(t)$ and $b=-f_R(-t)$. This is odd in
$t$ and vanishes at $0$. Its derivative at $0$ is
$\frac\rho2(\Gamma_R+\Gamma_R+1+\mu_R^2)$. Lean checks the calculus: value $0$ and
`HasDerivAt` with value $\rho\Gamma+\rho(1+\mu^2)/2$ for any differentiable $a$.

**Claim 4.** For balanced $R$, the $k$-fold composition $R^{(k)}$ is built from disjoint
copies, as in 2026-12-08 Claim 1. It feeds $R$ i.i.d. inputs of mean $f_R(t)$, so
$f_{R^{(k)}}=f_R^{\circ k}$. Since $f_R(0)=0$, the chain rule gives slope $\Gamma_R^k$, and
$R^{(k)}$ is balanced. If $\Gamma_{\rm bal}<\infty$, the powers $\Gamma_R^k$ are bounded,
so $\Gamma_R\le1$. Only $f(0)=0$ is used, not self-duality. That is the point of the
generalization.

**Claim 5.** (a)⇒(b): $\Gamma_{\rm bal}\le\Lambda<\infty$, then apply Claim 4.
(b)⇒(a): by Claim 3, every $R$ has
$\rho\Gamma_R+\rho(1+\mu_R^2)/2=\Gamma_G\le1$, so $\Gamma_R\le\rho^{-1}-\frac12$.
Non-reliability then follows from Claims 1–2.

**Claim 6.** By Claim 5, Conjecture B rules out reliable computation on
$(1/6,\delta_{\rm ES})$. Evans–Schulman (1999) rules it out on $[\delta_{\rm ES},\frac12)$.
Hajek–Weller (1991) gives reliability for all $\delta<1/6$. So the supremum is $1/6$.

**Claim 7.** By Claim 3 applied to $R^{(k)}$, $G_k=\mathrm{MAJ}(R^{(k)},\overline{R^{(k)}},x')$
has odd $f$ and slope at least $\rho\Gamma^k$. The proof of 2026-12-08 Claim 1 uses
self-duality only through the identity $\mathbb E[\text{out}]=s\,f(\beta)$ for i.i.d.
inputs of mean $s\beta$, which holds for odd $f$. I have not rewritten that proof line by
line, hence `[sketch]`.

**Claim 8.** The $L^2$ percolation proof of 2026-12-08 Claim 3 needs no self-duality,
apart from the step $\Gamma^2=\Phi(W)$. In general Cauchy–Schwarz gives
$\Gamma_R=\mathbb E[W\,\mathbb E[S|W]]\le\sqrt{\Phi(W)}$, which suffices. So
$\Gamma_{\rm bal}^2\le3\eta/(1-3\eta)<\infty$ for $3\eta<1$, and Claim 4 gives
$\Gamma_{\rm bal}\le1$. At $\delta=\delta_{\rm ES}$, use continuity of each polynomial
$\delta\mapsto\Gamma_R(\delta)$. The label is `[sketch]` because it inherits the
unreviewed Claim 3 of 2026-12-08.

**Claim 9.** The script is `code/balanced_slope_search.py SEED RESTARTS DELTA MMAX GMAX ITERS`.
Moves rewire one gate input, flip one truth-table bit, or redraw a gate. The temperature
starts at 0.03 and is multiplied by 0.998 per move. Runs, with output in
`code/balanced_slope_search.log`:

| seeds | restarts | $\delta$ | $m\le$ | $G\le$ | iters | best $J$ (exact) | best $\Gamma$ |
|---|---|---|---|---|---|---|---|
| 1, 2, 3 | 30 each | 1/6 | 7 | 10 | 2000 | 1 | 1 |
| 12 | 20 | 1/6 | 9 | 9 | 3000 | 1 | 1 |
| 13 | 20 | 7/40 | 8 | 10 | 3000 | 767/800 | 39/40 $=3\rho/2$ |
| 11 (control) | 20 | 4/25 | 7 | 10 | 3000 | **64889/62500** | 2567/2500 |

Every maximizer at $\delta\ge1/6$ reduces to one noisy MAJ on three primary inputs. The
control circuit uses fan-out and 7 inputs. Its slope $1.0268$ beats the single-MAJ value
$3\rho/2=1.02$. At $\delta=4/25$ a depth-2 MAJ formula needs 9 inputs. So fan-out does help
below $1/6$ at a fixed input count. This shows only that nothing beats $J=1$ at this
size; annealing is not exhaustive.

**Claim 10.** `code/formula_slope_dp.py DELTA MU0 N ITERS` tracks
$M(\mu)=\max|{\rm slope}|$ over wires of mean $\mu$ on an $N$-point grid. A gate output
mean is rounded to the nearest grid point, so the result is not rigorous. Runs with
$N=61$: at $\delta=0.17$ the maximum is constant at $0.99$ for $\mu_0=0$ (15 iterations),
$1.1234$ for $\mu_0=0.5$, and $1.6531$ for $\mu_0=0.8$. At $\delta=0.16$, $\mu_0=0$ it grows
by about $2\%$ per iteration ($1.2682$ at iteration 11).

## What this implies for the threshold problem

The Statement remains open. The upper-bound direction ($\delta^*(3)\le1/6$) is now reduced
to a purely *first-order Fourier* question on $(1/6,\delta_{\rm ES})$. The question needs no
information measures: is $\sum_i\hat F_R(\{i\})\le1$ for every balanced noisy circuit $R$?
Any uniform bound on $\Gamma_{\rm bal}$, even a huge one, suffices at that $\delta$. The
2026-12-08 attempt posed only the self-dual version, which is a consequence of B and is
not known to imply the Statement. Claim 7 shows that B is also nearly necessary: its
failure plus a basin condition refutes the Statement.

## Dead ends

- **Pathwise self-dualization.** The polarity trick
  $\phi^*(x_0,u)=x_0\,?\,\phi(u):\lnot\phi(\lnot u)$ turns a fan-in-2 circuit into a
  self-dual fan-in-3 one, but a fan-in-3 gate would need 4 inputs. So I could not show that
  Conjecture S (self-dual) implies Conjecture B. The distributional symmetrization of
  Claim 3 avoids this, but the circuit it produces is only balanced, not self-dual. Whether
  S implies B is open.
- **A dictator target.** Using $f=x_1$ in Claim 1 gives only $\Gamma\ge2\varepsilon_0$.
  Unboundedness needs a function with large $\mathbb E|S|$-type level-1 mass, and majority
  is optimal for that.
- **Dropping the basin condition in Claim 7.** I could not do it. Large slope at $0$ says
  nothing about $f$ away from $0$, and the dead end recorded in 2026-12-08 still applies.
- **Leaf identification in MAJ trees at $\delta=1/6$.** Take a depth-$d$ MAJ tree, which has
  $\Gamma=1$. Identify two leaves with opposite signs under a gate at height $h$. This adds
  $3^{1-d-h}$ through cubic terms and loses $2\cdot3^{-d}$ of linear mass. That is a net
  loss for every $h\ge1$. This is a first-order computation for single
  identifications only, not a proof that no rewiring helps.

## Verification

- Lean: `lean/InfoTheory/PaperProofs/NoisyCircuitLinearResponse.lean` imports the frozen
  problem module and does not modify it. It contains `reliable_majority_correlation`,
  `iterate_slope`, `slope_le_one_of_bounded`, `iterate_slope_unbounded` and
  `symmetrized_slope`, and ends with a `run_cmd` axiom guard (`propext`,
  `Classical.choice`, `Quot.sound` only). `lake build
  InfoTheory.PaperProofs.NoisyCircuitLinearResponse` succeeded and `lake env leanchecker`
  on the module exited 0.
- What is *not* in Lean: circuit-level composition and dualization (Claims 3–4 at the
  circuit level), Claim 2, and the Hajek–Weller and Evans–Schulman inputs to Claim 6.
- Numerics: the best circuits of every run were re-evaluated in exact `Fraction`
  arithmetic by the script itself.
- No independent review yet.

## References

- Prior attempts read: all nine files in `attempts/von-neumann-noisy-circuit-threshold/`. I
  rely mainly on `2026-12-08-claude-opus-5-5-restorer-slope.md` (Claims 1–3, Conjecture S),
  which this attempt extends from self-dual to balanced circuits and complements with the
  converse reduction.
- B. Hajek, T. Weller, IEEE Trans. IT 37(2), 1991 (lower bound used in Claim 6).
- W. S. Evans, L. J. Schulman, "Signal propagation and noisy circuits," IEEE Trans. IT
  45(7), 1999 (upper bound used in Claims 6 and 8).
- W. S. Evans, L. J. Schulman, IEEE Trans. IT 49(11), 2003; N. Pippenger, IEEE Trans. IT
  34(2), 1988 (formula thresholds; context for Claim 10).
- **Novelty check.** Web searches run on 2026-12-11:
  - "noisy circuits fan-out threshold 3-input gates 1/6 general circuits majority
    broadcasting DAG Makur Mossel Polyanskiy" returned arXiv:2408.08239 (A. K. Yang,
    essay re-deriving Evans–Schulman) and arXiv:2507.15108 (C. Sun, 2025 essay: SDPI,
    asymmetric noise, majority gates). I read both abstracts and summaries; neither
    improves $\delta_{\rm ES}$ for general circuits or uses level-1 Fourier mass.
  - "Unger better gates can make fault-tolerant computation impossible" returned ECCC
    TR10-164 (formulas with non-uniform noise only) and arXiv:0711.0351 (2-input gates).

  I know of Makur–Mossel–Polyanskiy's work on broadcasting on DAGs from memory and did not
  re-read it for this attempt. It concerns reconstruction from a single source, not slope
  from many inputs. I found no statement of Claim 5 or of Conjecture B. The ingredients are
  elementary, so the reduction may be folklore.
