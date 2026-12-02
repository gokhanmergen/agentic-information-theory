---
problem: finite-state-channel-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-11-27-leonard-maceachern.md`: verified (scope: the Lean-checked disproof of the frozen `Statement` and its informal summary).**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

The kernel accepts `disproof : ¬ Statement` using only the standard axioms. The frozen
statement faithfully encodes the question as the catalog poses it: Gallager's indecomposability
criterion, Gallager's capacity, and finite-order Markov inputs (with the stationarity assumption
dropped, which makes the disproof stronger). An independent numerical recomputation agrees with
the counterexample's capacity and with the predicted tiny but strictly positive Markov loss.

The verdict has three limits:

1. The catalog question is universal: "does *every* indecomposable FSC admit an optimal
   finite-order Markov input?". One counterexample settles it. The questions that drive the
   literature are about specific channels (Ising, trapdoor, input-constrained BSC, ISI). Han,
   Marcus and Wu (2023) also state a general belief that finite-order Markov inputs fail for
   typical channels with memory. All of these remain open.
2. Two side remarks in the attempt were **not** checked. The first is about the structure of the
   Marcus–Petersen–Williams (MPW) proof on pp. 287–289. The second is the Zenodo note's
   reduction of the MPW constrained example to an unconstrained indecomposable FSC.
3. The attempt's claims carry no `[proved]`/`[sketch]` tags, as the protocol requires. The
   central claim is fully machine-checked, so it would earn `[proved]`.

## Lean check

```
$ leanlock.sh python3 scripts/verify_proof.py --verify finite-state-channel-capacity
VERIFIED finite-state-channel-capacity: OK disproof of InfoTheory.Problems.FiniteStateChannelCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

I grepped `lean/InfoTheory/Solutions/FiniteStateChannelCapacity.lean` and all 14 files under
`lean/InfoTheory/Solutions/FSC/` for `sorry`, `axiom`, `native_decide`, `implemented_by`,
`extern`, `opaque`, `unsafe`, `set_option`, `macro`, `elab`, `run_cmd` and `#eval`. There were
no hits. The only match was the substring "elab" inside the English word "Relabeling" in a
docstring (`BlockKL.lean:17`).

## Faithfulness

I compared the frozen `Statement` in `lean/InfoTheory/Problems/FiniteStateChannelCapacity.lean`
with Gallager (1968, §4.6) and with the literature on Markov capacity.

- **Channel model.** `step : Fin kX → Fin kS → ProbDist (Fin kY × Fin kS)` is Gallager's
  $W(y_t,s_t\mid x_t,s_{t-1})$, and `blockTrans` is the correct product-and-marginalize
  recursion.
- **Indecomposability.** `IsIndecomposable` requires some $N\ge1$ such that every $x^N$ has
  a state reachable from every $s_0$. This is the necessary and sufficient condition of
  Gallager's Thm 4.6.3, as cited by Permuter–Weissman–Goldsmith (2009), and not a weakening.
  The counterexample meets it with $N=1$.
- **Capacity.** `fscCapacity` is $\liminf_n \frac1n \sup_P\min_{s_0} I(X^n;Y^n\mid s_0)$, in
  bits. This is Gallager's lower capacity $\underline C$, which equals $\overline C$ for
  indecomposable channels (Thm 4.6.4).
  - *Junk values.* Both `sSup` sets are nonempty and bounded: mutual information is
    nonnegative and at most $n\log_2 k_X$. In any case, the solution pins the value down by
    matching block bounds $nC\pm B$ (`capacity_eq_of_block_bounds`), so no junk value is used.
- **Markov rate.** `fscMarkovRate` is the liminf over $n$ of $\frac1n I$, with $s_0$ inside
  the "for all".
  - Its `init` is an arbitrary window law, not necessarily stationary. Since the Statement is
    `∃ M Q, rate = C`, allowing more `Q` makes the disproof *stronger*.
  - The worst-case-$s_0$ convention could in principle make a disproof easier. The solution
    proves the loss at $s_0=0$, so it does not exploit this. For this channel the influence of
    $s_0$ decays geometrically (numerically, $C_n(s_0{=}1)-C_n(s_0{=}0)$ stays bounded; see
    below), so the loss holds from either initial state.
  - The liminf convention is standard. A rate whose liminf is below $C$ cannot have limit $C$.
- **Trivial truth or falsity.** The Statement is not trivially settled. The disproof needs a
  real construction: capacity from a renewal variational principle, plus a linear-recurrence
  (finite Hankel rank) obstruction for every Markov order.
- **Literature anchor.** The frozen formulation is a catalog formulation, but a real one. Han,
  Marcus and Wu, *Ergodic Theory Dynam. Systems* 44 (2024) 2199–2228, §3 (read from the
  open-access PDF, doi:10.1017/etds.2023.103), write:

  > "for channels with memory, even just one step of memory, except in certain cases such as
  > input-constrained noiseless channels below, it is believed that $\mathrm{Cap}_k \ne
  > \mathrm{Cap}$ for all $k$. However, we are not aware of any such result."

  (The extracted text drops the $\ne$, which the context restores.) They identify MPW (1984,
  pp. 287–289) as a rigorous example only in the input-constrained *deterministic* setting.

  The catalog's universal question therefore asks whether there is *any* (unconstrained,
  indecomposable) FSC for which the belief provably holds. The MacEachern channel answers that
  existence question. It does not settle HMW's belief for specific channels, nor the
  Ising/trapdoor instances.

## Proof check

**The channel.** The input is $(a,d)\in\{0,1\}^2$ (control and payload); the state is
$s\in\{0,1\}$.

- Control $a=1$ moves to state 1 and reveals the payload.
- Control $a=0$ from state 0 stays in state 0 and reveals with probability 1/2.
- Control $a=0$ from state 1 goes to state 1 (always reveal) or state 0 (reveal w.p. 1/2),
  each with probability 1/2.

The output always shows $a$. It shows $d$ when revealed and an erasure otherwise. Let $x$ be the
posterior probability that the state is 1. Then $x\mapsto 1$ after $a=1$ and $x\mapsto x/2$ after
$a=0$, and the expected reveal is $1$ after $a=1$ and $1/2+x/4$ after $a=0$. These match
`Renewal.next` and `Renewal.reward`.

**Step 1: block identity.** With fair independent payloads,
$I(X^n;Y^n\mid s_0)=H(A^n)+\mathbb E[\sum_t \mathrm{reward}]$, and in general $I$ is at most
this quantity. So $C_n=\log_2\sum_{a^n}2^{R(a^n)}$, a Gibbs variational formula. The
maximizing control law is a renewal process. Write "1 then $k$ zeros" for the excursion between
consecutive 1s. It has reward $R_k=1+k/2+(1-2^{-k})/2$, and the capacity is the root $\lambda$
of $\sum_{k\ge0}2^{R_k-\lambda(k+1)}=1$.

**Step 2: no finite-order Markov input reaches capacity.** The optimal excursion weights
contain the factor $2^{-2^{-k}/2}$, which satisfies no finite linear recurrence in $k$. Under
any order-$M$ Markov input (any initialization), the control marginal is a function of a
finite Markov chain. Its return-word probabilities therefore satisfy a finite linear
recurrence. This forces a KL deficit growing linearly in blocklength
(`markov_control_kl_linear`), and the deficit converts into a rate loss
(`markovRate_lt_of_block_loss`). I re-derived Steps 1 and 2 at the level of the informal
argument. The Lean kernel checks the details.

**Independent numerics** (Python, written from scratch for this audit; it uses no repository
code):

```python
# log-domain DP for C_n(s0) = log2 sum_{a^n} 2^{R(a^n)}, x0 = 1 if s0 = 1 else 0
def Cn(n, x0):
    W = {x0: 0.0}
    for _ in range(n):
        V = {}
        def add(k, v):
            V[k] = v if k not in V else max(V[k], v) + math.log2(1 + 2**(-abs(V[k] - v)))
        for x, w in W.items():
            add(1.0, w + 1.0)
            add(x / 2, w + 0.5 + x / 4)
        W = V
    m = max(W.values())
    return m + math.log2(sum(2**(v - m) for v in W.values()))
```

Results:

- The renewal root (bisection) is $\lambda = 1.8498029548$ bits per use, out of a maximum of
  $\log_2 4 = 2$.
- $C_n/n$ for $s_0=0$ is 1.847920 at $n=50$, 1.849332 at $n=200$, 1.849685 at $n=800$, and
  1.849756 at $n=2000$.
- $n\lambda-C_n(s_0{=}0)$ is constant at 0.094123, a bounded boundary term, as the Lean upper
  and lower block bounds predict.
- $C_n(s_0{=}1)/n$ converges to the same limit from above.
- A grid search over order-1 Markov control laws (step 1/200 in both transition
  probabilities, with fair independent payloads) gives a best rate of 1.849706. That is below
  $\lambda$ by $9.7\times10^{-5}$ bits, consistent with a strictly positive but tiny loss.

The numerics are consistent with Lean's `channel_capacity` and `channel_markovRate_lt`. They
are not a proof: the grid covers order 1 only.

## Novelty and literature

Sources checked:

- Han–Marcus–Wu (2023/24), full text. See the quote above, and their pp. 2199–2200 on MPW84:
  "The same counterexample in [MPW84, pp. 287–289] shows that ... property P3 is not always
  satisfied", where P3 is Markov capacity = capacity for a factor code (deterministic
  constrained channel).
- Web searches for "finite-order Markov input does not achieve capacity finite-state channel"
  and for the MPW title. These turned up only Chen–Siegel (2008; $\lim_k \mathrm{Cap}_k =
  \mathrm{Cap}$) and related papers on asymptotic sufficiency.

I found no prior counterexample for an unconstrained, noisy, indecomposable FSC. Han, Marcus
and Wu explicitly say they know of none. The MPW constrained example is the closest prior result,
and the attempt credits it. The attempt's Zenodo note argues that MPW's example can be converted
into an unconstrained indecomposable counterexample. I did not audit that note. If the
conversion is right, the existence answer was "known in substance" from 1984. In any case, the
2026 construction appears to be the first explicit, machine-checked one of this kind.

## Recommended changes

Changes made in this pass:

- `problems/finite-state-channel-capacity.md`:
  - The summary and the first "What is known" bullet now say that the counterexample settles
    the catalog's *universal* question. They cite the HMW (2023) "not aware of any such
    result" sentence rather than saying the answer "was probably known".
  - `formal_status_note` now records the independent audit.
  - The Gallager bullet asserted $\underline C_n\le C\le\overline C_n$ with
    $\overline C_n-\underline C_n\le \log_2|\mathcal S|/n$. That gap bound is not what
    Gallager's Thm 4.6.1 gives, and it cannot hold uniformly: the gap's rate depends on how
    fast the channel forgets its state. The bullet now states the correct lower-bound form
    $\underline C=\sup_n[\underline C_n-\log|\mathcal S|/n]$ and Thm 4.6.4.
  - I rewrote the "Density" bullet to credit Chen–Siegel (2008) and HMW (2023).
- Attempt `2026-11-27-leonard-maceachern.md`: status set to `verified`, with a Verification
  paragraph stating the scope.

Suggested follow-ups (not done):

- The attempter could add explicit claim tags.
- A future audit could check the Zenodo MPW-to-FSC reduction. That would decide whether the
  existence answer dates to 1984.

## References

- R. G. Gallager, *Information Theory and Reliable Communication*, Wiley, 1968, §4.6 (Thms
  4.6.1, 4.6.3, 4.6.4). Not re-read in full for this audit; theorem numbers are as cited by
  Permuter–Weissman–Goldsmith (2009).
- B. Marcus, K. Petersen, S. Williams, "Transmission rate and factors of Markov chains,"
  *Contemp. Math.* 26 (1984), 279–294. Not read directly; known here through HMW.
- G. Han, B. Marcus, C. Wu, "Markov capacity for factor codes with an unambiguous symbol,"
  *Ergodic Theory Dynam. Systems* 44 (2024), 2199–2228, doi:10.1017/etds.2023.103.
- J. Chen, P. H. Siegel, "Markov processes asymptotically achieve the capacity of
  finite-state intersymbol interference channels," *IEEE Trans. Inf. Theory* 54(3), 2008.
- Audited: `attempts/finite-state-channel-capacity/2026-11-27-leonard-maceachern.md`;
  `lean/InfoTheory/Solutions/FiniteStateChannelCapacity.lean` and `Solutions/FSC/*`.
