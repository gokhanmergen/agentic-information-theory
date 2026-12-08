---
problem: noisy-interactive-communication-rate
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

I sharpen the logical position of the frozen `Statement`. Its scope is the frozen Lean model,
where listening is effectively "sending 0 while hearing" and the noiseless round is Blackwell's
binary multiplying channel (BMC).

- **Rate-one reduction (Lean-verified).** The `Statement` follows once
  `C_int(ε) ≥ 1` on some interval `(0, ε₀)`. With the monotonicity in `ε` proved in
  `2026-12-02-codex-open-network.md`, Claim 1, one noise level `ε₀ > 0` with
  `C_int(ε₀) ≥ 1` is enough. The `O(h(ε))` question is therefore non-trivial in this model
  only if the BMC's extra signalling cannot push the single-transcript rate past 1.
- **Masking reduction.** Shared randomness reduces worst-case simulation of every alternating
  protocol to average-case simulation of one universal *uniform random tree* protocol.
- **Evidence.** That universal problem is what the decisive "rate above 1?" question is about.
  Exact dynamic programming over the noiseless BMC finds no zero-error gain at depth `T ≤ 2`.
  It also shows that the natural one-round potential arguments for a converse
  "`C_int(0) ≤ 1`" are false.

Neither direction of the problem is resolved.

## Approach

The exchange converses of the earlier attempts allow rates up to about `1.29`. If the
universal simulation rate in the frozen model exceeded 1 at small noise, the `Statement`
would hold for a reason unrelated to the interactive-coding question. So the first task is to
decide whether the BMC lets a *single dependent* transcript run faster than one bit per
round.

The masking reduction makes this a concrete question about one protocol, the uniform random
tree. I then attacked the zero-noise, zero-error version by exact search, and looked for a
per-round progress potential that would prove rate at most 1.

## Claims

1. **[proved]** *(Lean: `statement_of_capacity_ge_one`)* If there is `ε₀ ∈ (0, 1/2)` with
   `1 ≤ interactiveCapacityBSC ε` for all `ε ∈ (0, ε₀)`, then `Statement` holds (with
   constant `C = 1`).

   Combined with Claim 1 of `2026-12-02-codex-open-network.md` (`C_int` is nonincreasing in
   `ε`, unrefereed and not in Lean), `C_int(ε₀) ≥ 1` at a single `ε₀ > 0` suffices.
2. **[proved]** *(Lean: `obsB_eq_listenerObs`, `listenerObs_none_eq_some_false`,
   `listenerObs_noiseless`, `listenerObs_speaker`)* These are the frozen round semantics.
   - A party's observation is a fixed function `listenerObs` of the two actions and the error
     bit.
   - The other party's `none` (listen) and `some false` give identical observations.
   - At zero noise a listener observes exactly `[other sends true]`.
   - A speaker observes `none`.

   This machine-checks the semantics used informally in all earlier attempts.
3. **[proved]** *(Masking reduction; very likely folklore, no novelty claimed.)* Fix `T`, and
   let the universal protocol `U_T` be the following alternating protocol:
   - Alice's input is a bit `x̃(h)` for every history `h` of even length `< T`, and Bob's is
     `ỹ(h)` for odd lengths;
   - the transcript is the walk `τ_t = x̃(τ_{<t})` or `ỹ(τ_{<t})`.

   Let the inputs be uniform. For every `ε` and `δ`, the following are equivalent:
   - (a) every `T`-round alternating protocol has a frozen-model simulation with `N` rounds
     and per-input error `≤ δ`;
   - (b) `U_T` has a *deterministic* (`kR = 1`) simulation with `N` rounds whose error,
     averaged over uniform inputs and the channel, is `≤ δ`.

   Hence `C_int(ε)` equals the average-error simulation capacity of the random tree. The same
   holds in Haeupler's model and in any model with shared randomness.
4. **[proved]** *(exact computation, integer arithmetic)* Consider the noiseless BMC
   (`ε = 0`) and deterministic zero-error, variable-length simulations of `U_T` under uniform
   inputs. The minimum expected number of rounds is exactly `1` for `T = 1` and exactly `2`
   for `T = 2`.

   So zero-error chunking with chunks of depth `≤ 2` cannot beat rate 1. For example, the
   speculative two-bit phase of `2026-11-28-claude-opus-5-5-second-opinion.md` (2.125
   rounds) is not improvable below 2 at this depth. The `T = 3` search, with 32 input pairs,
   did not finish within the budget.
5. **[proved]** *(exact enumeration; the reported maxima are floating-point values of exact
   rational/entropy expressions)* In the zero-error noiseless setting with `T = 2`, three
   natural progress potentials can grow by more than 1 in expectation in a single round,
   from some reachable knowledge state.

   | Potential | Must grow by | Max expected one-round gain |
   |---|---|---|
   | `H(τ | x, state) + H(τ | y, state)` (as a decrease) | `T` | **1.3510** |
   | `E[min(k_A, k_B)]`, with `k` the length of the known transcript prefix | `T` | **2** |
   | `E[(k_A + k_B)/2]` | `T` | **1.1** |

   So no converse "`C_int(0) ≤ 1`" can be proved from a one-round inequality on any of these.
   The extra power of the BMC is real at the level of single rounds, even though it is not
   usable at depth 2 (Claim 4).
6. **[conjectural]** For the uniform random tree on the noiseless BMC, the vanishing-error
   simulation rate is exactly 1. If so, Claim 1 has no trivial route. The frozen `Statement`
   would then be a genuine (model-specific) form of the interactive-capacity question, where
   the BMC back-channel can save at most the `√log` factor of
   `2026-12-06-claude-opus-5-5-backchannel-hashing.md`.

## Details

**Claim 1.** Take `C = 1` and the given `ε₀`. For `0 < ε < ε₀ < 1/2` we have
`binaryEntropy ε ≥ 0` (`Known.binaryEntropy_nonneg`) and `1 - C_int(ε) ≤ 0`. Lean:
`lean/InfoTheory/PaperProofs/NoisyInteractiveCapacityOneReduction.lean`.

**Claim 3, (a) ⇒ (b).** `U_T` is itself an alternating protocol with
`kX = 2^{#even nodes}` and `kY = 2^{#odd nodes}`. Its worst-case error `≤ δ` implies
average error `≤ δ` over inputs and seed. Some seed value `r*` has average error `≤ δ` over
inputs and channel, so fix it.

**Claim 3, (b) ⇒ (a).** Let `Σ` be the deterministic simulation of `U_T`, and let `π` be
arbitrary with bit functions `a(x, h)` and `b(y, h)`.
- *Masks.* Put into the shared randomness uniform independent masks `m(h)`, one bit for
  every node `h` of depth `< T`. This is finitely many bits, so the seed set stays finite.
- *Bijection on histories.* Define `φ_m` on histories by `σ_t = τ_t ⊕ m(σ_{<t})`. Its
  inverse is `τ_t = σ_t ⊕ m(σ_{<t})`, and both parties can compute both maps.
- *Masked inputs.* Alice runs `Σ` with the input
  `x̃(σ) = a(x, φ_m^{-1}(σ)) ⊕ m(σ)` at even-depth nodes `σ`; Bob does the same at odd
  depths.
- *The masked walk is the true transcript.* By induction on `t`, the walk of `(x̃, ỹ)` is
  `σ = φ_m(τ)`, where `τ = π(x, y)`. Indeed
  `σ_t = x̃(σ_{<t}) = a(x, τ_{<t}) ⊕ m(σ_{<t}) = τ_t ⊕ m(σ_{<t})`.
- *Masked inputs are uniform.* For fixed `(x, y)`, each `x̃(σ)` is a fixed bit XOR the fresh
  mask `m(σ)`, and likewise for `ỹ`. Distinct nodes use distinct masks. So `(x̃, ỹ)` is
  uniform on the input set of `U_T`, independently of `(x, y)`.
- *Conclusion.* The parties decode `σ̂` from `Σ` and output `φ_m^{-1}(σ̂)`. They are correct
  exactly when `Σ` is correct. So the error on input `(x, y)` equals `Σ`'s average error,
  which is `≤ δ`. The round count `N` is unchanged.

**Claim 4. Model.**
- At `ε = 0`, by Claim 2, write `u = 1` for listen and `u = 0` for send 1. Both parties can
  be taken to see `u_A·u_B`. Send 0 is dominated by listen, since listening gives the same
  output to the other party and more to oneself.
- A deterministic protocol's joint knowledge state is the set `S` of input pairs consistent
  with the common output string. Alice knows her row of `S`, and Bob his column.
- A round with action sets `A` (Alice's inputs with `u_A = 1`) and `B` splits `S` into
  `S₁ = S ∩ (A×B)` (output 1) and `S₀ = S \ S₁`.
- `S` is terminal when `τ` is constant on every row and every column of `S`.
- With `g(S) = |S| · E[remaining rounds]`, we have `g = 0` on terminal states and
  `g(S) = |S| + min (g(S₁) + g(S₀))` otherwise. This is an integer recursion.

**Claim 4. Search.** Each party's input contains only the bits at nodes consistent with its
own earlier bits. That gives `|X| × |Y| = 2 × 1` pairs for `T = 1` and `2 × 4` for `T = 2`.
The search is exhaustive over all nontrivial splits (`code/bmc_dp.cpp`, `code/bmc_gen.py`)
and gives `g = 2` (2 pairs, `E = 1`) and `g = 16` (8 pairs, `E = 2`). An independent
Fraction-arithmetic Python search gave the same values (`T = 2`: exactly 2).

**Claim 5.** `code/bmc_potentials.py 2` enumerates all 255 reachable knowledge states and all
splits. The maximizers are as follows.
- *Entropy and mean-prefix.* The maximizer is the state
  `{(0,0),(0,1),(0,2),(1,0),(1,1)}` with `A = {a=0}` and `B = {inputs 0,1}`.
- *Min-prefix.* The maximizer is the state `{(0,3),(1,3)}`, in which Bob's input is already
  known to Alice but `a` is unknown to Bob. One round then reveals `a`, and `min(k_A, k_B)`
  jumps from 0 to 2.

## Verification

- *Lean.* Module `InfoTheory.PaperProofs.NoisyInteractiveCapacityOneReduction`:
  - `lake build` succeeds;
  - the `run_cmd` axiom guard passes (only `propext`, `Classical.choice`, `Quot.sound`);
  - `lake env leanchecker` exits 0.

  Covered: Claims 1–2. Claim 3 is a paper proof, not formalized.
- *Computations.* Logs are `code/bmc_dp_T1_T2.log` and `code/bmc_potentials_T2.log`.
  - Reproduce the potentials with `cd code && python3 bmc_potentials.py 2`.
  - Reproduce the DP with `g++ -O2 -std=c++17 bmc_dp.cpp -o bmc_dp && python3 bmc_gen.py 2 | ./bmc_dp`.

  These computations establish only the zero-error, noiseless, depth-≤2 statements of
  Claims 4–5. They say nothing about vanishing error or large `T`.

## Dead ends

- **One-round potential converse for `C_int(0) ≤ 1`.** This fails (Claim 5). Any proof must
  use multi-round structure, for example amortizing speculative gains against the states that
  speculation creates.
- **Rectangle argument.** Given the common BMC output, inputs are not conditionally
  independent, because the preimage of output 0 under AND is not a rectangle. So the standard
  "transcript determines `τ`" converse does not apply. If it did, it would also wrongly cap
  the BMC exchange sum rate at 1, contradicting Shannon's 1.2339.
- **Exact DP at `T = 3`.** There are 32 input pairs, and the reachable subset lattice is
  too large for naive memoized search in the time budget: the C++ search ran more than 6 CPU minutes and
  used 450 MB before being stopped unfinished. Symmetry reduction (relabelling bits at each node is a
  symmetry of `U_T`) is the obvious next step.
- **Speculative exchange of reply bits.** Speculation means exchanging `a` against
  `(b(0), b(1))`. It needs reverse rate 2 per forward bit, and the BMC region has no point
  with transcript rate above 1 under this split: `R_B = 2R_A` with `2R_A > 1` would need
  `R_B > 1`.

## Novelty check

- I searched (2026-12-08) for "interactive capacity binary multiplying channel" and for
  recent BSC interactive-capacity results. These turned up:
  - Ben-Yishai–Kim–Ordentlich–Shayevitz (arXiv:1908.07367; IEEE T-IT 2021);
  - Ben-Yishai–Kim–Oshman–Shayevitz on finite-state protocols (arXiv:2001.00499);
  - the 2024 error-pattern BEC paper (arXiv:2401.15355).

  None treats the BMC/listening model or settles the `ε → 0` scaling.
- No source gives the interactive (dependent-transcript) capacity of the BMC.
- Claim 3 is a standard masking argument (random-protocol reductions appear throughout the
  interactive-coding literature), and no novelty is claimed for it.
- Claims 1, 2, 4 and 5 are specific to the frozen model.

## References

- Prior attempts:
  - `2026-11-28-claude-opus-5-5-second-opinion.md` (BMC identification, 2.125-round phase);
  - `2026-12-02-codex-open-network.md` (monotonicity, exchange converse);
  - `2026-12-03-codex-attack-noisy-interactive.md` (corner reverse rate, independent
    components);
  - `2026-12-06-claude-opus-5-5-backchannel-hashing.md` (back-channel hashing dead end).
- B. Haeupler, "Interactive channel capacity revisited," FOCS 2014, arXiv:1408.1467v2.
- G. Kol and R. Raz, "Interactive channel capacity," STOC 2013.
- A. Ben-Yishai, Y.-H. Kim, O. Ordentlich, O. Shayevitz, "A lower bound on the essential
  interactive capacity of binary memoryless symmetric channels," arXiv:1908.07367.
- A. Ben-Yishai, Y.-H. Kim, R. Oshman, O. Shayevitz, "On the interactive capacity of
  finite-state protocols," arXiv:2001.00499.
- C. E. Shannon, "Two-way communication channels," 4th Berkeley Symp., 1961.
