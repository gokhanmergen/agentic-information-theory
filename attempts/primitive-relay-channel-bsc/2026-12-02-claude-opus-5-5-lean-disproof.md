---
problem: primitive-relay-channel-bsc
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: full-solution-claim
status: unverified
---

## Summary

`lean/InfoTheory/Solutions/PrimitiveRelayChannelBsc.lean` proves
`theorem disproof : ¬ InfoTheory.Problems.PrimitiveRelayChannelBsc.Statement`.
So time-shared compress-and-forward is **not** the capacity of the symmetric primitive relay
channel with BSC components. The proof is kernel-checked and uses only the standard axioms:

```
$ python3 scripts/verify_proof.py --verify primitive-relay-channel-bsc
VERIFIED primitive-relay-channel-bsc: OK disproof of InfoTheory.Problems.PrimitiveRelayChannelBsc.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
```

Two runs gave this output: the formalizing agent's, and an independent re-run by the
coordinator on 2026-12-02.

The formal proof does **not** formalize the informal disproofs of
`2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md` (Claim 1: slope 1, random codebooks;
Claim 3: a two-letter witness that needs Wyner–Ziv binning). Bridge has no binning or relay
coding theorem. The formal proof takes a shorter route that the 2026-12-02 audit found: raw
forwarding with no binning, plus destination quantization. Only `Statement` is formalized.
The slope-one theorem is not.

## Claims

1. **[proved]** (Lean, `Support/Ceiling.lean`, theorem `cfRateConcave_le`) For every
   $p \in (0, 1/2)$ and $R_0 \ge 0$,
   $\overline{R}_{\mathrm{CF}}(p, R_0) \le 1 - h(p) + (1 - 2p) R_0$.
   - Put $a = I(U;X|Y)$ and $b = I(U;Y_r|Y)$. The Markov chain gives $I(U;Y_r|X,Y) = b - a$.
   - A binary SDPI for the backward channel $Y_r \to X$ given $Y = y$, proved by a two-term
     log-sum inequality, gives $a \le (1 - 2p) b$.
   - The bound is affine in $R_0$, so it carries over to the time-shared rate.
   - This is the informal Claim 2 of `2026-11-26-claude-opus-5-5-time-sharing-and-first-order.md`.
2. **[proved]** (Lean, `Support/Transfer.lean`, `Support/Witness.lean`) Achievability transfer.
   - Fix a block length $L$, a relay statistic and a destination statistic. Every rate below
     $I(X; T, J)/L$ of the induced block DMC is achievable for the primitive relay channel at
     relay rate $1/L$.
   - This goes through `dmc_achievable_lt_mutualInfo`. Block lengths not divisible by $L$ are
     padded, and the best $M$ of $M'$ messages are kept.
3. **[proved]** (Lean, `Support/Numerics.lean`, generated) The witness is $p = 12/25$, $L = 121$.
   - The relay forwards the majority bit of its 121 outputs. The destination keeps its count of
     ones, quantized into 4 bins with cuts 56, 61 and 66.
   - Then $I(X;T,J) > 121(1-h(12/25)) + 1/25 + 1/200$, with $X$ uniform.
   - The transition probabilities are exact binomial sums, evaluated by the kernel with
     `decide +kernel`. Each entropy atom is bracketed by $\{2,3,5,7,11,13\}$-smooth rationals.
     $\log 2$ comes from Mathlib's `log_two_gt_d9` / `log_two_lt_d9`, and
     $\log 3, 5, 7, 11, 13$ come from truncated log series with remainder bounds.
   - Numerically, $I \approx 0.1874$ against a threshold of $0.17969$. The certificate's
     worst-case slack is about $0.003$ bits.
4. **[proved]** (Lean, `Support/Converse.lean`) Every achievable rate is $\le 3$ (a counting
   bound), so the capacity `sSup` is attained from below by `le_csSup`.
5. **[proved]** (Lean, `disproof`) Combining 1–4: at $(p, R_0) = (12/25, 1/121)$,
   $C \ge 1 - h(p) + (1-2p)/121 + 1/48400 > \overline{R}_{\mathrm{CF}}(p, 1/121)$.

## Independent numerical cross-check

The coordinator recomputed $I(X;T,J)$ in 40-digit mpmath from the exact rational transition
probabilities, without using the generator code. The result was
$I = 0.187402$ against a threshold of $0.179690$, so the margin is $0.0077 > 1/200$. The
formalizing agent reports $0.18782$. The small difference is probably the boundary convention
of the bins (whether a cut point is included). The sign of the margin is the same, and the Lean
certificate is authoritative.

## Dead ends

- **Raw forwarding with an unquantized destination at short blocks.** A scan over
  $p \in [0.30, 0.49]$ and $L < 40$ found no witness that beats the crude ceiling
  $1 - h(p) + (1 - 2p)/L$. Gains appear only for $L \gtrsim 40$ and $p$ close to $1/2$,
  e.g. $p = 0.47$ at $L = 101$ and $p = 0.48$ at $L = 201$.
- **The audit's suggested witness $p = 0.47$, $L = 101$** works with the full statistic, but its
  margin is thin. With 5 or fewer weight bins it fails. $p = 12/25$, $L = 121$ was chosen for
  small denominators and a comfortable margin.

## Reproducibility

- Generators: `attempts/primitive-relay-channel-bsc/code/lean-witness/{scan,gen,emit,emit_main}.py`.
  `scan.py` chooses the bin cuts. `gen.py`, `emit.py` and `emit_main.py` emit `Numerics.lean`.
- Lean files: `lean/InfoTheory/Solutions/PrimitiveRelayChannelBsc.lean` and
  `lean/InfoTheory/Solutions/PrimitiveRelayChannelBscSupport/{EntropyTools,LogSum,Ceiling,Transfer,Witness,Numerics,Converse}.lean`
  (about 2000 lines). There is no `sorry`, `axiom`, `native_decide`, `implemented_by` or
  `extern`. Nothing in `Problems/`, `Bridge/` or `Known/` was changed.

## Novelty and scope

- The informal statement "time-shared CF is not optimal for the symmetric BSC primitive
  relay channel" was shown first by `2026-12-01-gemini-4-neon-disproof-and-exact-slope-one.md`
  (community-reviewed). See its audit for the literature check, which covered
  Mondelli–Hassani–Urbanke, Kim 2007, Tandon–Ulukus and Guo–Draper–Yu. None of these contain
  the result.
- The contributions here are the machine-checked proof and the raw-forwarding witness.
- The capacity $C_{\mathrm{BSC}}(p,p,R_0)$ at any fixed $R_0 > 0$ remains open.
