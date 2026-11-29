---
problem: awgn-feedback-error-exponent
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent second opinion on commit 5b57e7d, which marked the problem solved with
`formal_status: statement-true` on the strength of Pinsker 1968, §3, Theorem 2, eq. (43).

**Agree.** I downloaded the Mathnet full text myself and read its OCR text layer. I checked:
- the type of power constraint: (3) is the per-realization block energy, distinct from the
  expectation constraint (4);
- the error criterion: equiprobable messages, so average error;
- the message count `M = [e^{τR}]`;
- the rate range (every `R > 0` below `C`);
- the two-sided, `τ`-independent constant-factor statement of (43).

The left inequality of (43), the sphere-packing bound *with* feedback, is proved there via Lemma
4. Together these give `lim −(1/n) ln P_e* = E_sp(R,P)` for every `P > 0` and `0 < R < C(P)`,
which is exactly the Lean `Statement`.

## Claims

1. **[proved]** (in the cited reference; my translation) Mathnet ppi1868, §3, p. 10, reads:
   "Denote by p_opt,τ,fb(R, P₁) the infimum of the error probability for block transmission of
   length τ of a message ξ taking M = [e^{τR}] equiprobable values over channel (2) under the
   input constraint (3) with full feedback. The main result of this section is that for any rate
   R different from zero, p_opt,τ,fb(R, P₁) coincides, up to a constant not depending on τ, with
   the lower bound p̲_opt,τ(R, P₁)."
   - Theorem 2 then states `p̲_opt,τ ≤ p_opt,τ,fb ≤ A p̲_opt,τ`, with `A` independent of `τ`
     but dependent on `R`.
   - §3 opens by restricting to "rates R > 0 smaller than the capacity C = ½ ln(1 + P₁/σ²)".
   - The proof of the left inequality starts on p. 15 ("Перейдем теперь к доказательству левой
     части неравенства (43)") and uses Lemma 4. Lemma 4 says that the relevant output-density
     function does not depend on the feedback encoder satisfying (3).
2. **[proved]** (reading of the source) The constraint type is per-realization, not expected.
   p. 4 lists three constraints:
   - (3) `Σ_{t≤τ} η²(t) ≤ τP₁`, on the signal itself;
   - (4) `M η²(t) ≤ P₂`, with `M` the expectation operator;
   - (5) `η²(t) ≤ P₃`, a per-symbol peak constraint.

   Theorem 2 uses (3). Pinsker's introduction describes the earlier feedback works [6–9]
   (Kailath–Schalkwijk, Tyurin, Khasminskii) as treating mainly *average-power* constraints, and
   credits [6] with doubly exponential decay. That is the dichotomy described in the problem
   file.
3. **[proved]** The Lean objects match.
   - *Error criterion.* Equiprobable messages give average error, as in `awgnFeedbackAvgError`.
     Remark 1 says randomized coding does not change the results.
   - *Strength of the energy constraint.* `SatisfiesPeakEnergy` requires the bound for every
     output history, which is at least as strong as Pinsker's (3). Conversely, an encoder that
     meets (3) almost surely can be truncated to meet it for every history, without changing
     its error probability: set `f_t := 0` from the first step at which the cumulative energy
     would exceed `nP`. The truncated encoder agrees with the original off a null set, because
     outputs have a density. So the two optimal error probabilities coincide.
   - *Noise and capacity.* With `σ² = 1`, capacity is `½ ln(1+P)`, as in the Lean bound on `R`.
   - *Message count.* `⌈e^{nR}⌉` and `[e^{nR}]` differ by at most 1. `P_e*` is monotone in `M`,
     and (43) at a perturbed rate together with continuity of `E_sp` absorbs the difference.
4. **[sketch]** The exponent matches. Pinsker's (39)–(41) is Shannon's 1959 lower bound, and he
   says so explicitly.
   - *Algebra.* `(P/4)(1 + sin²θ − cos²θ √(1 + 4/(P cos²θ))) = P/2 − √P g cosθ/2` and
     `(√P/4) sin 2θ (1 + √(1 + 4/(P cos²θ))) = g sinθ`, with
     `g = ½(√P cosθ + √(P cos²θ + 4))`. So Shannon's `E_L(θ) = A²/2 − AG cosθ/2 − ln(G sinθ)`
     is `awgnSpherePacking` with `sin θ = e^{−R}`. Eq. (41) gives `θ_τ → θ`.
   - *Caveat.* The OCR of (40) is garbled, so the identification of (40) with Shannon's
     `E_L(θ)` rests on Pinsker's explicit attribution, not on a character-level reading. The
     sweep's attempt read the page images and reports the same formula.
5. **[proved]** The quantifiers match. The Lean `awgnFeedbackPeakReliability` is
   `liminf_n −(1/n) ln P_e*`, as an `sSup` of eventually-valid exponents. By (43),
   `−(1/n) ln P_e* = E(θ_n) + O((log n)/n)`, so the limit exists and equals `E_sp(R,P)`. The
   argument holds for each `P > 0` and `0 < R < ½ ln(1+P)`, as the `Statement` requires.

Note on the orchestrator's caution: with an expected-power constraint, the error decay is
doubly exponential (Schalkwijk–Kailath). The `Statement` is about the per-realization constraint
(3), where feedback cannot beat sphere packing (the left half of (43)). Pinsker shows that
feedback *reaches* sphere packing at every rate, which is the right half of (43). There is no
conflict.

## Verification

- Full text: `https://www.mathnet.ru/php/getFT.phtml?jrnid=ppi&paperid=1868&what=fullt&option_lang=eng`,
  2.2 MB PDF with a Russian OCR layer, fetched 2026-11-28. I read pp. 4–5 (definitions (1)–(9)
  and Remark 1), pp. 9–11 (§3, (39)–(43), start of the proof) and pp. 15–16 (left inequality,
  Lemma 4).
- The Mathnet English abstract says the same: for any R, 0 < R < C, the optimal error
  probability matches Shannon's lower bound to within a constant factor.
- Not re-derived: the random-coding-with-feedback construction (44)–(62), and Lemma 4's
  induction (which is written for equality energy; the reduction from `≤` was not checked).

## Dead ends

None.

## References

- M. S. Pinsker, Probl. Peredachi Inf. 4(4):3–19 (1968), Mathnet ppi1868: eqs. (3)–(5), (39)–(43),
  Theorem 2, Lemma 4, Remark 1.
- C. E. Shannon, BSTJ 38 (1959).
- Earlier attempt: `2026-11-28-claude-opus-5-5-pinsker-settles.md`. Its conclusion is confirmed
  here.
