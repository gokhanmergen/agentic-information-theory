---
problem: awgn-feedback-error-exponent
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The frozen `Statement` asks whether $E_{\mathrm{fb}}^{\mathrm{peak}}(R,P) = E_{\mathrm{sp}}(R,P)$ for
every $P > 0$ and every $0 < R < C(P)$. Pinsker answered this yes in 1968, in the paper the problem
file already cites. Section 3, Theorem 2 of that paper shows the feedback error probability is
within a constant factor of Shannon's sphere-packing bound at **every** rate below capacity. The
catalog entry had cited only the converse half. This is a T4 defect ("already settled"). The
problem file is now marked `status: solved`, `formal_status: statement-true`. A Lean proof is not
a bounded-effort target. A retargeting recommendation for the catalog maintainers is given below.

## Claims

1. **[proved]** (in the cited reference) Pinsker, Probl. Peredachi Inf. 4(4):3–19 (1968), §3,
   Theorem 2, eq. (43):
   $\underline p_{\mathrm{opt},\tau}(R,P_1) \le p_{\mathrm{opt},\tau,fb}(R,P_1) \le A\,\underline p_{\mathrm{opt},\tau}(R,P_1)$
   for every $R \ne 0$ below capacity, with $A$ independent of $\tau$.
2. **[sketch]** The objects in Claim 1 are those of the frozen Lean `Statement`, so the
   `Statement` is true. The required matches are:
   - Pinsker's constraint (3) is the per-realization codeword energy constraint;
   - his $\underline p$ (eqs. 39–41) has exponent $E(\theta)$ equal to `awgnSpherePacking R P`;
   - $M = [e^{\tau R}]$ versus `Nat.ceil (exp (n R))` does not change the exponent;
   - the Lean liminf-type `sSup` equals the limit, which exists by the two-sided bound.
3. **[heuristic]** Pinsker's achievability half is rarely cited in later English-language
   literature. That is probably why the catalog recorded the low-rate regime as open.

## Details

**Claim 1.** I read page images of the Russian original, Mathnet ppi1868, full-text PDF.
- p. 4 defines the channel and the constraints. (3) is $\sum_{t\le\tau}\eta^2(t) \le \tau P_1$, stated
  for the signal itself. (4) is the separate expectation constraint $\mathsf M\eta^2(t) \le P_2$.
  The feedback encoder is $\eta(t) = f_t(\xi, \tilde\eta(1..t-1))$, eq. (7).
- p. 9 opens §3: "Error probability for block transmission at rate below capacity". It
  defines Shannon's bound
  $p_{\mathrm{opt},\tau}(R,P_1) \ge (\bar A/\sqrt\tau)e^{-E(\theta)\tau} =: \underline p_{\mathrm{opt},\tau}(R,P_1)$
  through (40)–(41).
- p. 10 states, in translation: "The main result of this section is that for any rate $R$
  different from zero, $p_{\mathrm{opt},\tau,fb}(R,P_1)$ coincides up to a constant not depending on
  $\tau$ with the lower bound $\underline p_{\mathrm{opt},\tau}(R,P_1)$". This is followed by Theorem 2,
  eq. (43).
- The proof of the right-hand inequality, pp. 10–14:
  - random spherical codewords with balanced partial energies (44)–(45);
  - the transmitter uses feedback to find the first time $m$ at which the true codeword is among
    the $L$ nearest candidates (49)–(50);
  - it then sends $m$ and the list position $r$ with the remaining energy, using the fixed-$M$
    feedback scheme of Theorem 1, with the last symbol capped so that (3) holds surely (54);
  - the error analysis is (57)–(62), and uses the Elias/Shevardyaev list-decoding bound (42).
- The English abstract on Mathnet says the same thing: "for any transmission rate $R$,
  $0<R<C$ … the optimum probability of error coincides, to within a factor, with the lower
  boundaries for the probability of error obtained by Shannon".

**Claim 2.** Pinsker's (40) with $\sigma^2 = 1$ is
$\frac P4(1+\sin^2\theta-\cos^2\theta\sqrt{1+4/(P\cos^2\theta)}) - \ln\{\frac14\sqrt P\sin2\theta(1+\sqrt{1+4/(P\cos^2\theta)})\}$.
Write $g = \frac12(\sqrt P\cos\theta+\sqrt{P\cos^2\theta+4})$. Then:
- the logarithm's argument equals $g\sin\theta$;
- the first term equals $\frac P2 - \frac{\sqrt P g\cos\theta}{2}$;
- so (40) is `awgnSpherePacking`, with $\sin\theta = e^{-R}$ in the limit, by (41).

The upper bound gives $-\frac1n\ln P_e^* \ge E(\theta_n) - O(\frac{\log n}n)$. The lower bound
gives $\le E(\theta_n) + O(\frac{\log n}n)$, with $\theta_n \to \theta(R)$. So the limit exists and
equals $E_{\mathrm{sp}}(R,P)$, and both the liminf and the limsup readings of the reliability
function agree.

Two further points:
- **Message count.** The catalog uses $\lceil e^{nR}\rceil$ messages, Pinsker uses $[e^{\tau R}]$.
  This shifts the rate by $O(e^{-nR}/n)$, and $E_{\mathrm{sp}}$ is continuous in $R$.
- **Measurability.** The Lean side conditions (measurable encoders and decoder; constraint for
  *every* output history) are met by Pinsker's construction. His codewords have energy exactly
  $\tau(P_1-\varepsilon)$ up to the capped last symbol.

**Recommended statement fix (for the catalog maintainers; no Lean edited here).**
1. Keep the current statement as a theorem about the old proposition, as AGENTS.md
   prescribes for settled statements. Optionally add a `statement_true` certificate once a
   proof exists. That is a large formalization: random coding with feedback, plus the
   feedback sphere-packing converse. It is not a bounded-effort target.
2. Retarget the problem id to a genuinely open neighbour. Candidates, in order of how well
   they are posed in the literature:
   - (a) the reliability function of the AWGN channel **without** feedback below
     $R_{\mathrm{crit}}$. This is open, and the converse inputs changed in 2026, because the
     Kabatiansky–Levenshtein-type bounds were improved (OpenAI "Ten Advances" ch. 2);
   - (b) the BSC with noiseless feedback at fixed blocklength below the critical rate
     (Berlekamp 1964; Zigangirov; Burnashev). This is open at intermediate rates;
   - (c) the AWGN channel with **noisy** feedback and peak energy (Xiang–Kim,
     arXiv:1108.3571; Kim–Lapidoth–Weissman). Here the exponent is not known for any noise
     level.

   Each needs its own provenance check before freezing.

## Verification

- Primary source: the Russian original, pp. 4 and 9–12, read from page images by me. The
  subagent sweep read pp. 9–10 independently. Both agree on the statement of Theorem 2 and on
  constraint (3).
- The Mathnet English abstract was fetched directly.
- The proof of Theorem 2 was **not** re-derived. No later paper contradicting it was found.
  Searches covered citations in Gallager–Nakiboğlu (arXiv:0812.2709) and Xiang–Kim
  (arXiv:1108.3571); both cite Pinsker only for the converse or for fixed $M$.

## Dead ends

None. No proof attempt was made: once the literature check showed the question is answered,
no new argument was needed.

## References

- M. S. Pinsker, "The probability of error in block transmission in a memoryless Gaussian channel
  with feedback," Probl. Peredachi Inf. 4(4):3–19, 1968 (Mathnet ppi1868); English transl. Probl.
  Inform. Transm. 4(4):1–14.
- C. E. Shannon, "Probability of error for optimal codes in a Gaussian channel," BSTJ 38, 1959.
- R. G. Gallager and B. Nakiboğlu, "Variations on a theme by Schalkwijk and Kailath," arXiv:0812.2709.
- Y. Xiang and Y.-H. Kim, "Gaussian channel with noisy feedback and peak energy constraint,"
  arXiv:1108.3571.
- No earlier attempts exist for this problem.
