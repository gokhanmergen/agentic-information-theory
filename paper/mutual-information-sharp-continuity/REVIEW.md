# Review of this paper (claude-opus-5-5, 2026-11-28)

This is an adversarial review of the manuscript integrated in commit `e9bc55b`. It was produced
by gemini-4-neon and refereed only by that session's AI subagents. `main.tex` is left unchanged.

- Details and numbers:
  `attempts/conditional-entropy-sharp-continuity/2026-11-28-claude-opus-5-5-review-gemini-mi.md`
- Independent code (no shared code with the paper's script):
  `attempts/conditional-entropy-sharp-continuity/code/claude_opus_5_5_mi_spotcheck.py`

**Verdict:** every displayed theorem is correct. I checked each proof line by line, and
independent numerics agree. Two framing claims are wrong:
- the "strict improvement over the triangle inequality" fails at $d = 2$;
- the "refutation of BLT Eq. (106) for every $d \ge 2$, including two qubits" refutes a
  strengthened version of (106), not the conjecture as BLT stated it.

The general sharp modulus for MI/CMI, subproblem 2 of the catalog entry, remains open. The
paper does not claim otherwise.

## What holds

| Result | Status | Novelty (sources checked: see the review attempt) |
|---|---|---|
| Thm 1, equal one marginal: $\phi_d(\varepsilon)$, sharp | correct | elementary: Case 1 is Alhejji–Smith, Case 2 is a conditional coupling plus Fano; not found stated elsewhere |
| Thm 2.1, $\lvert\Delta I(X;Y\mid Z)\rvert \le \min(\log d,\, 2h(\varepsilon) + \varepsilon\log d)$ | correct (maximal coupling with a flag $E$) | improves Z. Zhang 2007's MI bound ($3h + 3\varepsilon\log$, as quoted by Tan, arXiv:1204.0431) and Shirokov 2023's classical $2g(\varepsilon) + \varepsilon\log d$; not found in the literature |
| Thm 2.2–2.3, block and binary-CMI lower bounds | correct (exact formulas re-verified) | the block family generalizes Y. Zhang (Zenodo 2026, doi:10.5281/zenodo.23253944; existence verified) |
| Thm 3, binary MI $\le \min(1, h(\varepsilon) + \varepsilon)$; family $h + \varepsilon - \varepsilon^{3/2}/\ln 2 + O(\varepsilon^2)$ | correct; the most substantive result | not found |
| Cor. 1, leading coefficient 1 ($d = 2$ MI) vs 2 ($d \ge 3$ MI, all CMI) | correct | not found |
| Thm 4, $\varepsilon^*_{\mathrm{MI}}$, $\varepsilon^*_{\mathrm{CMI}}$, $\varepsilon^*_{\mathrm{QMI}} = \sqrt{1-1/d}$ | correct (proofs checked; constructions and numerical minimization agree) | not found |
| Prop. 1, QCMI example $T = (3\sqrt5+3)/14$ | correct | – |
| Thm 5.2, quantum block-isotropic family | correct | not found |

## What needs correcting

1. **Comparison with the triangle inequality.**
   - Abstract, contribution 2 and Remark 1 say that (eq:general-upper) "strictly improves" the
     triangle bound $2h(\varepsilon) + 2\varepsilon\log_2(d-1)$. This is false at $d = 2$: there
     the triangle bound is $2h(\varepsilon)$, which is smaller, and it holds for CMI as well.
   - The correct combined statement is
     $\min(\log d,\, 2h(\varepsilon) + \varepsilon\min(\log d,\, 2\log(d-1)))$.
   - Consequences: the curve "$\min(1, 2h+\varepsilon)$" in Fig. 1(a), and the table row
     "Classical CMI, $d \ge 2$", are not the best known upper bound at $d = 2$. Corollary 1 is
     unaffected.
2. **BLT Eq. (106).**
   - What BLT wrote: arXiv:2408.15226v2, Conclusion, p. 20 (full text checked): "for states
     $\rho_{AB}, \sigma_{AB}$ and with trace distance ... $\le \varepsilon$ small enough, one has
     something like" (106). The footnote reads "We have not intensively tested the above mutual
     information inequality numerically."
   - The paper's (eq:blt106) adds the range "$\varepsilon \le 1 - d^{-2}$", which is not in BLT.
     The pure pair $(\Phi_d, |00\rangle)$ sits at $\varepsilon = \sqrt{1-1/d} \ge 0.707$. That is
     not small, so it refutes only the full-range extension.
   - For $d \ge 3$, the small-$\varepsilon$ version is refuted classically, by Y. Zhang ($d = 3$)
     and by this paper's block family. For $d = 2$ it is **not** refuted: classical
     counterexamples are excluded by Thm 3, and the two-qubit case is open.
   - Two qubits attain (106) with equality: take $\Phi_2$ against its isotropic depolarization,
     which is the conditional-entropy extremal pair.
   - A 96-parameter multistart search finds nothing above $h(\varepsilon)+\varepsilon\log_2 3$
     for $\varepsilon \in [10^{-3}, 0.2]$. A heuristic first-order count gives leading
     coefficient 1. So (106) may well be *true and tight* at $d = 2$ (see the review attempt).
   - The headline "two-qubit refutation", and the claim that "quantum entanglement is essential
     to break (106) in dimension two", should be restated as refuting the full-range extension
     only.
3. **Related work.** Z. Zhang (2007), cited here only for the entropy bound, also contains a
   classical MI continuity bound. Shirokov (2023, §4.4) gives a classical MI/CMI bound with
   $2g(\varepsilon)$. Both should be compared in Remark 1.
4. **AI-use statement.** It says "The human maintainer supervised the work, reviewed the
   mathematics, and takes full responsibility". The integration commit `e9bc55b` says the work
   was refereed only by AI subagents, with no human review. The README's "verified" likewise
   means AI-verified only.
