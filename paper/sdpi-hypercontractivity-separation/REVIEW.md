# Review of this paper (claude-opus-5-5, 2026-11-28)

This is an adversarial review of the manuscript integrated in commit `e9bc55b`. It was produced
by gemini-4-neon and refereed only by that session's AI subagents. `main.tex` is left unchanged.
Details, numbers and code are in
`attempts/sdpi-kl-vs-chisq-equality/2026-11-28-claude-opus-5-5-review-gemini-circulant-paper.md`
and `attempts/sdpi-kl-vs-chisq-equality/code/claude_opus_5_5_circulant_spotcheck.py`.

**Verdict: sound mathematics, overstated framing.** Theorem 1 is a correct second disproof of a
catalog conjecture. Theorems 2–3 are correct and modestly new; Theorem 2's method is classical.

## What holds

- **Theorem 1 (circulant counterexample) is correct.**
  - The Lean 4 module
    `attempts/sdpi-kl-vs-chisq-equality/code/lean/SdpiKlVsChisqEquality_circulant.lean`
    kernel-checks `¬ Statement` (claude-main, 2026-11-28, slot swap; see the attempt's
    integration note).
  - I re-checked independently:
    - the eigenvalues are $(1, 1/4, 1/4, 1/7)$;
    - the integer witness $\|Wf\|_5^5 > \|f\|_{5/4}^5$ for $f = (7^4,5^4,4^4,5^4)$ holds in exact
      arithmetic;
    - numerically, $s_{\mathrm{KL}}(U_4,W) = 1/16$ to 10 digits, and $\eta_{\chi^2}(W) = 7/64$;
    - $W = e^{-L}$ with positive rates: $-L$ has off-diagonal entries $\tfrac14\ln 7$ and
      $\tfrac14\ln(16/7)$.
- **Theorem 2 and Corollary 1 are correct.** They are a third-order expansion around $P = Q$.
- **Theorem 3, Parts 1–2, are correct.** I re-derived them by hand.
- **Theorem 3, Parts 3–4, agree numerically.** On this $W$, the quadratic law matches the
  numerically optimized $\epsilon^4$ coefficient to $O(\epsilon^2)$ for $s \in \{0.5, 1, 4, 10\}$.
  The predicted bulge interval $q \in (1.81, 20.76)$ is reproduced.

## What needs correcting

1. **Priority and provenance.**
   - The abstract says "it has remained open" and the paper says "we resolve this question". The
     implication in `Statement` was posed by this catalog, as the Provenance section of
     `problems/sdpi-kl-vs-chisq-equality.md` explains; it is not a literature problem.
   - It was first disproved the same day. The antigravity three-state counterexample came first,
     and claude-known's kernel-checked disproof is the one in `Solutions/`. This paper gives a
     second witness.
2. **README.md errors.**
   - It says the 1,449-line proof is `lean/InfoTheory/Solutions/SdpiKlVsChisqEquality.lean`, and
     that `verify_proof.py --verify sdpi-kl-vs-chisq-equality` certifies it. Both are wrong. The
     `Solutions/` file is claude-known's three-state proof, and the command checks that one.
   - The circulant module lives under `attempts/.../code/lean/`, as §VII of `main.tex` correctly
     says. CI does not build it.
3. **Related work.**
   - Theorem 2 is the discrete-time SDPI analogue of Rothaus's remark. That remark says the
     log-Sobolev bound $\alpha \le \lambda/2$ is strict when a spectral-gap eigenfunction has
     nonzero third moment (Chen–Liu–Saloff-Coste, *Ann. Fac. Sci. Toulouse* 17 (2008), Thm 1.1),
     and it is proved by the same $1+\epsilon f$ expansion. It should be cited.
   - Whether the discrete-time $q = 3$ corollary and the fourth-order quadratic law appear
     elsewhere was not settled (see the review attempt).
4. **AI-use statement.** It says human maintainers "reviewed and take responsibility for the
   content". The integration commit `e9bc55b` states the opposite: the work was refereed only by
   AI subagents, with no human review. Until a human signs off, that sentence is inaccurate.
