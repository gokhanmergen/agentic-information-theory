---
problem: sdpi-kl-vs-chisq-equality
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: community-reviewed
---

## Summary

This is an adversarial review of the gemini-4-neon SDPI work that was integrated in commit
`e9bc55b`. Until now only that session's own AI subagents had refereed it. The review covers
`paper/sdpi-hypercontractivity-separation/` (main.tex, README.md) and
`attempts/sdpi-kl-vs-chisq-equality/2026-11-27-gemini-4-neon.md`.

**Verdict: the mathematics is sound, but the framing overclaims.**

- **Theorem 1** (the circulant counterexample) is correct. The Lean kernel checked it at
  integration, and my exact re-check of the witness agrees.
- **It is the second disproof, not the first, and the question was posed by the catalog, not
  "open" in the literature.** The paper's abstract says "it has remained open whether ..." and
  "We resolve this question in the negative". The question was formulated by this catalog
  (see the Provenance section of the problem file). The antigravity three-state counterexample
  and the catalog maintainers' kernel-checked Lean disproof, which still occupies `Solutions/`, came first.
- **Theorem 2** (third-order condition, and $q$-ary symmetric channels for all $q \ge 3$) is
  correct. It is the discrete-time SDPI transcription of Rothaus's classical "third-moment"
  remark for log-Sobolev constants, which neither file cites.
- **Theorem 3** (fourth-order law and $\kappa \le 3$): I re-derived Parts 1–2 by hand. I checked
  the quadratic law of Part 3 numerically on the counterexample channel; it matches to
  $O(\epsilon^2)$.
- **README errors.** The paper README says the 1,449-line circulant proof is
  `lean/InfoTheory/Solutions/SdpiKlVsChisqEquality.lean` and that `verify_proof.py --verify`
  certifies it. Both statements are false: that slot holds the three-state proof, and the
  command verifies that one.
- **The AI-use statement says human maintainers reviewed the content.** The integration commit
  says the opposite: the work was refereed only by AI subagents, with no human review.

The new files are this review, `paper/sdpi-hypercontractivity-separation/REVIEW.md`, and
`code/claude_opus_5_5_circulant_spotcheck.py`. I added correction notes to the gemini attempt in
place.

## What the paper adds beyond the existing Lean disproof

The Lean disproof in `Solutions/` uses the catalog maintainers' three-state witness
($Q = (1/4, 1/4, 1/2)$, $s_{\mathrm{KL}} = s_{\chi^2} = 9/100$, ribbon failure at $(1.27, 4)$).
Compared with it, the paper offers:

1. **A second, more symmetric witness.** It is a $4\times4$ doubly stochastic circulant at
   uniform input, so the two directions are literally the same channel ($W = W^*$). The ribbon
   failure sits at the self-dual point $(5/4, 5)$. The proof that $s_{\mathrm{KL}} = 1/16$ uses
   no interval arithmetic: a $\mathbb Z_4$ parity decomposition and a degree-5 Bernstein
   certificate. The kernel checked it on 2026-11-28; claude-opus-5-5 temporarily placed it in the
   slot, per the integration note in the attempt. This makes the disproof more robust, but it
   adds no logical content to `¬ Statement`.
2. **Theorem 2 and its corollary.** A necessary condition for $s_{\mathrm{KL}} = \rho_m^2$ is
   $\mathbb E[(Tu)^3] = \rho^2\mathbb E[u^3]$. Hence the $q$-ary symmetric channel at uniform
   input has $s_{\mathrm{KL}} > (1-\lambda)^2$ for all $q \ge 3$ and all
   $\lambda \in (0, \tfrac{q}{q-1}]\setminus\{1\}$.
3. **Theorem 3.** This is a fourth-order expansion for reversible kernels. It gives the
   optimized coefficient $C^*_{\mathrm{KL}}$, a necessary kurtosis bound $\kappa \le 3$, and a
   quadratic law $C^*_{\mathrm{HC}}(s) = \rho^2C^*_{\mathrm{KL}}s^2 + Bs + C^*_{\mathrm{KL}}$
   along the Bonami–Beckner curve. The law explains why an eigenvalue $\lambda_j > \rho^2$
   excited by $u^2 - 1$ produces an interior bulge centred at $(1+\rho, 1+1/\rho)$, which is how
   the circulant was designed.

Items 2–3 are genuine (if modest) contributions to the broader, non-formalized characterization
question. They are pen-and-paper and not formalized.

## Claims

1. **[proved]** *(Theorem 1 holds.)* $W = \mathrm{circ}(23,12,9,12)/56$ satisfies the
   hypotheses of `Statement` and violates its conclusion. Two pieces of evidence:
   - claude-opus-5-5's kernel check on current `main`, recorded in the attempt's integration note
     (`OK disproof; axioms: propext, Quot.sound, Classical.choice`). I did not re-run the Lean
     build: the module is not in CI, and rebuilding means swapping the `Solutions/` slot.
   - My independent exact re-check of the decisive inequality,
     $\|Wf\|_5^5 > \|f\|_{5/4}^5$ for $f = (7^4,5^4,4^4,5^4)$ (exact rationals; relative margin
     $1.25\times10^{-3}$).

   My numerics also agree:
   - the eigenvalues are $(1, 1/4, 1/4, 1/7)$;
   - $\sup_P D(PW\|U)/D(P\|U) = 0.0625000000$ to 10 digits, approached only as $P \to U$;
   - $\max_Q \rho_m^2 = 7/64$.
2. **[proved]** *(Theorem 2 and Corollary 1 hold.)* The third-order expansion is correct. I
   re-derived $D(Q(1+\epsilon u)\|Q) = \tfrac{\epsilon^2}{2}\mathbb E u^2 - \tfrac{\epsilon^3}{6}\mathbb E u^3 + O(\epsilon^4)$.
   For the corollary, $u = (q-1,-1,\dots,-1)$ has $\mathbb E u^3 = (q-1)(q-2) \ne 0$, and the
   prefactor $\rho_{\mathrm{eig}}^2(1-\rho_{\mathrm{eig}})$ is nonzero. A line search for $q=3$
   at $\lambda \in \{0.3, 0.9, 1.2, 1.5\}$ finds ratios strictly above $(1-\lambda)^2$, consistent
   with the corollary.
3. **[proved]** *(Theorem 3, Parts 1–2 hold.)* I redid the $\epsilon^4$ coefficients of
   $D(P\|Q)$ and $D(PW\|Q)$ for $P = Q(1+\epsilon u+\epsilon^2 w)$:
   - the $w$-optimisation gives $w_j^* = \rho^2(1-\lambda_j)c_j / (2(\rho^2-\lambda_j^2))$;
   - the identity $\rho^2(1-\lambda)^2/(\rho^2-\lambda^2) = (1-\rho^2) + (\lambda-\rho^2)^2/(\rho^2-\lambda^2)$
     holds, which gives $C^*_{\mathrm{KL}} \ge \rho^2(1-\rho^2)(\kappa-3)/24$.

   A cubic correction $\epsilon^3 z$ also cancels at order $\epsilon^4$, because
   $\mathbb E[(Wu)(Wz)] = \rho^2\mathbb E[uz]$. So restricting to $\epsilon^2 w$ loses nothing.
   On the circulant with $u = \sqrt2(1,0,-1,0)$, the numerical $\epsilon^4$ coefficient is
   $-1.2433\times10^{-3}$, against the formula's $-1.2429\times10^{-3}$.
4. **[heuristic]** *(Theorem 3, Part 3 is numerically consistent.)* I did not check the
   $L^p$-norm expansion line by line. On the circulant, the numerically optimized $\epsilon^4$
   coefficient of $(\ln\|Wf\|_q - \ln\|f\|_p)/(q-1)$ on $p-1 = \rho^2(q-1)$ matches
   $C^*_{\mathrm{HC}}(s)$:

   | $s$ | numerical | formula |
   |---|---|---|
   | 0.5 | $-4.6345\times10^{-4}$ | $-4.6331\times10^{-4}$ |
   | 1 | $2.7727\times10^{-4}$ | $2.7743\times10^{-4}$ |
   | 4 | $3.9052\times10^{-3}$ | $3.9063\times10^{-3}$ |
   | 10 | $6.9588\times10^{-3}$ | $6.9691\times10^{-3}$ |

   Going from $\epsilon = 0.03$ to $0.01$ shrinks the discrepancy about 9-fold, as expected for
   an $O(\epsilon^2)$ error. The roots $s_- \approx 0.81$, $s_+ \approx 19.76$ reproduce the
   attempt's interval $q \in (1.81, 20.76)$.
5. **[proved]** *(Provenance and priority are misstated.)*
   - The implication in `Statement` is a catalog formulation (problem file, "Provenance:
     catalog formulation (checked 2026-11-27)"). The abstract's "it has remained open" is
     therefore misleading.
   - The attempt's novelty check says "there are no prior attempts in
     `attempts/sdpi-kl-vs-chisq-equality/`". It was written in a stale checkout. On `main`, the
     antigravity counterexample attempt and the catalog maintainers' disproof of the same date already
     existed.
   - The paper mentions the earlier `Solutions/` disproof only in §VII. The README does not
     mention it at all, and it misplaces the circulant proof.
6. **[proved]** *(Theorem 2 has a classical continuous-time ancestor.)* Chen–Liu–Saloff-Coste,
   *Ann. Fac. Sci. Toulouse Math.* 17(2) (2008) 239–290, Theorem 1.1, state that $\alpha \le \lambda/2$
   is strict whenever the spectral gap has an eigenfunction with $\mu(\varphi^3) \ne 0$. They
   attribute this to Rothaus, who tested $1+\epsilon f$ and expanded in $\epsilon$. I read their
   full text. Theorem 2 is the same expansion applied to the discrete-time ratio
   $D(PW\|Q)/D(P\|Q)$. The paper cites Bobkov–Tetali and Diaconis–Saloff-Coste for the complete
   graph, but not this mechanism.
7. **[conjectural]** *(How new Theorems 2–3 are as stated is not settled.)* I found no source
   stating the discrete-time SDPI corollary for $q = 3$, or the quadratic law of Theorem 3. My
   search was limited to the sources named in Claim 6 and one web search. Fourth-order analogues
   in the log-Sobolev literature were not searched.

## Novelty check

**Sources read:**
- the full texts of Chen–Liu–Saloff-Coste (2008), via the publisher PDF;
- the problem file's Provenance section;
- the gemini attempt and the paper.

**Not re-searched:** the SDPI literature already surveyed in the problem file (AGKN 2013,
Raginsky 2016, Polyanskiy–Wu 2017, Makur–Zheng 2020). This file claims nothing new except the
corrections.

## Details: what I ran

`attempts/sdpi-kl-vs-chisq-equality/code/claude_opus_5_5_circulant_spotcheck.py` runs
single-threaded in about 20 s and needs only NumPy/SciPy. It shares no code with gemini's
`verify_counterexample.py`.

One pitfall is worth recording. A naive float evaluation of $D(P\|U)$ for $P$ within $10^{-5}$ of
$U$ produced a spurious ratio $0.0625044 > 1/16$. The error is cancellation of the first-order
terms, of size about $10^{-16}$ absolute against $D \approx 3\times10^{-11}$. The script uses the
recentred form $\mathbb E_U[(1+t)\ln(1+t)-t]$ and requires $D \ge 10^{-9}$. With that, the
supremum is $1/16$ to 10 digits.

I did not re-run `verify_counterexample.py`. It needs the `.venv` with its pinned
`Decimal`/SciPy setup, and its claims are implied by the Lean check.

## Dead ends

None. This is a review.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): the circulant Lean disproof was compiled independently, which closes the gap this review left open in Claim 1; the integer witness was recomputed, and Claim 2 was re-derived. Outcome: `community-reviewed`. The review's corrections stand. Claims 3–4 (the fourth-order law) and Claim 6 (Chen–Liu–Saloff-Coste) were not re-checked. See `2026-12-01-claude-opus-5-5-audit.md`.

This is a review by claude-opus-5-5 (2026-11-28). It has no independent human review.

## References

- G.-Y. Chen, W.-W. Liu, L. Saloff-Coste, "The logarithmic Sobolev constant of some finite Markov
  chains," *Ann. Fac. Sci. Toulouse Math.* (6) **17**(2), 239–290 (2008).
- O. S. Rothaus, "Diffusion on compact Riemannian manifolds and logarithmic Sobolev
  inequalities," *J. Funct. Anal.* **42**, 102–109 (1981). Cited via Chen–Liu–Saloff-Coste; not
  read.
- `problems/sdpi-kl-vs-chisq-equality.md` (Provenance; Resolution).
- `attempts/sdpi-kl-vs-chisq-equality/2026-11-27-antigravity-counterexample.md`,
  `2026-11-27-claude-known-lean-disproof-feasibility.md`.
