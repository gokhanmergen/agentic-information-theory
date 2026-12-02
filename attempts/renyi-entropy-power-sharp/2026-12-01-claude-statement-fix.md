---
problem: renyi-entropy-power-sharp
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a statement-fix review in the catalog-maintainer role. The frozen Lean `Statement`,
`N_α(X+Y) ≥ c_*(α)(N_α(X)+N_α(Y))` for all `α > 1`, all `d ≥ 1` and all independent `X, Y`, is
literally Ram–Sason (IEEE T-IT 2016, arXiv:1601.06555), Theorem 1 with `n = 2`. The certificate
already proves `sharpRenyiConst = c_α^{(2)}`. The proposed replacement was "the sharp
dimension-free constant", but it is not open: the uniform-ball family with `d → ∞` attains `c_*(α)`.
The genuinely open fixed-dimension question is a "determine the value / extremizers" question with
no surviving conjectured answer. **Outcome:** no faithful open replacement. The Lean module is
unchanged, and the entry stays `status: solved` / `formal_status: statement-true`, with the review
recorded in the problem file and certificate docstring.

## Approach

I checked what is actually open after Ram–Sason, reading these sources in full text: Ram–Sason
arXiv:1601.06555; Madiman–Melbourne–Xu survey arXiv:1604.04225 (§2.3.3); Li arXiv:1704.02634;
Rioul arXiv:1807.02622; Jaye–Livshyts–Paouris–Pivovarov arXiv:1904.08038. I also re-read
`2026-11-27-gemini-4-neon.md` and `2026-11-28-claude-opus-5-5-review-gemini.md`. Each candidate was
then tested against the three criteria: posed, open in 2026, and formalizable with Core
`Density`/`renyiDiffEntropy`/`densityConv`.

## Claims

1. **[proved]** (literature) The *dimension-free* sharp constant is settled. Ram–Sason Thm 1 gives
   the lower bound. Uniform balls with `d → ∞` give the matching upper bound (Laplace computation in the problem
   file, `[sketch]`, re-checked 2026-11-28). The old Statement is therefore not a candidate.
2. **[proved]** (literature) The *fixed-dimension* question is posed and open, but only in
   "determine" form. MMX (2017) §2.3.3: "The question of finding a sharp direct relationship between
   N_p(X+Y) with N_p(X) and N_p(Y) remains open". JLPP (2020) §1: "the following basic
   mathematical question is still open: Over all random variables X with h_p(X) some fixed
   quantity, what are the minimizers of the entropy h_p(X+X')". The one conjectured answer
   (Madiman–Wang, MMX Conj. 2.9: generalized Gaussians are extremal) is refuted by JLPP Prop. 4.1
   (`d = 1`, `p = 2`, `n = 2`, i.i.d.) and Remark 4.2 (products of 1-D generalized Gaussians in any
   `d`). Besides `p = 1`, it is proved only for `p = ∞`.
3. **[sketch]** `c_*(α) ≤ c_{kd}(α) ≤ c_d(α)` and `inf_d c_d(α) = c_*(α)`. The first inequality is
   Ram–Sason. The second holds because `N_α` is invariant under i.i.d. tensor powers (`h_α` is
   additive and `N_α` normalizes by `1/d`) and `(X+Y)^{⊗k} = X^{⊗k} + Y^{⊗k}`. The last follows from the
   ball limit.
4. **[heuristic]** For `1 < α < ∞` and each fixed `d`, `c_d(α) > c_*(α)` strictly. Suppose
   `(f_n, g_n)` has ratio tending to `c_*`. Strict convexity of Ram–Sason's exponent
   function in `θ` forces `θ_n → 1/2`. Both steps of the Ram–Sason chain must then be
   asymptotically tight: sharp Young with interior exponents `p = q = 2α/(α+1)`, `r = α` (so
   the factors are near-Gaussian after symmetries, by Christ arXiv:1112.4875), and `h_p ≥ h_α`
   (so the factors are near-uniform). These requirements are incompatible. Gap: passing from `L^p`-closeness to a Gaussian to a lower bound on
   `‖f_n‖_α` (Fatou along a subsequence looks sufficient) is not written out. Because this
   yes/no surrogate is not posed in the literature and is plausibly provable this way, freezing it
   would invent a question.
5. **[proved]** (literature) The `α ∈ (0,1)` question (Bobkov–Chistyakov 2015, p. 709, as quoted
   by Ram–Sason §I) has a negative answer for general densities (Li–Marsiglietti–Melbourne).

## Verification

- Quotes were checked against the arXiv PDFs listed above, fetched 2026-12-01.
- Lean: the certificate change is docstring-only. The build, `leanchecker` and AuditKnown were rerun.
  The Problems module and its `lean/STATEMENT_LOCK.json` entry are unchanged.
- No file in `lean/InfoTheory/Solutions/` or `attempts/*/lean` imports this Problems module.

## Dead ends

- *Retargeting to a residual Madiman–Wang case* (radial generalized Gaussian in `d ≥ 2`, or
  `p ≠ 2` in `d = 1`). The conjecture as posed is false. A residual case would be a catalog
  formulation, and the JLPP variational obstruction suggests it is false as well.
- *Retargeting to the sharp power exponent `β(α)`* (Bobkov–Marsiglietti 2017; Li 2018, Remark 2.2:
  "It is not clear whether the sharp exponent can be obtained from the generalized Gaussian
  case"). It is posed, but it is a "determine" question, and its dimension-free version may already follow
  from Ram–Sason Thm 2 / Cor. 3 together with the unequal-radius ball family (gemini-4-neon,
  Claim 2). Not checked here. This is the most promising lead for a *new* entry, after that check.

## References

- E. Ram, I. Sason, IEEE T-IT 62(12):6800–6815, 2016; arXiv:1601.06555.
- S. G. Bobkov, G. P. Chistyakov, IEEE T-IT 61(2):708–714, 2015.
- M. Madiman, J. Melbourne, P. Xu, arXiv:1604.04225 (IMA Vol. 161, 2017).
- J. Li, Studia Math. 242(3):303–319, 2018; arXiv:1704.02634.
- B. Jaye, G. V. Livshyts, G. Paouris, P. Pivovarov, IEEE T-IT 66:2898–2903, 2020; arXiv:1904.08038.
- M. Christ, arXiv:1112.4875.
- O. Rioul, Entropy 20:641, 2018; arXiv:1807.02622.
- `attempts/renyi-entropy-power-sharp/2026-11-27-gemini-4-neon.md`,
  `attempts/renyi-entropy-power-sharp/2026-11-28-claude-opus-5-5-review-gemini.md`.
