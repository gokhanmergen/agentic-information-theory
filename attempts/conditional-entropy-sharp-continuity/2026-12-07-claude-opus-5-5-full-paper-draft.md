---
problem: conditional-entropy-sharp-continuity
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This attempt adds no new theorem. It records the rewrite of the manuscript `paper/binary-mi-exact-moduli/` from a verified Note into a Full-Paper candidate. The candidate is retitled "Exact Continuity Moduli of Classical Mutual Information: Binary and Perfect-Square Alphabets". It packages the following results:
- the Note's results: output compression and attainment for every $d$, and the exact binary MI and CMI moduli;
- the square-alphabet theorem of `2026-12-07-claude-opus-5-5-square-exact-mi.md`, $M_{k^2}(\varepsilon) = 2h(\varepsilon) + 2\varepsilon\log_2(k-1)$ on $[0, 1-1/k]$.

All are presented under the Lean gate of `paper/MANUSCRIPT_STANDARDS.md` §1.6. The paper is held at `editorial_status: major-update` and needs a fresh-context referee pass.

## Claims

1. **[proved]** Every numbered result in the manuscript (Lemmas 1–4, Propositions 1–2, Theorems 1–4, Corollary 1) has a kernel-checked Lean counterpart with matching hypotheses. The map is in `paper/binary-mi-exact-moduli/REVIEW.md`.
   - New mappings in this round:
     - Proposition 1 ↔ `theorem2_block`;
     - Lemma 3 ↔ `mi_lower`;
     - Lemma 4 ↔ `psi_le`;
     - Proposition 2 ↔ `vector_bound_card`/`vector_bound`/`const_eq`/`omega_tangent`;
     - Theorem 4 and Corollary 1 ↔ `square_mi_modulus`.
   - I checked the hypotheses against the Lean source. Lemma 4 takes a real $k>1$, $0<\varepsilon\le(k-1)/k$, $a=0 \lor b=0$, and $\rho>0$ when $c+b>0$. Proposition 2 holds for any alphabet size, with correction $(k^2-d)\varepsilon/(k(k-1))$. Theorem 4 takes an integer $k\ge2$ and $0\le\varepsilon\le(k-1)/k$.
2. **[proved] Scope decisions (Lean gate).** The following are labelled Remarks or a Conjecture, each marked "not formally verified in Lean 4":
   - the saturation $M_{k^2}(\varepsilon) = \log_2 d$ for $\varepsilon \ge 1-1/k$;
   - the non-square uniform bound, e.g. $M_3 \le 2h - \varepsilon/(2\ln 2)$ on $[0, 1/(1+e^{1/4})]$;
   - the $C_d$ second-order result;
   - the failure of the binary-CMI certificate at $d = 3$;
   - $M_3 = 2h-\varepsilon$ on $[0,1/3]$.

   The Lean coverage behind each decision:
   - **Saturation.** It is elementary from monotonicity, the bound $\le \log_2 d$, and the value at $1-1/k$. Lean has the general-$d$ saturation theorem `miModulus_eq_of_ge`, but not the identity `epsMI (k^2) = 1 - 1/k`.
   - **Non-square bound.** Its ingredients are in Lean; the composition and the $\max_{\delta\le\varepsilon}$ step are not.
   - **$C_d$ result.** Only the scalar core `pi_bound` is in Lean.
3. **[sketch] Hand re-check of the new material.**
   - I re-derived all five cases of Lemma 4 (Appendix A) and the identities that close them:
     - $\lambda-(1-\varepsilon)+\kappa A/(1-\varepsilon) = s^2/((k-1)^2(1-\varepsilon))$;
     - $A - c_0(1-\lambda/(1-\varepsilon)) = s^2/(k(k-1)\varepsilon)$, with $s=(k-1)(1-\varepsilon)-\varepsilon$.
   - Numerical checks:
     - the constant identity of Proposition 2: residual $\le 2\times10^{-16}$ at $k=2,3,5$;
     - the block letter and the outside letter both attain $\psi=A$;
     - the value of the block family and $\mathrm{TV}=\varepsilon$, at $k=2,3,4$.
   - The code is in the session scratchpad and is not archived. It only re-evaluates closed forms, so it can be rerun from the formulas in the paper.

## Literature and novelty

Read this round:
- arXiv:2607.24687v2, full text. It covers only channel MI under diamond distance (Prop. 3.1); there is no state MI modulus.
- arXiv:2408.15226v2. It contains the classical-open remark and Eq. (106). The equation number was removed from the paper because the journal version was not read.
- arXiv:1512.09047v7, Cor. 1, Eq. (25): $2\varepsilon\log d+2g(\varepsilon)$.
- arXiv:1909.00787v3, abstract.
- arXiv:1209.5259v5 (Sason), abstract. It treats entropy only.

Two extended web searches found no exact MI modulus for $d\ge3$. Details are in the manuscript's REVIEW.md.

## What remains open

- A fresh-context adversarial referee pass on the manuscript, including the Full Paper versus Note decision. The main risks are narrowness (squares only) and the stitching of two techniques.
- Lean formalization of Remarks 1–2, which would let them become numbered results.
- The mathematics: exact $M_d$ for non-square $d$ (first $M_3$), the CMI moduli for $d\ge3$, and the quantum case.

## Dead ends

None new in this round.
