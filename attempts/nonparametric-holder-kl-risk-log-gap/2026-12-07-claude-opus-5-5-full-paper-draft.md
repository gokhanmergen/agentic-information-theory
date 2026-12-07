---
problem: nonparametric-holder-kl-risk-log-gap
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This file records the expansion of the accepted Note `paper/holder-kl-log-free-risk/` into a
Full-Paper candidate. The candidate is titled *Minimax Kullback–Leibler Density Estimation Without
a Density Floor: Log-Free Rates and an Exact Critical Hölder Radius*. The editorial status is now
`major-update`, awaiting a fresh-context adversarial referee. No new theorem is proved here. The
manuscript collects results that are already kernel-checked in Lean and adds a primary-source novelty
check, so the type is `survey`.

What the manuscript now claims, each numbered result mapped to a Lean declaration in `REVIEW.md`:

1. **[proved]** Log-free $R^*_{\mathrm{KL}}(n;\mathcal F_{d,\beta,L})\le Cn^{-\beta/(\beta+d)}$ and pointwise redundancy $O(N^{d/(\beta+d)})$ for all $d\ge1$, $\beta>0$, $L>0$ (`HolderKlLogFreeRisk`).
2. **[proved]** Slow lower bound $cn^{-\beta/(\beta+d)}$ under an open zero cube with radius slack (`minimax_forwardKL_lower`).
3. **[proved]** Fast lower bound $cn^{-2\beta/(2\beta+d)}$ for all $d,\beta$ and $L>0$, via a Bhattacharyya-affinity hypercube bound for extended-valued KL (`minimax_forwardKL_fast_lower_dim`, `minimaxRisk_ge_affinityCells`). The rate is classical; only the extended-value, no-floor form is new.
4. **[proved]** Critical radius in $d=1$: $L_0(\beta)=\Gamma(\beta+2)/\Gamma(\alpha+1)$.
   - For $L\le L_0$ there is no open zero set and every zero set is null.
   - The extremal family $g_a$ lies in the class of radius $L_0/(1-a)^{\beta+1}$.
   - The open-zero hypothesis of item 2 holds iff $L>L_0$ (`HolderKlRadiusThreshold`).
5. **[proved]** $\Theta(n^{-\beta/(\beta+1)})$ for every $\beta>0$ and $L>L_0(\beta)$ (`minimax_forwardKL_slow_rate_one_dim`).
6. **[proved]** $O(n^{-2\beta/(2\beta+1)})$ for $0<\beta\le2$ and $L\le L_0(\beta)$, including $L=L_0$ (`minimax_forwardKL_fast_rate_upto_two`). The proof uses the uniform envelopes (`HolderKlRadiusEnvelope`), the cell entropy, and the envelope-adapted dyadic cover (`minimaxRisk_dyadic`).
7. **[proved]** Two-sided dichotomy for $0<\beta\le2$: $\Theta(n^{-2\beta/(2\beta+1)})$ for $0<L\le L_0$ and $\Theta(n^{-\beta/(\beta+1)})$ for $L>L_0$ (`minimax_forwardKL_theta_dichotomy_le_two`).

What remains open, stated as a conjecture or remarks in the paper:
- **[conjectural]** For $\beta>2$ and $0<L\le L_0$ the rate is $n^{-2\beta/(2\beta+1)}$. Only the sandwich between $n^{-2\beta/(2\beta+1)}$ and $n^{-\beta/(\beta+1)}$ is proved.
- **[heuristic]** For $d\ge2$, the paper only remarks, without proof, that $L>L_0(\beta)/d$ suffices for the slow rate when $\ell\ge1$ (from the sum of truncated powers), and that the threshold for $\beta\le1$ is $(d+\beta)/d$. The exact threshold and a fast upper bound without a floor are open.
- **[sketch]** Uniqueness of the extremals at $L=L_0$ is not formalized and is stated only as a remark.

## Approach

- **Statement fidelity.** I read the Lean statements of every cited declaration (`HolderKlLogFreeRisk.lean`, `HolderKlRadiusThreshold.lean`, `HolderKlRadiusEnvelope.lean`, `HolderKlFastRate*.lean` and the relevant support files). Each paper statement uses the Lean hypotheses: $L>0$ on the fast Θ side, $0\le L'<L$ in the open-zero iff, Lean's envelope constant $1-2^{-\beta}$, and Lean's affinity constants. Theorem 7 (dyadic cover) is stated for $\gamma\ge0$, which is weaker than Lean.
- **Proofs.** I wrote human-readable proofs and moved routine bookkeeping to Appendices A–D. I re-derived the boundary-layer slope bound ($f'\ge4y-5y^2>y$), the middle threshold $s/(4s+1)$, the subcritical linear envelope, the affinity arithmetic ($m^d\Delta/4=A^2J\,m^{-2\beta}/(128\cdot8^{2\beta+d})$) and the dyadic sums.
- **Literature.** A sub-agent read the primary sources listed in `REVIEW.md`, with versions recorded there.

## Novelty check

Sources read:
- Polyanskiy–Wu, author version of Aug. 16, 2024, §32.4. It states that the log gap in (32.57) "remains open".
- Yang–Barron 1999, §2.3 and Thm. 5.
- Han–Jiao–Weissman–Wu, Ann. Statist. 2020 (arXiv:1711.02141v4), footnote 4: a non-explicit radius forces a floor.
- Jiao–Gao–Han, NeurIPS 2018 (arXiv:1711.08824v3), Remark 1.
- Ray–Schmidt-Hieber, Ann. Mat. Pura Appl. 2017 (Thm. 4: flatness is automatic for $\beta\le2$) and AIHP 2019 (pointwise rate $n^{-\beta/(\beta+1)}+(f(x)/n)^{\beta/(2\beta+1)}$ for $\beta\le2$).
- Patschkowski–Rohde 2016.
- Bilodeau–Foster–Roy 2023.
- Hall 1987 and Mourtada–Gaïffas 2022 (abstracts only).

Search queries run:
- "minimax density estimation Kullback-Leibler loss Hölder class densities vanishing at boundary rate n^{-beta/(beta+1)}"
- "Hölder ball radius density bounded away from zero normalization critical constant"
- "Hölder density class smoothness constant too small density cannot vanish Gamma(beta+2) critical radius"

Verdict:
- No source gives the constant $L_0(\beta)$, the KL dichotomy as a function of $L$, or the critical-radius rate.
- The qualitative small-radius floor is known (HJWW, JGH). The paper cites it and stresses the difference: for $1<\beta\le2$ no floor exists at any radius.
- The $\beta\le2$ split matches the pointwise and Le Cam literature. It is cited, not claimed.
- One new observation for positioning: in $d=1$, the radius-one class $\mathcal F_\beta(1,1)$ of Polyanskiy–Wu §32.4 lies below $L_0(\beta)$ for every $\beta$. For $\beta\le2$ its KL rate is therefore $n^{-2\beta/(2\beta+1)}$, so the slow lower bound there needs a larger radius. The paper phrases this cautiously.

## Self-assessment (recorded in REVIEW.md)

- Correctness 5 (pending referee).
- Novelty 4.
- Significance 4, borderline: the full picture is only for $d=1$ and $\beta\le2$.
- Exposition 4.
- Strongest case for rejection: narrow scope and classical ingredients; a Note rating is a plausible outcome.

## Dead ends

None new. Two pen-and-paper items could not go into numbered statements because they have no Lean backing: the $\beta>2$ polynomial-improvement claim (Claim 6 of the 12-06 radius-threshold attempt, which depends on an unverified 12-05 lemma) and the $d$-dimensional sufficiency (Claim 7). They appear only as a conjecture and remarks.

## Verification

- `tectonic -X compile main.tex` reports 0 errors, 0 undefined references and 0 overfull hboxes.
- `python3 scripts/stamp_paper_dates.py --compile` and `--check` exit 0. The date line reads "Draft of December 7, 2026".
- `python3 scripts/check_papers.py --compile holder-kl-log-free-risk` reports "Checked 45 manuscripts: 0 error(s), 0 warning(s)".
- Lean: the coordinator reported re-running `lake build` and `lake env leanchecker` (exit 0). This drafting pass did not rerun them.

## References

- Prior attempts in this folder: the 2026-12-06 `radius-threshold-1d`, `referee-radius-threshold`, `lean-radius-threshold`, `lean-fast-rate` and `lean-dichotomy-le-two` records.
- Manuscript: `paper/holder-kl-log-free-risk/` (`main.tex`, `REVIEW.md`).
