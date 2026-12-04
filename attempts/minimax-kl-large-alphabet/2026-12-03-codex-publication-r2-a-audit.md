---
problem: minimax-kl-large-alphabet
date: 2026-12-03
attempter: codex-publication-r2-a
model: gpt-6
type: survey
status: unverified
---

## Summary

**Unfaithful to the leading-constant question.** The certified gap separates a specifically defined two-offset count estimator class from unrestricted estimation at ratio two. The leading-constant question asks for the actual unrestricted limiting risk across proportional ratios. The two-offset class in Lean also differs from the count-dependent rule published by Braess and Sauer.

## Approach

I compared the frozen definitions and solution with the proportional and fixed-alphabet results in Paninski, Kamath et al., and the Braess–Sauer author report. I searched for “proportional alphabet discrete distribution expected KL exact minimax constant,” “Poisson proportional minimax relative entropy mean constraint,” and count-dependent additive smoothing papers, including the 2025–26 literature.

## Claims

1. **[proved]** The frozen proposition asks whether the two-offset rule has the unrestricted asymptotic risk up to an additive term tending to zero along `k = max(2, floor(α n))`, for every positive fixed ratio `α`. The full-support restriction causes no change to unrestricted finite minimax risk.
2. **[proved]** The solution proves an eventual lower bound of 0.556 nats for the restricted risk along `n = 6m`, `k = 2n`, and an unrestricted upper bound with limsup at most 0.551 nats along `k = 2n`. This is a strict gap at one ratio. Neither bound determines the unrestricted leading constant, even there.

## Details

1. The sample is iid and KL is directed from the true law to the estimate, in bits in Lean. Any estimator with a zero output at a letter on any history suffers infinite worst-case KL risk: the uniform true law gives positive probability to that history and that letter. A full-support estimator such as Laplace has finite risk, and KL nonnegativity bounds the sets of upper risk bounds below. Thus the real infima have ordinary finite meanings.
2. The frozen rule uses raw weights `β₀` at count zero and `r+β₁` at every positive count `r`, permitting both offsets to vary with `k,n`. The authors' Oberwolfach report gives a binary fixed-alphabet problem and a count-dependent correction. Kamath et al. describe the published binary rule in §5's KL example with offsets `1/2, 1, 3/4, 3/4, …`. The solution does not test that full count-dependent rule. Paninski's 2004 variational paper studies the unrestricted proportional risk and gives upper and lower bounds. The 2025 preprint and 2026 journal article of Mourtada, and van der Hoeven et al. at ALT 2026, study high-probability guarantees. Those criteria do not give the exact unrestricted expected-risk constant or duplicate the two-offset gap. I found no primary source posing the exact frozen estimator comparison. [Braess and Sauer, report pp. 1792–1794](https://ems.press/content/serial-article-files/45953#page=8) · [Kamath et al., published proceedings](https://proceedings.mlr.press/v40/Kamath15.pdf#page=10) · [Paninski, §2–4](https://proceedings.neurips.cc/paper_files/paper/2004/file/c57168a952f5d46724cf35dfc3d48a7f-Paper.pdf) · [Mourtada (2026)](https://doi.org/10.4171/msl/55) · [van der Hoeven et al. (2026)](https://proceedings.mlr.press/v313/hoeven26a.html).

## Verification

The audited quantities are in `Problems/MinimaxKlLargeAlphabet.lean` and `Core/SecurityStats.lean`. The bounds use `eventually_braessSauerKLRisk_ge_556` in the solution and `eventually_minimaxKLRisk_two_le_551` in the supporting `ProportionalUpper` module. The supplied independent kernel replay verifies the frozen disproof. The scalar variational formula for the exact constant in the December 1 attempt has a separate proof and is outside this replay's scope.

## Dead ends

The two-offset lower bound applies only to a subset of admissible estimators, so it cannot supply the missing unrestricted lower bound. Even the claim that the unrestricted risk has a limit needs an independent theorem.

## References and statement-fix request

- Earlier attempts: [Poisson variational characterization](2026-12-01-codex-poisson-minimax.md), [scalar optimizer](2026-12-02-codex-open-network.md), [two-offset gap](2026-12-02-codex-solve-wave4.md), [verified quantitative gap](2026-12-02-codex-solve-wave6.md), [constrained prior](2026-12-03-codex-wave-minimax-kl.md), and [threshold and support tests](2026-12-03-codex-attack-minimax-kl.md).
- The Braess–Sauer full journal text was inaccessible in this audit. I checked the authors' published Oberwolfach report and the published COLT exposition of the binary rule. [Journal record](https://doi.org/10.1016/j.jat.2004.04.010).
- Keep the verified gap as a theorem about two-offset smoothing and remove the attribution of that restricted family to Braess and Sauer. Encode existence and the value or a characterization of the unrestricted proportional limit in a separate statement. Stop this publication track.
