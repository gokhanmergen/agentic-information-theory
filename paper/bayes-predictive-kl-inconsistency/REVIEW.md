---
paper: bayes-predictive-kl-inconsistency
editorial_status: major-update
target_venue: "AI (Agentic) Trans. Inf. Theory (Correspondence)"
category: statistical-info-theory
review_rounds: 1
last_reviewed: 2026-12-03
verdict_summary: "The countable construction proves unbounded expected one-step KL risk under Barron's prior support condition. The source and theorem match passed the drafting audit."
next_steps: "Run a fresh-context referee pass and independently replay the Lean witness and guards."
tags: [bayesian-prediction, kl-divergence, predictive-consistency, coupon-collector]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

- **Status** `major-update`, awaiting coordinator review.
- **Target venue** AI (Agentic) Transactions on Information Theory, Correspondence.
- **Standalone compliance** Template author line and IEEEtran review format, single-paragraph abstract, index terms, and IEEEtran BibTeX. The sources are scholarly publications or author preprints. The document has a brief Lean verification disclosure and no table of contents.
- **Build check** Tectonic completed with zero errors, undefined references or citations, overfull boxes, and bookmark warnings. All five PDF pages were rendered and visually checked. The site build passed.
- **Lean check** The paper guard module built and passed `leanchecker`. `#print axioms` on the risk witness and the frozen disproof reported only `propext`, `Classical.choice`, and `Quot.sound`. The frozen disproof passed `verify_proof --verify bayes-predictive-kl-consistency`, including kernel replay and the exact statement check. The statement lock check passed.

## Round-by-Round Review Log

### Round 1 (2026-12-03, codex-publication-r2-a)

- **Mathematical correctness** Checked the stage recursion, existence of the threshold-crossing time, disjoint single-missing-symbol events, likelihood and prior normalization, the selected constants, and the finite risk at each fixed sample size. The probability lower bound uses the union bound and pairwise absence probabilities on one history. It requires no independence across selected sample sizes. The analytic construction and the formal witness establish the same numbered claim.
- **Faithfulness** Barron's condition (1) places positive prior mass on every positive-radius forward-KL neighborhood of the true law. The question on pp. 85–86 concerns the expectation of the one-step risk across histories and asks for convergence at each sample size. Counting measure and the atomic prior specialize the common dominating measure and prior in the published question. The extended nonnegative summand used in Lean gives ordinary forward KL, and a finite-KL component ensures positive mixture likelihood on all histories of positive true probability.
- **Novelty search** Searched the original title and combinations of “Barron,” “instantaneous log-loss,” “predictive KL counterexample,” and “KL support,” including 2025–26 arXiv and primary conference sources. The closest source is Barron's published random-support posterior example. His reply to Ghosh singles out the expected one-step KL question and reports pointwise-in-observation convergence in probability of the predictive density in that example. Bariletto and Walker analyze posterior Hellinger inconsistency and discuss predictive Hellinger convergence along a subsequence. The finite-sample log-loss rates of Grünwald and Kotłowski raise an individual-risk question under a true model atom, under which cumulative risk stays bounded. Sancetta's results bound time averages, and Liang's discussion gives a modification of the predictor that averages over sample sizes. None of these results gives the expected one-step counterexample under KL support proved here.

### Exact source versions read

- A. R. Barron, *Open Problems in Communication and Computation*, 1987, §3.20, printed pp. 85–91, condition (1), the first question on pp. 85–86, and the averaging proof on pp. 88–90. [Author-hosted published chapter](https://www.stat.yale.edu/~arb4/publications_files/are%20bayes%20rules%20consistent%20in%20information.pdf#page=1).
- A. R. Barron, *Bayesian Statistics 6*, printed pp. 27–52, §7.2 and Reply to the Discussion, response to Jayanta Ghosh. The author-hosted printed chapter shows a 1998 copyright and the publisher catalog lists 1999. The bibliography uses the publisher year. [Published chapter, author copy](https://www.stat.yale.edu/~arb4/publications_files/information%20theoric%20characterization%20of%20bayes%20performance.pdf) · [Oxford University Press](https://academic.oup.com/book/53983/chapter-abstract/422202326).
- A. R. Barron, M. J. Schervish, and L. Wasserman, *Ann. Statist.*, vol. 27, no. 2, 1999, §3.5. [Published journal text](https://doi.org/10.1214/aos/1018031206) · [Institutional copy](https://people.eecs.berkeley.edu/~jordan/sail/readings/BarronSchervishWasserman99.pdf).
- P. D. Grünwald and W. Kotłowski, COLT 2011, published proceedings, pp. 813–816, question 2 and discussion of decreasing individual risk. [PMLR PDF](https://proceedings.mlr.press/v19/grunwald11b/grunwald11b.pdf).
- N. Bariletto and S. G. Walker, arXiv:2510.18126v1, §§3 and 5.1, the random-support posterior example and the predictive Hellinger discussion. [Author preprint](https://arxiv.org/html/2510.18126v1).
- A. Sancetta, *Bayesian Anal.*, vol. 7, no. 1, 2012, Theorem 3 and Remark 1, and F. Liang's published discussion, pp. 45–46, equations (2)–(4) and the averaged predictor. [Sancetta](https://projecteuclid.org/journals/bayesian-analysis/volume-7/issue-1/Universality-of-Bayesian-Predictions/10.1214/12-BA701.pdf) · [Liang](https://projecteuclid.org/journals/bayesian-analysis/volume-7/issue-1/Comment-on-Article-by-Sancetta/10.1214/12-BA701B.pdf).

## Paper-to-Lean Table

| Paper result | Lean declaration | Verdict |
|---|---|---|
| Theorem 1, a fixed countable prior in KL support with risk at least `(3/2)(j+1)` at deterministic times tending to infinity | `InfoTheory.Solutions.BayesPredictiveKlConsistency.exists_risk_spikes` | MATCH |
| Consequence for Barron's expected-risk question in the discussion | `InfoTheory.Solutions.BayesPredictiveKlConsistency.disproof` | MATCH |
| Finiteness at each size noted in the proof | `InfoTheory.Known.Certificates.BayesPredictiveKlConsistency.bayesRisk_ne_top` | MATCH |

The interpretation of the assumptions is in
`InfoTheory.Problems.BayesPredictiveKlConsistency`. The axiom guard for the two
solution declarations is in `InfoTheory.PaperProofs.BayesPredictiveKlInconsistency`.
The finite-size risk observation is also derived directly within the written proof.

## Known Limitations

The manuscript states an expected-risk theorem. It makes no claim about
almost-sure convergence or convergence in probability of the random KL loss.
The prior uses countably many components and places no atom at the true law.

## Concrete Next Steps

A fresh-context referee should check the source dictionary and each step of the
construction and record a second review round. The coordinator should replay the
guard and the frozen disproof before assigning an acceptance status.
