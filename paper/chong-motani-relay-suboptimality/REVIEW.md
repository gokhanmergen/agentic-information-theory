---
paper: chong-motani-relay-suboptimality
editorial_status: major-update
target_venue: "IEEE Trans. Inf. Theory (Correspondence)"
category: network-info-theory
review_rounds: 1
last_reviewed: 2026-12-02
verdict_summary: "Pass 1 draft: every stated result maps to a kernel-checked Lean theorem (CM > Theorem 7 on channel K, C(K) <= R_CM(K) < cut-set gap, and C > R_CM on the lifted masked erasure channel for all eps in [4/5,1)); framed as non-tightness of an achievable rate, not a disproof. Blocked on a fresh-context Pass-2 referee and on reading Chong-Motani 2011 itself."
next_steps: "(1) Fresh-context Pass-2 adversarial referee. (2) Obtain Chong-Motani 2011 (IEEE TIT 57(3)) and check the rate transcription, its own theorem numbering and Remark 6 wording; the draft cites the EGN ITW 2021 restatement. (3) Human decision on how to credit the external Lean contribution that introduced channel K. (4) Human verification of all proofs and final author list."
tags: [relay-channel, chong-motani, decode-forward, compress-forward, relay-without-delay, shannon-strategy, cutset-bound, formal-verification]
---

# Peer Review & Editorial Ledger: `chong-motani-relay-suboptimality`

## Editorial Verdict

- **Status:** `major-update` (Pass 1 only; awaits the fresh-context Pass-2 referee and a primary-source check of CM11).
- **Target venue:** IEEE Trans. Inf. Theory (Correspondence).
- **Standalone compliance:** grep of `main.tex` and `references.bib` for catalog, Lean-path, repo-process and agent terms gives 0 hits. The only hit for "agents" is the URL of the external, public GitHub registry cited as [Takahashi26], which is legitimate prior-art credit.
- **Build check:** `tectonic -X compile main.tex` gives 0 errors, 0 undefined references or citations, 0 overfull hboxes, 0 BibTeX warnings. The PDF has 15 pages. The abstract has 241 words, no citations and no displayed equations. All 13 BibTeX entries are cited.

## Round-by-Round Review Log

### Round 1 (2026-12-02, drafting and self-audit, Pass 1)

#### Lean gate: paper result to Lean theorem

All Lean files are in `lean/InfoTheory/Solutions/RelayChannelSupport/` at commit `06cefa0`.
Abbreviations: **S** = `ChongMotaniSuboptimality.lean` (18 headline theorems), **D** =
`ChongMotaniDefs.lean`, **I** = `ChongMotaniInequalities.lean`, **K** = `ChongMotaniChannelK.lean`,
**W** = `ChongMotaniWCSI.lean`. I read the Lean definitions directly, not only the
docstrings: `chongMotaniJoint`, `chongMotaniMinRate`, `chongMotaniRate`,
`chongMotaniOrigMinRate`, `chongMotaniOrigRate`, `thm7Joint`, `thm7MinRate`,
`coverElGamalTheorem7Rate`, `relayCapacity`, `IsRelayAchievable`, `relayCutsetBound`,
`rwdCapacity`, `IsRwdAchievable`, `RwdRelay`, `channelK`, `liftRWD`, `twoUseDMC`, `wcsiW1`,
`wcsiW2`, `liftWCSI`, `overrideF1`, `overrideF2`, `antiCorrInput`, `qAff` and `R_override`.

| Paper result | Statement in paper | Lean theorem(s) | Match |
|---|---|---|---|
| Proposition 1 | $R_{\rm CM}^{\rm orig}(W)=R_{\rm CM}(W)$ for every DM-RC | S `cm_orig_eq_egn` (= D `chongMotaniOrigRate_eq_chongMotaniRate`) | exact |
| Proposition 2 | $R_7(W)\leR_{\rm CM}(W)$ | S `thm7_le_cm` | exact |
| Lemma 1(a) | $h(p)\le2\sqrt{p\bar p}$ | I `binaryEntropy_le_two_sqrt` | exact |
| Lemma 1(b) | $4p\bar p\le h(p)$ | I `four_mul_le_binaryEntropy` | exact; the paper uses a power-series proof, while Lean uses derivatives (disclosed in the verification remark) |
| Lemma 1(c) | $h(p)\le2-\frac98\log3+2\log3\,p\bar p$ | I `binaryEntropy_le_linear_var` | exact |
| Lemma 2 | $H(B+R)\le1+\frac14h(p)+\frac14h(q)$ | I `indep_bernoulli_sum_entropy_le` | exact (Lean states the pmf $(\bar p\bar q,p\bar q+\bar pq,pq)$ explicitly); the "$\le3/2$" corollary was removed from the lemma and is used inline with $h\le1$ |
| Lemma 3 | evaluation $c_1=H(B+R)$, $c_2=1+H(B\mid S)$, $c_3=H(B\mid S)+H(R\mid S)$ on $K$ | K `channelK_chongMotani_eval` | exact |
| Theorem 1(a) | $R_7(K)\le3/2$ | S `channelK_thm7_le_three_halves` | exact |
| Theorem 1(b) | $R_{\rm CM}(K)>1.5817$ | S `channelK_cm_gt_15817` (witness $p=19/80$, $\lvert S\rvert=2$) | exact |
| Theorem 1(c) | $C(K)\leR_{\rm CM}(K)$ | S `channelK_capacity_le_cm` (with K `channelK_multiletter_bounds`, D `relayCapacity_le_of_mi_le`) | exact |
| Theorem 1(d) | $C(K)\le\max\{h(9/25)+16/25,4-1.53\log3\}<\log3\leC_{\rm cs}(K)$, so $C(K)<C_{\rm cs}(K)$ | K `relayCapacity_channelK_le_strict_bound`, I `f1_nine_twentyfifths_lt_log2_three`, I `linear_nine_twentyfifths_lt_log2_three`, S `channelK_capacity_lt_log2_three`, S `channelK_log2_three_le_cutset`, S `channelK_capacity_lt_cutset` | exact; only $\ge$ is claimed for the cut-set value, as in Lean |
| Corollary 1 | $R_7(K)<R_{\rm CM}(K)$ | S `channelK_remark6_resolution` | exact |
| Lemma 4(a) | $C_{\rm RWD}(W_1,W_2)=C(\mathrm{Lift}(W_1,W_2))$, same achievable rates | S `rwd_lift_capacity_eq`, W `isRwdAchievable_iff_isRelayAchievable_lift` | exact |
| Lemma 4(b) | no relay self-feedback | W `liftRWD_zero_self_feedback`; S `liftWCSI6_zero_self_feedback` | exact |
| Lemma 5 | $\frac12I(P,W^{(2)}_{f_1,f_2})\leC_{\rm RWD}=C(\mathrm{Lift})$ | W `twoUseDMC_mutualInfo_div_two_le_rwdCapacity`, W `twoUseDMC_mutualInfo_div_two_le_relayCapacity` | exact |
| Theorem 2 | $R_{\rm CM}(\mathrm{Lift}(G_{\epsilon,k}))\le(1-\epsilon)\log3+\frac32\epsilon$ for $\epsilon\in[4/5,1]$, every $k\ge1$ | S `liftWCSI_cm_le` (= W `chongMotaniRate_liftWCSI_le`) | exact quantifiers ($4/5\le\epsilon\le1$, $0<k$) |
| Lemma 6 | $\frac12I(P_\delta,W^{(2)}_{f_1^*,f_2^*})=\Phi_\epsilon(\delta)$; $\Phi_\epsilon(0)$; $\Phi_\epsilon'(0)=\epsilon(1-\epsilon)/3$ | W `twoUseDMC_wcsi6_mutualInfo` ($\epsilon\in[0,1]$, $\lvert\delta\rvert<1/4$), W `R_override_zero`, W `hasDerivAt_R_override` | exact; Table I was re-derived by hand and matches `qAff` |
| Theorem 3 | $R_{\rm CM}(\mathrm{Lift}(G_{\epsilon,6}))<C(\mathrm{Lift}(G_{\epsilon,6}))=C_{\rm RWD}(G_{\epsilon,6})$ for $\epsilon\in[4/5,1)$ | S `liftWCSI6_cm_lt_capacity`, S `wcsi6_cm_lt_rwdCapacity`, S `rwd_lift_capacity_eq` | exact ($4/5\le\epsilon<1$) |
| Corollary 2 | there is a finite DM-RC without relay self-feedback, alphabets $12,2^{18},36,18$, with $R_{\rm CM}^{\rm orig}=R_{\rm CM}<C$; neither form equals capacity in general | S `liftWCSI6_cm_lt_capacity` at $\epsilon=4/5$, S `liftWCSI6_zero_self_feedback`, S `cm_orig_eq_egn`, S `exists_cm_strictly_suboptimal`, S `exists_cm_orig_strictly_suboptimal`, S `not_forall_capacity_eq_cm`, S `not_forall_capacity_eq_cm_orig` | exact (alphabet sizes read off the Lean types `Bool × Fin 6`, `Option Bool × Fin 6 → Bool`, `Fin 3 × Fin 6 × Bool`, `Option Bool × Fin 6`) |

All 18 headline theorems of S are used. Statements not in Lean appear only as labeled remarks
or open questions:

- Remark 1: $C(K)=R_{\rm CM}(K)$, which needs CM11 achievability; the numerical value of
  $R_{\rm CM}(K)$; $R_7(K)=3/2$; the comparison with [Takahashi26].
- Remark 2: alphabet artificiality; equality in Theorem 2 for $k=6$; the numerical gap
  $\approx3.6\times10^{-4}$ at $\epsilon=4/5$, $\delta=0.01375$, recomputed with mpmath during
  drafting.
- Conclusion: the $B\cdot R$ variant of $K$ (open question).

Definitions checked against the paper:

- **Capacity.** The paper's operational definitions match `IsRelayAchievable` and `IsRwdAchievable`: deterministic encoder and relay maps, average error, $\max\{1,\lfloor2^{nR}\rfloor\}$ messages, "for all $n\ge N$", supremum.
- **Relay without delay.** RWD relays use $y_1^i$, which matches `RwdRelay`.
- **Cut-set bound.** It matches `relayCutsetBound`.
- **Rate forms.** $c_1,c_2,c_3$ match `chongMotaniMinRate` with $S$ in place of EGN's $W$. $a_1,a_2,a_3,a_3'$ match `thm7MinRate` and `chongMotaniOrigMinRate`.
- **Transcription source.** I checked the transcription against the EGN text: Thm 1 (Theorem 7, three-constraint form), Thm 2 (CM11), Remark 1 (form (7)). They agree term by term.

#### Mismatches between the Lean files and earlier informal claims (paper follows Lean)

1. **Exact capacity of $K$.** The informal claim was $C(K)=R_{\rm CM}(K)\approx1.5822650$. Lean proves only
   $C(K)\leR_{\rm CM}(K)$, $R_{\rm CM}(K)>1.5817$ and $C(K)\le1.58269$. Equality needs CM11 achievability,
   which is not formalized, so it appears only in Remark 1. The paper also does not claim the
   closed-form $\alpha^*$ characterization.
2. **Masked-MAC class $W_{f,k}$.** The informal claim covered the whole class. Lean covers only
   $K$ ($f=+$, $k=2$), so the general class is not stated.
3. **Theorem 7 and cut-set values on $K$.** The informal claims were $R_7(K)=3/2$ and
   $C_{\rm cs}(K)=\log3$. Lean proves only $\le3/2$ and $\ge\log3$, and the paper states these.
4. **Channel $K_{\rm AND}$.** The claims $R_{\rm CM}(K_{\rm AND})\le1.5232485$ and
   $\frac12R_{\rm CM}(K^{(2)}_{\rm AND})\ge1.5240613$ are not in Lean. They are mentioned only as an
   open question, without numbers.
5. **Relay-without-delay witness.** The informal witness was $W_{\rm CSI}(4/5,2)$, with a
   64-letter relay alphabet and a CF-based two-use argument. Lean uses
   $W_{\rm CSI}(\epsilon,6)$ for all $\epsilon\in[4/5,1)$ and an analytic derivative argument
   with point-to-point random coding only. Its relay alphabet has $2^{18}$ letters, and the
   paper states this alphabet honestly. The informal numerical value
   $C_{\rm RWD}(W_{\rm CSI}(4/5,6))\ge1.5179124$ (from a different, refined scheme) is not
   claimed.
6. **Further RWD results not in Lean.** The RWD outer bound $\mathcal O^{\rm CSI}(4/5)<\log3$,
   the $K_{\rm BEC}$ results and the hybrid comparison are not in Lean and are omitted.
7. **Framing.** "Disproof of Chong–Motani Theorem 2" does not appear anywhere. The paper states
   that the rate is achievable and is not used in any proof, and that the results concern
   non-tightness only, as the 2026-12-02 audits require. The Lean docstrings in S/W still use
   "disproof of tightness" wording. That wording is accurate for the `not_forall_*` statements
   but should not be copied into prose.
8. **Theorem numbering.** "Theorem 2" is the numbering of the EGN ITW 2021 restatement, not
   verified as CM11's own. The paper therefore writes "the original form [CM11], as restated
   in [EGN21, Thm. 2]". The Lean docstrings' "Chong–Motani (2011) Theorem 2" may be a
   misattribution of numbering. This is flagged for the primary-source check.

#### Mathematical correctness (self-audit; every proof re-derived by hand)

- **Prop. 1.** Both embeddings are re-derived, including the penalty identity (eq. 3) via
  $V-(U,X_r,Y_r,Q)-(X,Y)$ and the conditional independences of $W$ used to equate terms.
- **Thm. 1(a).** I re-derived $a_3\le H(B+R\mid W,Q)$ independently; it is not in the
  earlier attempt files, which only asserted it.
- **Thm. 1(c).** I re-derived the converse. Deterministic relay maps suffice, because the
  operational definition uses deterministic maps.
- **Thm. 1(d).** I reconstructed the case split from the Lean statement. It needs
  $p\bar p+q\bar q\le p\bar q+\bar pq$, which is $(p-q)^2\ge0$. I added exact integer
  certificates $3^{12}>2^{19}$ and $5^{50}<2^{48}3^{43}$, both checked in Python. Printed
  decimals: $2h(19/80)=1.58171618\ldots$ and $h(1159/3200)+2041/3200=1.58229650\ldots$ are
  lower bounds truncated downward; $h(9/25)+16/25=1.58268318\ldots<1.58269$ is rounded up.
- **Thm. 2.** I re-derived the coefficient $(5\epsilon-4)/4$, the erasure identity and the
  conditional independence of $B$ and $(T,N)$ given $(S,U)$.
- **Lemma 6.** I re-derived all 36 table entries and the derivative $2/3$ for the $(0,1)$
  block.
- **Lemma 5.** Expurgation is used to pass to a subcode without increasing the average error.

#### Issues found and fixed during drafting

1. A "$\le3/2$" part of Lemma 2 and the "maximum $<1.58269$" part of Theorem 1(d) were not
   literally Lean statements. They were moved into proofs.
2. "All three suprema lie in $[0,\log|\mathcal{Y}|]$" was removed, because it was not needed and not
   gated.
3. One overfull hbox (0.97 pt) was fixed.

#### Novelty and literature check

Primary sources read:

- **EGN ITW 2021.** I read the full text, both the CUHK preprint and the IEEE ITW version
  (DOI 10.1109/ITW48936.2021.9611407). It confirms Thms 1–2, Remark 1 and form (7). It cites
  the CM conjecture as [CMG07, Remark 6] and [CM11, Remark 6], and gives no DM example.
- **El Gamal–Hassanpour–Mammen 2007.** I read the authors' copy. It confirms Willems' remark
  (Remark 2 after Theorem 2) on the relay sender alphabet of all mappings.
- **Bibliographic metadata.** Crossref confirmed the metadata of CEG79, CMG07, CM11,
  EGN21/ITW, EGN22, EMZ06, EHM07 and Shannon58.
- **CM11 itself.** Not obtained: it is behind the IEEE paywall, and Chong's NUS thesis on CORE
  was blocked by Cloudflare. **This is a blocking item.**

Web searches (2026-12-02):

- Chong–Motani Remark 6 resolved on a DM example;
- relay capacity exceeding single-letter rates via two-letter discrete schemes;
- the CM bound versus Theorem 7;
- relay without delay together with Shannon strategies.

What the searches found:

- No prior DM example with $R_{\rm CM}>R_7$, and no proof that $C>R_{\rm CM}$ on any finite DM-RC.
- Liu–Li–Ong–Yener, arXiv:2507.09193 (bistatic ISAC over relay channels), which a search
  snippet described as discussing CMG-type strategies. Its abstract does not settle the
  question.
- Shiu, arXiv:2609.18727 (Sept. 2026). It refutes a different claimed capacity
  characterization (Ponniah, arXiv:2609.15709), on a binary channel with a noiseless direct
  link. It does not mention Chong–Motani or Theorem 7, so there is no overlap.

Prior art that must be credited:

- **Channel $K$ and the two-letter Theorem 7 gap.** These come from a public Lean contribution
  by GitHub user YOHSUKE-TAKAHASHI (lefttosolve2/open-math-agents, pull 40259, closed
  2026-11-28, title "itp-relay-channel"; the metadata was checked with `gh`). It is cited as
  [Takahashi26]. The contribution was reportedly written with AI assistance, and human authors
  should decide the final form of this credit.
- **Two-letter Gaussian schemes** are credited to El Gamal–Mohseni–Zahedi (EMZ06).
- **Propositions 1–2** are credited as known: EGN Remark 1 and CM11 Remark 6. They are proved
  only for completeness.

Assessment: new, as far as we can tell after the searches above.

- The first DM separation $R_7<R_{\rm CM}$.
- The converse $C(K)\leR_{\rm CM}(K)$.
- The first finite DM-RC with $C>R_{\rm CM}$, together with the elementary single-letter bound of
  Theorem 2.

Significance is moderate. The gap on the lifted channel is small (about $3.6\times10^{-4}$ bits
with this scheme), and the channel is artificial. A referee may judge this to be
correspondence-length.

## Known Limitations / Fatal Weaknesses (if any)

- The relay alphabet of the strict-suboptimality channel has $2^{18}$ letters. The channel is
  a Shannon-strategy lift, and its destination observes the erasure pattern and a masked copy
  of the relay noise. A referee may object that it is artificial. The paper acknowledges this
  in Remark 2.
- CM11 was not read in the primary source.
- No result here is a "disproof": CM11's achievability theorem is untouched.

## Concrete Next Steps

1. Fresh-context Pass-2 adversarial IEEE T-IT referee (coordinator), including an
   independent re-derivation of Theorem 1(a), 1(c), Theorem 2 and Table I.
2. Obtain CM11 (IEEE TIT 57(3):1249–1266). Confirm its own numbering of the improved bound, the
   exact constraint set and the wording of Remark 6. Adjust the citations if needed.
3. Decide how to credit [Takahashi26]. Confirm with the human authors that citing a GitHub
   pull request is acceptable, or find a citable archival form.
4. Optional strengthening: formalize Remark 2(2), which would make $R_{\rm CM}$ exact on
   $\mathrm{Lift}(G_{\epsilon,6})$, and seek a rigorous small-alphabet example such as the $B\cdot R$
   variant of $K$.
5. Independent human expert verification of all proofs and code, and final author attribution,
   before external submission.
