---
problem: intrinsic-vs-secret-key-gap
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: verified
---

## Summary

This is an adversarial audit of what the kernel-checked theorem
`InfoTheory.Solutions.IntrinsicVsSecretKeyGap.proof : Statement` means.

**Verdict: the formalization is faithful.** The theorem formally resolves the classical
bipartite bound-information *existence* question in the sense of Gisin and Wolf (Definition 2,
CRYPTO 2000): some finite source has `I(X; Y ↓ Z) > 0` and `S(X; Y ‖ Z) = 0`, with unlimited
two-way public discussion. The audit found no restriction in Core that makes "`S = 0`"
easier than in the literature.
- Core's protocol class induces exactly the same joint laws as the finite-alphabet
  literature model with arbitrary independent local randomness.
- Core's secrecy condition is the *weakest* standard one, so Core's `S` is at least the strong
  or composable rate.
- The Lean converse works at a single blocklength, so the rate convention (lim inf or lim sup)
  does not matter.
- Core's infimum for `intrinsicInfo` equals the Maurer–Wolf value, by Christandl–Renner–Wolf
  2003.

**Prior art.** No result before Pauwels–Gisin–Renner (arXiv:2607.25838, v1 28 Jul 2026,
unrefereed) implies the Statement. Mathematically, the Lean development is therefore a
machine-checked re-proof of PGR Theorem 1, the `S = 0 < I↓` part, along a more elementary
route. It does not re-prove an older theorem.

**Scope.** The problem file also asks to characterize when `S = I↓`. That is still open, so the
correct catalog status is `partially-solved`, not `solved`.

## Approach

1. We read every Core definition the Statement depends on: `secretKeyCapacity`,
   `publicDiscussionTranscript`, `sourcePower` and `intrinsicInfo`
   (`lean/InfoTheory/Core/SecurityStats.lean`); and `log2`, `negPLogP`, `shannonEntropy`,
   `condEntropy`, `condMutualInfo`, `ProbDist.map` and `DMC`
   (`Core/Entropy.lean`, `Core/Channels.lean`).
2. We compared them with the literature definitions:
   - Gisin–Wolf 2000 (arXiv:quant-ph/0005042, fetched);
   - Gohari–Anantharam 2010, Defs. 1–3 (author PDF, fetched);
   - PGR v2, App. A (fetched);
   - Maurer 1993 and Maurer–Wolf 2000. Their PDFs were fetched, but the text layer could not be
     extracted (see Dead ends).
3. We read the top-level structure of the Lean proof: `ivsk_intrinsicInfo_ge`,
   `ivsk_converse`, `ivsk_secretKeyCapacity_eq_zero` and `proof` in
   `lean/InfoTheory/Solutions/IntrinsicVsSecretKeyGap.lean`. We checked which Core hypotheses
   each step consumes.
4. We surveyed prior work, via the related-work sections of PGR and of Khesin–Tung–Vedula 2023,
   plus web searches, for any earlier result that would already imply the Statement.

We did not re-run Lean. The proof was verified twice before this audit; see the plan file.

## Claims

1. **[proved]** The frozen `Statement` is exactly Gisin–Wolf bound information (their
   Definition 2: `I(X; Y ↓ Z) > 0` and `S(X; Y ‖ Z) = 0`) over finite alphabets. It implies the
   Renner–Wolf formation-cost version `S = 0 < I_form`, given `I↓ ≤ I_form` (RW 2003, cited;
   `I_form` is not in Core).
2. **[proved]** Fix the blocklength `n`. Consider the joint laws of
   `(Xⁿ, Yⁿ, Zⁿ, T, K_A, K_B)` produced by finite-round, finite-alphabet interactive protocols
   with arbitrary independent local randomness and possibly randomized key maps. Each such law
   is, up to a bijective re-encoding of `T`, the law produced by a Core protocol. So Core's
   restrictions (randomness on `Fin kRA`, one `Fin kM` symbol per round, strict alternation with
   Alice first, deterministic key maps) cost nothing.
3. **[proved]** Core's single condition `log₂ kK − H(K_A | Zⁿ, T) ≤ nε` is equivalent to
   Maurer's weak secrecy plus uniformity, up to replacing `ε` by `2ε`. The rate conditions are
   also equivalent up to `2ε`. Strong secrecy (Maurer–Wolf 2000) and composable distance-based
   secrecy each imply the Core condition. Hence `S_Core = S_weak ≥ S_strong` and
   `S_Core ≥ S_composable`, and `S_Core = 0` gives `S = 0` under every standard notion.
4. **[sketch]** **Rate conventions.** Core requires a protocol for *every* `n ≥ N`, which is a
   lim-inf convention, the same as PGR App. A. A lim-sup convention (Gohari–Anantharam 2010,
   Def. 3) asks only for infinitely many `n`, so its rate set is formally larger. The Lean lemma
   `ivsk_converse` holds for each single `n` and each protocol, though, so the same contradiction
   follows at any one `n > 8/R`. The conclusion `S = 0` therefore holds under either convention.
5. **[proved]** (given Christandl–Renner–Wolf 2003, cited) For every finite source, Core's
   `intrinsicInfo` (an infimum over channels `Z → Fin kZb`, all `kZb`) equals the Maurer–Wolf
   `I(X; Y ↓ Z)` (an infimum over all channels).
   - **[sketch]** The Lean bound `I(X; Y | Z̄) ≥ 1/(5832 ln 2)` also extends to arbitrary
     output alphabets without using CRW.
6. **[proved]** (by reading the Lean source) The proof does not use a junk value.
   - `S = 0`: an arbitrary Core protocol is fed to `ivsk_converse`. Every rate in the set is
     shown to be `≤ 0`, and `Real.sSup_nonpos` closes the bound. So the rate set is contained in
     `{0}`.
   - `I↓ > 0`: the proof uses `le_csInf` on a nonempty set, with a bound for every channel.
   - No extra hypothesis restricts the protocol class.
7. **Non-degeneracy of Core's `S`.** Take `X = Y` a uniform bit and `Z` constant.
   - **[proved]** Rate 1 is in Core's rate set.
   - **[sketch]** Every source's rate set is bounded above by `I(X; Y)`. Hence
     `secretKeyCapacity = 1` for this source, and Core's `S` is not identically 0. Without this,
     the Statement could be trivially true.
   - This is not machine-checked. The certificate still lists boundedness as uncertified.
8. **[heuristic]** No result published before PGR (July 2026) implies the Statement. Where we
   looked is listed in Details, Claim 8.
9. **[sketch]** (combining cited results with Claims 1–5) The witness has
   `S = 0 < I(X; Y ↓↓ Z)`. Khesin–Tung–Vedula 2023 proved that `I↓↓ = 0` exactly when `I↓ = 0`.
   So the conjecture `S = I↓↓` (KTV Conjecture 2.9) is false, as PGR note in their footnote 1.
   This is informal, since `I↓↓` is not in Core.
10. **[proved]** The problem file asks more than the `Statement`: it asks for the class of
    sources with `S = I↓`. That part is open, so the status is `partially-solved`.

## Details

### Core `secretKeyCapacity` against the literature

| feature | Core | literature | effect on "`S = 0`" | used by the Lean proof? |
|---|---|---|---|---|
| source | i.i.d. `sourcePower P n`, finite alphabets | same | none | — |
| local randomness | `Pa`, `Pb` on `Fin kRA`, `Fin kRB`; any real weights; independent of each other and of the source | arbitrary independent private randomness (AC 1993; GA 2010 Def. 3; PGR App. A) | none (Claim 2) | no; the rectangle lemma holds for any randomness |
| rounds | any finite `r`, chosen per `n` and `ε` | arbitrary finite number (PGR: "arbitrary finite-round") | none | no |
| message format | one `Fin kM` symbol per round; strict alternation; Alice first | finite message sets, any speaking order | none (padding and merging, Claim 2) | no |
| keys | deterministic maps (own source, own randomness, transcript) → common `Fin kK` | maps of the local view, possibly randomized | none (the randomization goes into `R_A`, `R_B`) | no |
| reliability | `Pr[K_A ≠ K_B] ≤ ε` | same | none | yes (Fano) |
| secrecy and uniformity | `log₂ kK − H(K_A | Zⁿ, T) ≤ nε` | Maurer 1993: `I(K; Zⁿ T) ≤ nε` and near-uniformity; MW 2000: `≤ ε` (strong); composable: distance | Core is the weakest, so `S_Core ≥ S_strong` (Claim 3) | yes, only this combined inequality |
| rate | `log₂ kK / n ≥ R − ε` for all `n ≥ N` | `H(K)/n ≥ R − ε` eventually (Maurer); lim inf (PGR); lim sup (GA) | none for lim inf; the converse is per-`n` (Claim 4) | one `n` |
| units | `condEntropy` and `log2` both in bits (`negPLogP` uses `log2`) | bits | had `condEntropy` been in nats, `S_Core` would be 0 for *every* source and the Statement trivial; it is not | — |
| supremum | `sSup` on ℝ (junk `0` if unbounded or empty) | supremum | irrelevant for the witness: rate set ⊆ `{0}` (Claim 6) | no |

**Claim 2 (exact reduction to Core protocols).** Fix `n` and a literature protocol: finitely
many rounds, finite message sets, local randomness `R_A ∈ (Ω_A, P_A)` and
`R_B ∈ (Ω_B, P_B)`, independent of each other and of the source.
- Merge consecutive messages from the same speaker into one symbol of a product alphabet.
  Insert a constant dummy message whenever a party would otherwise speak twice. Pad to a fixed
  length. Embed all message sets into one `Fin kM`. The new transcript is a bijective function
  of the old one, so `H(K_A | Zⁿ, T)` and the error event are unchanged.
- For each `r_A`, Alice's behaviour (message maps and key map) is a *deterministic strategy*
  `σ_A(r_A)`. It is drawn from the finite set `Σ_A` of all maps from (round, `xⁿ`, history) to
  messages, together with all maps from (`xⁿ`, transcript) to keys. Let `Pa` be the law of
  `σ_A(R_A)` on `Σ_A ≅ Fin kRA`. Set `aliceMsg t x σ h := σ(t, x, h)` and
  `keyA x σ f := σ_key(x, f)`. Do the same for Bob.
- Then `(Xⁿ, Yⁿ, Zⁿ, σ_A(R_A), σ_B(R_B))` has the law `sourcePower P n ⊗ Pa ⊗ Pb`. Every
  protocol output is a function of this tuple, so the joint law of
  `(Xⁿ, Yⁿ, Zⁿ, T, K_A, K_B)` is the same.
- Randomized key maps are absorbed the same way. If a model instead draws fresh randomness at
  each round (behavioural randomization), let `R_A` be a table of independent draws, one per
  (round, `xⁿ`, history). The table is finite, so it again has a law on some `Fin kRA`.

**Claim 3 (secrecy conventions).** Write `L = log₂|K|`. Fix the blocklength `n`.
- *Core(ε) ⇒ Maurer(2ε).* We have `I(K_A; ZⁿT) = H(K_A) − H(K_A | ZⁿT) ≤ L − H(K_A | ZⁿT) ≤ nε`.
  Also `H(K_A) ≥ H(K_A | ZⁿT) ≥ L − nε`. Finally `H(K_A)/n ≥ L/n − ε ≥ R − 2ε`.
- *Maurer(ε) ⇒ Core(2ε).* We have `L − H(K_A | ZⁿT) = (L − H(K_A)) + I(K_A; ZⁿT) ≤ 2nε`, and
  `L/n ≥ H(K_A)/n ≥ R − ε`.
- *Strong and composable.* Strong secrecy (`I ≤ ε`, `L − H ≤ ε`) gives Core(ε) once `n ≥ 2`.
  Distance-based secrecy gives weak secrecy by continuity of entropy (PGR App. A).

So the achievable-rate sets of Core and of Maurer's weak definition coincide. The strong and
composable rate sets are contained in them.

**Claim 4 (one blocklength suffices).** `ivsk_converse` states the following. For every `n` and
every Core protocol satisfying Core's error and secrecy conditions with parameter `ε`,
`log₂ kK ≤ nε + 1 + ε log₂ kK`. Now combine it with `log₂ kK ≥ n(R − ε)` and take
`ε = min(R/4, 1/2)`. This gives `3nR/8 ≤ (1 − ε) n (R − ε) ≤ 1 + nε ≤ 1 + nR/4`, so `nR ≤ 8`.
So a single protocol at a single `n > 8/R` already contradicts `R > 0`. This is exactly the
arithmetic of `ivsk_secretKeyCapacity_eq_zero`.
- Under a lim-sup convention, such an `n` exists.
- Under Maurer's separate conditions, apply Claim 3 and use `2ε`.

The step "the same arithmetic under another convention" is not separately checked in Lean,
hence `[sketch]`.

**Claim 5 (intrinsic information).** Core's channel class is contained in the class of all
channels, so `inf_Core ≥ I↓_MW`. CRW 2003 shows that `I↓_MW` is attained by some channel with
`|Z̄| ≤ |Z|`. Such a channel belongs to Core's class, so `inf_Core ≤ I↓_MW`. Hence the two are
equal.
- Core's set of values is nonempty (`kZb = 1`) and bounded below by 0 (`condMutualInfo_nonneg`).
  So `sInf` is a true infimum.
- *Sketch without CRW.* For any output alphabet, the slice of `Z̄ = z̄` is a mixture
  `Σ_z w_z M_z`. The 2×2 identity and the bound `s − |t|` in the survey's Claim 2 are pointwise
  in `z̄`, and Pinsker holds for general alphabets. The sum in the Lean bound therefore becomes
  an integral with the same constant.

**Claim 6 (top-level structure).**
- `ivsk_secretKeyCapacity_eq_zero` is `le_antisymm (Real.sSup_nonpos …) (Real.sSup_nonneg …)`.
  The first argument assumes `R > 0` is in the set. It then takes `n = max N (⌈8/R⌉₊ + 1)` and
  destructures Core's existential completely (`r, kK, kM, kRA, kRB, Pa, Pb, aliceMsg, bobMsg,
  keyA, keyB`). It passes Core's two conditions `hrest.1` and `hrest.2` unchanged to
  `ivsk_converse`, where all of these are universally quantified. The positivity hypotheses on
  `kM`, `kRA` and `kRB` are discarded.
- `ivsk_converse` chains four steps:
  - `ivsk_transport_sec`: the Core secrecy term is `H(K_A | Zⁿ, T)` in the "world" model;
  - `ivskHC_mono`: hybrid tensorization of the less-noisy comparison;
  - `ivsk_CI`: exact factorization under `Jⁿ`, from `ivsk_transcript_rect` and the rank-one
    slices;
  - `ivsk_fano`, with `ivsk_transport_err`.
- `ivsk_intrinsicInfo_ge` applies `le_csInf`. The constant channel gives nonemptiness, and
  `ivsk_cmi_bound` covers every `kZb` and every `W`.
- `proof` packages the witness `⟨2, 2, 3, ivskP, …⟩`. `Statement` is fully qualified, so nothing
  in the Solutions namespace can shadow the Core constants.
- We recomputed the witness: `ivskP(x, y, z) = p_XY(x, y) W_Z((x, y), z)` reproduces PGR Table I
  in all 12 cells.

**Claim 7 (non-degeneracy).**
- *Achievability.* Take `P(x, y, z) = ½[x = y][z = 0]` with `kZ = 1`. Choose `r = 0`,
  `kM = kRA = kRB = 1`, point masses for `Pa` and `Pb`, `kK = 2ⁿ`, and let `keyA` and `keyB` be
  a fixed bijection `(Fin n → Fin 2) ≃ Fin 2ⁿ` applied to `xⁿ` and to `yⁿ`. Then the error is 0.
  Since `Zⁿ` and `T` are constant, `H(K_A | Zⁿ, T) = n = log₂ kK`, and the rate is 1. So
  `1 ∈` the rate set for every `ε`.
- *Boundedness (sketch).* For any source and protocol,
  `log₂ kK − nε ≤ H(K_A | ZⁿT) ≤ H(K_A | K_B T) + I(K_A; K_B | T)`, which is at most
  `1 + ε log₂ kK + I(Xⁿ R_A; Yⁿ R_B | T)`, which is at most `1 + ε log₂ kK + n I(X; Y)`. The
  last step is Maurer's lemma. It is a chain-rule induction over messages, and it uses the same
  fact as `ivsk_transcript_rect`: each message depends on one side and the past. So every rate is at
  most `(I(X; Y) + ε + 1/n)/(1 − ε) + ε`, and the set is bounded by about `I(X; Y)`.
- *Recommendation for the `Known/` owner.* Prove `secretKeyCapacity` `= 1` for the perfectly
  correlated bit, together with the general bound `≤ I(X; Y)`. That would certify inside Lean
  that the Statement is non-vacuous. It is not needed for the correctness of `proof`.

**Claim 8 (prior art; where we looked).**
- *Gisin–Wolf 2000* (fetched). Definition 2 defines bound information. Conjectures 1–2 relate
  it to bound entanglement. The paper gives evidence, not a proof.
- *Gisin–Renner–Wolf 2001/2002.* Evidence for the Horodecki-derived distributions. PGR
  Theorem 2 shows that these distributions have `S > 0` for `3 < α ≤ 5`, so the historical
  candidates were never bound.
- *Renner–Wolf 2003* (abstract, via search). `I↓↓` and hence `S` "can be smaller than the
  intrinsic information by an arbitrarily large factor; this is used to prove the existence of
  the phenomenon of bound information asymptotically". This is a statement about a ratio along
  a family, not a single source with `S = 0`.
- *Renner–Wolf 2002* (ISIT, "Towards proving the existence of 'bound' information"). Partial.
- *Acín–Cirac–Masanes 2004 and Masanes–Acín 2006.* Multipartite bound information, with three
  or more honest parties. The proofs group parties across bipartitions, which is impossible with
  two honest parties (PGR p. 2).
- *Masanes–Winter 2010* (non-distillability criteria), *Prettico–Acín 2013* (activation
  question) and *Khatri–Lütkenhaus 2017* (numerical evidence, restricted two-way
  post-processing). None settles the question, per PGR p. 2.
- *Gohari–Günlü–Kramer 2020*, Prop. 1. This is the less-noisy comparison PGR use. GGK give no
  bound-information example.
- *Khesin–Tung–Vedula 2023* (fetched). They state bound secrecy as an open Conjecture 2.10.
- *PGR 2026* (v1 28 Jul, v2 8 Sep; fetched). This is the first claimed resolution. Their
  acknowledgments say the construction emerged from an exploratory dialogue with an AI tool,
  which identified GGK Prop. 1, and that the authors reconstructed every argument themselves.
  The paper is unrefereed.

We did not run a systematic database search (MathSciNet, Scholar citations of GW 2000). Hence
the label `[heuristic]`. That PGR's (July 2026) is the first claimed resolution rests on PGR's
and KTV's own surveys of the field.

**What the Lean result does not cover.**
- The characterization `S = I↓` versus `S < I↓`.
- `I_form` and `I↓↓`; those claims rest on the cited inequalities only.
- GGK's general comparison theorem. The Lean proof covers only the PGR channels; its hybrid and
  rectangle lemmas are generic.
- PGR Theorem 2 and Corollary 3.
- Human review of either PGR or the Lean development.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): checked Claim 1 against the Gisin–Wolf text (Definition 2, fetched), re-derived Claims 2–4, 6 and 7 by hand, and re-ran the Lean verification it had not re-run (VERIFIED, standard axioms). Claims 5, 8, 9 are correctly labeled as resting on cited results or heuristics. Outcome: verified. See `2026-12-01-claude-opus-5-5-audit.md`.

- Core definitions read in full at commit `570b6d1`. Lean was not re-run; the plan file
  records `verify_proof --verify` passing twice.
- We re-derived Claims 2, 3, 4 and 7 (achievability) by hand. We recomputed the witness cells
  from `ivskPXY` and `ivskWZ`.
- Reviewer note: this is an AI audit only (claude-opus-5-5). It does not move any attempt to
  `community-reviewed` or `verified`.

## Dead ends

- **Primary texts of Maurer 1993 and Maurer–Wolf 2000.** We fetched the ETH and Springer PDFs.
  The ETH files have font-encoded text layers that `pdftotext` cannot decode, and Springer needs
  authentication. Our description of Maurer's definition (weak secrecy, near-uniformity
  `log|S| ≤ H(S) + Nε`, "for all sufficiently large `N`") is therefore from memory. It agrees
  with GA 2010's remark that "Maurer argued that the assumption of uniformity could always be
  added without loss of generality", and with PGR App. A. Claim 3 covers all of these variants,
  so the verdict does not depend on the exact wording.
- **Renner–Wolf 2003 full text.** The IACR PDF returned 403, so only the abstract (via search)
  was used.
- **Looking for a Core mismatch that trivializes `S`.** Candidates checked and ruled out:
  - mismatched units, nats against bits;
  - a vacuous protocol set (Claim 7);
  - private randomness forced to be trivial, which it is not;
  - bounded rounds, which Core does not impose;
  - a too-strict secrecy condition: Core's is the weakest;
  - the key alphabet being forced to grow, which it is not: `kK` is free.

## References

- Prior attempts: `2026-11-28-claude-opus-5-5-bound-information-survey.md`,
  `2026-11-28-claude-opus-5-5-lean-proof-plan.md`.
- N. Gisin, S. Wolf, "Linking classical and quantum key agreement: Is there 'bound
  information'?", CRYPTO 2000, LNCS 1880, 482–500; arXiv:quant-ph/0005042 (Definition 2).
- U. M. Maurer, "Secret key agreement by public discussion from common information," IEEE TIT
  39(3), 733–742 (1993).
- R. Ahlswede, I. Csiszár, "Common randomness in information theory and cryptography, Part I,"
  IEEE TIT 39(4), 1121–1132 (1993).
- U. Maurer, S. Wolf, "Unconditionally secure key agreement and the intrinsic conditional
  information," IEEE TIT 45(2), 499–514 (1999).
- U. Maurer, S. Wolf, "Information-theoretic key agreement: From weak to strong secrecy for
  free," EUROCRYPT 2000, LNCS 1807, 351–368.
- M. Christandl, R. Renner, S. Wolf, "A property of the intrinsic mutual information," ISIT 2003,
  258.
- R. Renner, S. Wolf, "New bounds in secret-key agreement: The gap between formation and
  secrecy extraction," EUROCRYPT 2003, LNCS 2656, 562–577.
- A. Acín, J. I. Cirac, Ll. Masanes, PRL 92, 107903 (2004); L. Masanes, A. Acín, IEEE TIT 52,
  4686 (2006).
- A. A. Gohari, V. Anantharam, "Information-theoretic key agreement of multiple terminals —
  Part I," IEEE TIT 56(8), 3973–3996 (2010), Defs. 1–3 (author preprint).
- A. Gohari, O. Günlü, G. Kramer, "Coding for positive rate in the source model key agreement
  problem," IEEE TIT 66(10), 6303–6323 (2020); arXiv:1709.05174.
- A. B. Khesin, A. Tung, K. Vedula, "New properties of intrinsic information and their relation
  to bound secrecy," arXiv:2308.09031 (2023).
- J. Pauwels, N. Gisin, R. Renner, "Bipartite bound information exists," arXiv:2607.25838 (v2,
  8 Sep 2026), unrefereed.
