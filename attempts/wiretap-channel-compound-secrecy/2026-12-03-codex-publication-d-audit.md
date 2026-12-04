---
problem: wiretap-channel-compound-secrecy
date: 2026-12-03
attempter: codex-publication-d
model: gpt-6.2-sol
type: survey
status: unverified
---

## Summary

The frozen proposition compares the regularized capacity with an enlarged conditional one-use expression. The published Liang–Kramer–Poor–Shamai (LKPS) bound has one unconditioned prefix auxiliary. The same kernel-verified witness refutes tightness of the published bound because the latter is the constant-conditioning specialization, and the witness also gives a direct coding argument with zero leakage. The search found related two-link secret splitting but no preceding fixed-state classical example with this one-use versus multiletter gap.

## Approach

I read the frozen definition, its upper-bound certificate, the solution's construction and exact finite counts, and both earlier attempts. I checked notation, encoder randomness, fixed state over a word, state knowledge, error and leakage in the journal source. I then looked for earlier examples that would establish a positive secrecy capacity with zero in the published one-use expression.

## Claims

1. **[proved]** The frozen `lkpsSingleLetterBound` enlarges the published LKPS Theorem 1 expression. Choosing the conditioning variable constant recovers each published objective. The joint-law clauses in Lean also permit all state-independent joint laws of the two auxiliaries and input, while the docstring names a chain between the auxiliaries and input.
2. **[proved]** The frozen counterexample also separates the published expression from operational capacity in the standard stochastic-encoder compound model. Its one-use expression is zero and rates approaching $1/4$ bit per use are reliable with zero leakage in both states. The statement holds with the receiver state knowledge and normalized equivocation used by LKPS, and also without receiver state knowledge under strong secrecy.
3. **[proved]** If the encoder arrow in LKPS Definition 2(ii) is read as forbidding private randomization, the example has zero operational secrecy capacity under that restriction. The published proof explicitly allows private randomization, so an interpretation of the arrow as a deterministic-only requirement is inconsistent with the proof's coding model.

## Details

**Published expression and formal quantifiers.** In the journal paper, pp. 2–3, Definition 1 permits independently indexed receiver and eavesdropper marginals on finite alphabets, constant over a word. Theorem 1, equations (6)–(7), maximizes $\min_j I(V;Y_j)-\max_k I(V;Z_k)$ over the common law $P_{VX}$. The paper calls its sole auxiliary $U$, renamed here to $V$. The joint output coupling given the input has no effect on either term. A full Cartesian product of the two marginal families can be indexed by pairs in Lean. For the concrete witness there is one common Bob marginal and two Eve marginals, so the actual family already has both pairs. Every block prefix and input law in the formal capacity is common to all states. The product `(W s).power n` fixes the same $s$ at each position. Eve knows her state. Bob need not know it because his marginal is the same in both states. Bjelaković–Boche–Sommerfeld's no-CSI model has one stochastic encoder and one decoder, with a maximum over states for leakage. Their limit equals the supremum used in Lean by superadditivity and Fekete's lemma.

**Nonvacuity and witness.** The solution takes $k_S=2$, $k_X=k_Y=4$, and $k_Z=2$. The state-indexed infima and suprema are over nonempty finite sets. A constant prefix realizes zero in both rates. The terms are bounded above by the output entropy bound, with the factor $n$ in the block rate, and the formal proof exhibits the needed boundedness when applying `le_csSup`. Bob's output label is $(J,X_J)$, for independent fair $J$ fresh at every use. Eve's output in state $s$ is $X_s$. The branch information identity
$$
 I(V;J,X_J\mid U)=\tfrac12 I(V;X_0\mid U)+\tfrac12 I(V;X_1\mid U)
$$
holds for every frozen auxiliary law. The maximum of its two summands before weighting is at least their average. Taking $U$ constant yields the published zero upper bound directly, and a constant prefix attains zero.

For two uses choose a fair bit $K$ independently of a binary prefix $V$, and repeat $(K,K\oplus V)$. Each Eve sees a repetition of one bit whose law is independent of $V$. Bob's two tags differ with probability $1/2$, in which case he knows $V$. On the other event a single unbiased share is independent of $V$. Thus his decoded output is a binary erasure channel with erasure probability $1/2$ per two physical uses. A capacity-achieving code on this erasure channel, with independent keys for the different pairs, gives reliable rates below $1/4$. For every outer message the Eve distribution is the same, so $I(M;Z_s^n)=0$ simultaneously for the two fixed states. This argument uses private randomness, with neither shared randomness nor state information at the encoder. In the kernel proof, the regularized lower bound comes from the corresponding admissible two-use probability law and the exact mutual-information evaluation of the decoded output.

**Encoder convention.** LKPS Definition 2(ii), p. 3, writes an encoder $f:\mathcal W\to\mathcal X^n$. The proof of Theorem 1 instead specifies stochastic prefixing on p. 9 and explicitly selects the private randomization index uniformly on p. 10 after (A.11). Its weak-secrecy criterion is normalized equivocation with $R=R_e$, equations (3)–(5), which follows here from zero leakage. For the literal deterministic restriction, $I(M;Z_s^n)=H(Z_s^n)$ in each state. The concatenated two possible Eve outputs determine $X^n$, so $H$X^n$\le H(Z_0^n)+H(Z_1^n)=o$n$$ at weak secrecy. Fano's inequality and data processing bound any reliable message rate by $H$X^n$/n+o(1)$. This restricted model therefore has zero secrecy capacity on the witness.

## Verification

I unfolded `compoundWiretapRateN`, `compoundSecrecyCapacity`, `lkpsSingleLetterBound`, and the channel and auxiliary definitions in `WiretapChannelCompoundSecrecy.lean`. I checked the solution's fair independent selectors, nonempty-state suprema, and exact output law. The operational transfer above is a mathematical comparison with the published coding model. The coordinator independently replayed the frozen Lean theorem against the standard axioms.

I searched for “compound wiretap counterexample single-letter,” “fixed-state compound wiretap superadditivity,” “compound wiretap zero one-use positive capacity,” “random access two streams eavesdropper exclusive selector,” and 2025–26 arXiv work on nondegraded compound secrecy. The closest scheme I found is the two-link secret splitter of Boutros, Dedeoglu, and Bloch. Their Fig. 1 and Sec. IV use Bob outputs on two separate parallel links, with Eve seeing one fixed link. With independent binary erasures on those links, Bob gets both input bits with positive probability in one use. An unbiased input parity then has positive information at Bob and zero at either Eve already in the published one-use objective. The exclusive coordinate selector has different joint reception events even though its two per-stream erasure marginals look similar.

Bjelaković–Boche–Sommerfeld's Sec. 4.2 is a gap between configurations with and without transmitter state information, with their no-CSI capacity zero. The results of Bloch–Laneman, Chou, and Liu–Li give the capacity in regularized or information-spectrum form or rederive one-use achievability. Schaefer–Boche's compound broadcast work treats a common and a confidential message. Its coding bounds and the survey's Theorems 3–6 do not give this gap. The 2026 Boche–Cai–Chen–Geitz work changes the state during a word and concerns an arbitrarily varying model. I found no earlier result with the same fixed-state gap. I did not infer an unrestricted single-letter impossibility from the counterexample.

## Dead ends

Identifying the frozen conditional expression literally with equation (6) would misattribute that equation. The logical comparison goes in the other direction and preserves the separation. Treating Bob's fresh output tag as state information about Eve would change the channel law. Treating Eve's fixed choice as another fresh selector would let her simulate Bob and eliminates the demonstrated secrecy advantage.

## References

- Y. Liang, G. Kramer, H. V. Poor, and S. Shamai, “Compound wiretap channels,” *EURASIP J. Wireless Commun. Netw.*, 2009, Art. no. 142374. Published version, pp. 1–3 and 9–10, Definition 1–2, equations (1)–(7), Appendix A. [Journal PDF](https://jwcn-eurasipjournals.springeropen.com/counter/pdf/10.1155/2009/142374.pdf)
- I. Bjelaković, H. Boche, and J. Sommerfeld, “Secrecy results for compound wiretap channels,” *Probl. Inf. Transm.*, vol. 49, no. 1, pp. 73–98, Mar. 2013. Published original and author version v2, secs. 2, 3.3 and 4.2. [Journal record and original Russian full text](https://www.mathnet.ru/eng/ppi2104) · [English author version](https://arxiv.org/pdf/1106.2013v2)
- M. R. Bloch and J. N. Laneman, “Strong secrecy from channel resolvability,” *IEEE Trans. Inf. Theory*, vol. 59, no. 12, pp. 8077–8098, Dec. 2013. Accepted author version v3, Sec. VI-B, Propositions 5–6. [Author version](https://arxiv.org/pdf/1105.5419v3)
- R. F. Schaefer, H. Boche, and H. V. Poor, “Secure communication under channel uncertainty and adversarial attacks,” *Proc. IEEE*, vol. 103, no. 10, pp. 1796–1813, Oct. 2015. Published Sec. III-B, Proposition 1 and Theorems 3–6. [Published PDF](https://mediatum.ub.tum.de/doc/1289518/document.pdf#page=8)
- R. F. Wyrembelski and H. Boche, “Strong secrecy in compound broadcast channels with confidential messages,” *Proc. IEEE Int. Symp. Inf. Theory*, 2012. Conference paper, compound common and confidential messages model. [Proceedings PDF](https://mediatum.ub.tum.de/doc/1108252/909649.pdf)
- J. J. Boutros, V. Dedeoglu, and M. R. Bloch, “The anti-diversity concept for secure communication on a two-link compound channel,” *Proc. Int. Zurich Seminar Commun.*, Feb. 2014, pp. 116–119. Published Fig. 1, Sec. IV and Theorem 4. [Proceedings PDF](https://doi.org/10.3929/ethz-a-010095293)
- R. A. Chou, “Explicit wiretap channel codes via source coding, universal hashing, and distribution approximation, when the channels’ statistics are uncertain,” *IEEE Trans. Inf. Forensics Security*, vol. 18, pp. 117–132, 2023. Author version, Theorem 5 and Sec. III. [Author version](https://arxiv.org/abs/2002.01924)
- Y. Liu and C. T. Li, “One-shot information hiding and compound wiretap channels,” arXiv:2609.22439v1, Sep. 2026, Sec. V, Theorem 5 and equation (9). [Preprint](https://arxiv.org/abs/2609.22439)
- H. Boche, N. Cai, Y. Chen, and M. Geitz, “Cryptographic and information-theoretic security capacities for general arbitrarily varying wiretap channels,” arXiv:2605.06751v2, 2026, channel model. [Preprint](https://arxiv.org/abs/2605.06751)
- Earlier attempts `2026-12-02-codex-open-quantum.md` and `2026-12-03-codex-attack-compound-wiretap.md`.
