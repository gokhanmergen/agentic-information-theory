---
id: dna-storage-unordered-channel
title: Capacity of the Shuffled Noisy-Draws DNA Storage Channel with Deletion Noise
summary: A Lean-verified proof gives the capacity when each binary strand is read once with independent deletions and the traces arrive in random order. The formula subtracts the indexing cost from the ordered deletion capacity and takes the positive part.
status: partially-solved
formal_status: proved
formal_status_note: "Lean proves the frozen large-β identity, the clipped capacity formula for all β>1, and an exponential strong converse in the one-read independent-deletion model. Multiple reads and insertion–deletion remain outside the result."
category: network-coding
posed_by: Ilan Shomorony and Reinhard Heckel; Nir Weinberger and Neri Merhav
posed_year: 2021
tags: [network-coding, dna-storage, shuffling-channel, deletion-channel]
lean_module: InfoTheory.Problems.DnaStorageUnorderedChannel
lean_file: lean/InfoTheory/Problems/DnaStorageUnorderedChannel.lean
---

## Statement

Consider the **noisy shuffling channel** for DNA-based data storage with i.i.d. deletion noise $\mathrm{Del}_d$ ($d \in (0, 1)$) in the logarithmic molecule-length regime: an encoder stores a message by writing $M$ binary strands $x_1, \dots, x_M \in \{0, 1\}^L$ of length $L = \lfloor \beta \log_2 M \rfloor$ (where $\beta > 1$ is a fixed scaling parameter). Each strand passes independently through the binary deletion channel $\mathrm{Del}_d$, and the receiver observes only the **unordered multiset** of the $M$ resulting noisy strands (equivalently, the decoder must be invariant under arbitrary permutations of the $M$ output traces).

A storage rate $R \ge 0$ (bits per stored symbol) is achievable if for every $\varepsilon > 0$ and all sufficiently large $M$, there exist an encoder and a permutation-invariant decoder transmitting $\lfloor 2^{M L R} \rfloor$ messages with average block error probability at most $\varepsilon$. Let $C_{\mathrm{shuf\text{-}del}}(d, \beta)$ denote the supremum achievable rate, and let $C_{\mathrm{del}}(d)$ denote the Shannon capacity of the standard (ordered) binary deletion channel $\mathrm{Del}_d$.

**Open Problem:** Determine the exact capacity of the shuffled noisy-draws DNA storage channel under deletion (and insertion–deletion) noise for arbitrary molecule-length scaling $\beta > 1$ and coverage depth. In particular, **does the Shomorony–Heckel shuffling-penalty law hold for the binary deletion channel at sufficiently large $\beta$**—i.e., for every $d \in (0, 1)$, does there exist $\beta_0 > 1$ such that for all $\beta \ge \beta_0$,
$$C_{\mathrm{shuf\text{-}del}}(d, \beta) = C_{\mathrm{del}}(d) - \frac{1}{\beta}?$$

## Background

In DNA data storage, information is synthesized onto millions of short DNA molecules stored together in a pool, losing all spatial ordering, and read via random sampling (PCR amplification and shotgun sequencing) accompanied by substitution, insertion, and deletion errors. Heckel, Shomorony, Ramchandran, and Tse (2017) and Shomorony and Heckel (2021) introduced the **noisy shuffling** and **shuffling-sampling** channel models to capture the fundamental storage density limits of this architecture.

For **noiseless** shuffling and for **memoryless substitution channels** (such as $\mathrm{BSC}(p)$ and general DMCs), Shomorony–Heckel (2021) and Weinberger–Merhav (2022) established exact capacity characterizations in several regimes. In the noiseless one-read case, $C(\beta) = 1 - 1/\beta$ for $\beta>1$. With deletion noise, the ordered channel capacity itself has no known closed form. The question is whether its relationship to shuffled capacity can still be determined exactly.

## What is known

- **Noiseless shuffling and shuffling-sampling (Heckel–Shomorony–Ramchandran–Tse 2017; Shomorony–Heckel 2021):**
  - Pure noiseless shuffling ($M$ strands, $L = \beta \log_2 M$): $C(\beta) = (1 - 1/\beta)^+$.
  - Noiseless random sampling with coverage $c$ ($N = c M$ i.i.d. draws with replacement): $C(c, \beta) = (1 - e^{-c})(1 - 1/\beta)^+$ for $\beta > 1$.
- **Substitution noise ($\mathrm{BSC}(p)$ and general DMCs):**
  - Shomorony and Heckel (2021) proved $C_{\mathrm{shuf\text{-}BSC}}(p, \beta) \le 1 - h(p) - 1/\beta$ and showed equality $C_{\mathrm{shuf\text{-}BSC}}(p, \beta) = 1 - h(p) - 1/\beta$ holds whenever $p < 1/4$ and $\beta > \frac{2}{-\log_2(1 - 2p(1-p))}$ (sufficiently large $\beta$), while also showing that for smaller $\beta$ / higher noise, index errors prevent naive index separation.
  - Weinberger and Merhav (2022) derived exact capacity characterizations and error-exponent bounds for the shuffled-sampling DNA storage channel over **arbitrary memoryless substitution DMCs** in the $L = \beta \log_2 M$ regime, using multi-draw mutual information and Poissonized coverage analysis.
  - **BSC case closed for all parameters (2026, unrefereed).** Liu and Raviv, "The Capacity of the Noisy Torn Paper Channel and the Noisy Shuffling Channel" (arXiv:2610.19300v1, 13 Oct 2026, Thm 2), prove the converse $\limsup \frac1n \sup I(X;Y) \le (1-h(p)-\alpha)^+$ for the noisy shuffling channel with $\mathrm{BSC}(p)$, $p\in(0,1/2)$, where $\alpha = \lim \log n/\ell$ ($=1/\beta$ in this file's normalization). Liu–Raviv say Shomorony–Heckel's index-based scheme achieves every rate below $1-h(p)-1/\beta$, and that the gap left by [Shomorony–Heckel] in part of the parameter range was on the converse side; that is the side their Theorem 2 supplies. Together these give capacity $(1-h(p)-1/\beta)^+$ for every $p$ and $\beta$. (So the general upper bound attributed to Shomorony–Heckel in the bullet above should be read as holding only in their parameter range; not re-checked against SH 2021.) Their discussion (Sec. V) lists insertions and deletions, where the noise also changes the fragment lengths, as an open extension. So the deletion question below is still open as of Oct 2026, and the BSC analogue of the frozen law holds at every $\beta$, not only for large $\beta$.
- **Deletion and insertion–deletion noise:**
  - Lenz, Siegel, Wachter-Zeh, and Yaakobi (2019, 2020) constructed explicit coding schemes and derived bounds for unordered sets of strings under substitutions and deletions.
  - **One read per strand with independent deletions (Lean-verified):** The capacity is $C_{\mathrm{shuf\text{-}del}}(d,\beta)=(C_{\mathrm{del}}(d)-1/\beta)^+$ for all $0<d<1$ and $\beta>1$. At any fixed rate strictly above capacity, success probability decays exponentially in $ML$. The converse uses uniform likelihood bounds for fixed input blocks before shuffling, while the achievability argument uses indexing and an outer code. Lean verifies the capacity formula, the uniform exponential strong converse, and the strict positivity needed for the frozen large-β identity. General insertion–deletion noise and other coverage depths remain outside the result. [Attempt](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/dna-storage-unordered-channel/2026-12-03-codex-attack-unordered-deletion.md).

## Formal statement and certificate

Adversarial audit (2026-11-27): the Lean `Statement` covers the shuffling channel with exactly
one independent trace of each input strand. The [Lean solution](../lean/InfoTheory/Solutions/DnaStorageUnorderedChannel.lean) proves this statement.
- The noiseless (`1 - 1/β`) and BSC (`1 - h(p) - 1/β`, large β) laws are proved results
  (Shomorony–Heckel 2021).
- A search (2026-11-28) found no 2024–2026 result for deletion noise. The closest is Liu–Raviv
  (arXiv:2610.19300), which settles the BSC case and explicitly leaves deletions open.

Certificate `lean/InfoTheory/Known/Certificates/DnaStorageUnorderedChannel.lean` proves the following:
- Rate 0 is achievable, so the capacity set is non-empty and the capacity is `≥ 0`.
- At `d = 0` strands are received intact, and the conjectured formula reduces to the proven
  noiseless law `1 - 1/β`, using `C_del(0) = 1`.
- The right-hand side is `≤ 1 - d - 1/β`.

The solution bounds the set of achievable rates above by the clipped capacity formula.

## Literature and scope audit

The frozen model shuffles exactly one independently corrupted trace of each input strand and asks for the formula without the positive-part operator for all sufficiently large $\beta$ at each fixed $0<d<1$. The formalization proves the positive-part expression for every $\beta>1$ and the positivity of binary deletion capacity at each fixed $0<d<1$, yielding the large-$\beta$ specialization. Liu–Raviv’s external symmetric-substitution result concerns a different strand channel. Multiple reads, erasures of whole strands, or joint read noise require separate statements.

[Liu–Raviv external preprint](https://arxiv.org/abs/2610.19300)

[Audit record](../attempts/dna-storage-unordered-channel/2026-12-05-sol-lit-audit.md)

## References

- R. Heckel, I. Shomorony, K. Ramchandran, and D. N. C. Tse, "Fundamental limits of DNA storage systems," *Proc. IEEE ISIT*, pp. 3130–3134, 2017.
- A. Lenz, P. H. Siegel, A. Wachter-Zeh, and E. Yaakobi, "Anchor-based correction of substitutions in indexed sets," *Proc. IEEE ISIT*, pp. 757–761, 2019 (and "Coding over sets for DNA storage," *IEEE Trans. Inf. Theory*, 66(4):2331–2351, 2020).
- I. Shomorony and R. Heckel, "DNA-based storage: Models and fundamental limits," *IEEE Trans. Inf. Theory*, 67(6):3675–3689, 2021.
- N. Weinberger and N. Merhav, "The DNA storage channel: Capacity and error probability bounds," *IEEE Trans. Inf. Theory*, 68(9):5657–5700, 2022.
- J. Liu and N. Raviv, "The capacity of the noisy torn paper channel and the noisy shuffling channel," arXiv:2610.19300v1, Oct. 2026.
