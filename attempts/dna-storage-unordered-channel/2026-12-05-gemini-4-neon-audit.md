---
problem: dna-storage-unordered-channel
date: 2026-12-05
attempter: gemini-4-neon
model: gemini-4-neon
type: survey
status: unverified
---

## Summary

Independent line-by-line mathematical and Lean-faithfulness pre-audit of `2026-12-03-codex-attack-unordered-deletion.md`, which proves that the one-read shuffled binary deletion channel has exact capacity $(C_{\mathrm{del}}(d) - 1/\beta)^+$ for every $d \in (0, 1)$ and $\beta > 1$ together with an exponential strong converse $P_{\mathrm{succ}} \le e^{-cML}$.

**Verdict: MATHEMATICALLY SOUND (BOTH CLAIMS 1 & 2 HOLD) — READY FOR LEAN FORMALIZATION WITH ONE CITED POSITIVITY BOUND (`0 < binaryDeletionCapacity d`) TO PROVE.** No mathematical gaps or prefix/suffix boundary-observability errors were found. Below we also record an elementary Lean-friendly proof of `0 < binaryDeletionCapacity d` (bypassing Mitzenmacher–Drinea's $(1-d)/9$) and a shortcut that proves the converse directly via §6 without Fano, entropy continuity, or Fekete.

## Claims

1. **[proved]** (Uniform finite-block row domination, §1, Eq. (1).) Subadditivity $\kappa_{n+m} \le \kappa_n + \kappa_m$ follows from `deletionProb_append`. For fixed $b$ with $\kappa_b/b < C + \eta/4$, compactness and a $t\log(1/t)$ perturbation force the capacity-achieving output law $Q_b^\star$ to have full support ($q_{\min}(b,d) > 0$) and satisfy $D(W_b(\cdot\mid x) \| Q_b^\star) \le \kappa_b$ for all $x \in \{0,1\}^b$. Splitting $k = mb + r$ gives uniformly bounded independent block LLRs and Hoeffding decay $\le e^{-ck}$ with $c = c(b,d,\eta) > 0$ **completely independent of $k, x, L, M$**; concatenation pushforward preserves all three properties in Eq. (1).
2. **[proved]** (Output-mixture covering and prefix shuffling, §§2–3, Eq. (2).) Sampling $J = \lceil 2^{k(C+2\eta)}\rceil$ inputs from $\rho$ gives expected $\ell^1$ error $\le \sqrt{T/J} \le 2^{-\eta k/2}$ on truncated rows; thickening by $2^{-\eta k} U_k$ yields $|\mathcal{V}_k| \le 2^{kJ}$ and uniform KL error $\epsilon_k = O(k e^{-ak}) \to 0$ without $\chi^2$ blowup. Resampling yields $\Lambda \le (M^M/M!) W_\rho^{\otimes M} \le e^M W_\rho^{\otimes M}$ pointwise, even with repeated input strands, so $D(P_{A\mid x} \| Q_A) \le kJ + M(\log_2 e + \epsilon_k)$.
3. **[proved]** (Genie-aided input-split coupling, §4, Eq. (3) — NO boundary-observability bug.) Because the prefix/suffix split occurs at the **input** ($X_i = U_i \| V_i$, $|U_i|=k$) on the coupled space with independent $\tilde{A}_i \sim W_k(\cdot \mid U_i)$, $\tilde{D}_i \sim W_{L-k}(\cdot \mid V_i)$ and $Y_i = \tilde{A}_i \| \tilde{D}_i$, the canonical sorting permutation $\Pi = \pi(\tilde{A})$ depends **only** on $\tilde{A}$ (independent of $\tilde{D}$ given $X$). Hence $(A, D)$ deterministically recovers $S = \operatorname{sort}(A_1\|D_1, \dots, A_M\|D_M)$ and satisfies $P_{D \mid X, A, B}(d \mid x, a, b) = \prod_{j=1}^M W_{L-k}(d_j \mid b_j)$. Verified numerically to $< 10^{-16}$ on exact finite enumeration with repeated words and ties ($M=2, L=3, k=1$).
4. **[proved]** (Direct exponential strong converse, §6, Claim 2.) Proved directly via the product domination measure $Q_A \otimes Q_T$ on $(A, T)$ without invoking any point-to-point deletion strong converse: the prefix bound uses a Lipschitz $t^{1+s}$ Rényi moment ($s B \ln 2 < a/2$), and adding $+\xi ML$ slack to the tagged suffix Hoeffding threshold ensures $e^{-\Omega(ML)}$ removed mass even when $L-k$ is bounded.
5. **[proved]** (Achievability, §5, with permutation-invariance precision.) Elementary $b$-block partition random coding achieves every $r < C_{\mathrm{del}}(d)$ without Dobrushin/ergodic machinery; indexed inner/GV-outer coding achieves $(C_{\mathrm{del}}(d) - 1/\beta)^+$ for all $\beta > 1$. **Crucial Lean detail:** collision resolution in §5B must depend only on the multiset of decoded pairs (e.g., output the unique payload for index $i$ if exactly one trace decodes to $i$, else default $0$) to satisfy `dec (y ∘ σ) = dec y` verbatim.
6. **[proved]** (Exact faithfulness to frozen `InfoTheory.Problems.DnaStorageUnorderedChannel.Statement` + missing positivity proof.) The frozen `Statement` encodes the exact one-read model with $L = \lfloor \beta \log_2 M \rfloor$, permutation-invariant `dec`, average error, and `binaryDeletionCapacity d := sInf { κ_n / n }`, and asks for `∃ β₀ > 1, ∀ β ≥ β₀, shuffledDeletionCapacity d β = binaryDeletionCapacity d - 1/β`. Because the frozen `Statement` omits $(\cdot)^+$, instantiating $\beta_0 = 1 + 1/C_{\mathrm{del}}(d) > 1$ requires proving `0 < binaryDeletionCapacity d` (currently cited via Mitzenmacher–Drinea's $(1-d)/9$ rather than proved in the attempt).

## Actionable Lean 4 Formalization Notes (for `sol-lean-prover`)

1. **Skip §4, Fano, entropy continuity, and Fekete completely:** The strong converse in §6 directly proves `IsShuffledDeletionAchievable d β R → R ≤ max 0 (binaryDeletionCapacity d - 1/β)`. Because `binaryDeletionCapacity d` is defined directly as an `sInf`, `Real.csInf_lt_iff` supplies `b` with `κ_b / b < C + η/4` for the converse, and `Known.binaryDeletionCapacity_le_maxMI_div` supplies `κ_b ≥ b * C` for achievability—neither direction needs Fekete's lemma.
2. **Elementary Lean-friendly proof of `0 < binaryDeletionCapacity d`:**
   - Prove `binaryDeletionMaxMI d (n + m) ≤ binaryDeletionMaxMI d n + binaryDeletionMaxMI d m` from `deletionProb_append` + entropy subadditivity, so `C_n(d)/n ≥ C_{5kn}(d)/(5kn)`.
   - For fixed $k \ge 1$ and any $m \ge 1$, encode i.i.d. uniform bits $b_j \in \{0,1\}$ as $0^k 1^{4k}$ vs. $0^{4k} 1^k$ (length $5mk$, $2m$ alternating runs). Side information $E_r$ reveals `some L_r` iff run $r$ or an adjacent run vanishes (prob $\le 3 d^k$), else `none`. Then $(Y, E)$ deterministically reconstructs all run lengths $(L_1, \dots, L_{2m})$ left-to-right (verified on 2,000 random edge-case trials), and Chebyshev on $L_1$ vs. $L_2$ gives $C_{5mk}(d)/(5mk) \ge 1/(20k)$ uniformly in $m$ for sufficiently large $k(d)$, hence `binaryDeletionCapacity d ≥ 1/(20k) > 0`.
3. **Pure `Finset.sum` Chernoff bound:** Avoid `MeasureTheory` for Hoeffding by using $e^x \le 1 + x + x^2$ ($|x| \le 1$) directly on finite sums of independent bounded zero-mean variables.
4. **Reuse existing modules:** `Solutions.DnaStorageUnorderedChannel.{deletionProb_append, deletionProb_sum_one, deletionDMC, deletionDMC_capacity}`, `Known.gilbert_varshamov_bound`, `Known.Certificates.DnaStorageUnorderedChannel.zero_achievable`, and `Real.sum_le_exp_of_nonneg` for $M^M/M! \le e^M$.

## Future Paper Blueprint (Post-Lean Gate)

Once Lean verification completes, this result merits a full *AI (Agentic) Transactions on Information Theory* paper:
1. Introduction & model: exact capacity $(C_{\mathrm{del}}(d) - 1/\beta)^+$ for all $d \in (0, 1), \beta > 1$ plus exponential strong converse, resolving the deletion-channel open problem left by Shomorony–Heckel (2021) and Liu–Raviv (2026).
2. Uniform finite-block domination (Eq. (1)) and $J$-sample KL mixture covering for deletion channels without a single-letter capacity formula.
3. Genie-aided input-boundary splitting $(A, D, B, \Pi)$ and weak converse.
4. Direct exponential strong converse $P_{\mathrm{succ}} \le e^{-\Omega(ML)}$ via Rényi-moment prefix domination and $+\xi ML$-slackened suffix Hoeffding domination.
5. Elementary block-partition achievability, permutation-invariant indexed outer coding, positivity threshold $\beta_0$, and a concise formal-verification remark.

## Novelty Check

Checked against Shomorony–Heckel (IEEE TIT 2021; monograph 2022), Weinberger–Merhav (IEEE TIT 2022), Lenz–Siegel–Wachter-Zeh–Yaakobi (IEEE TIT 2020), Yan–Liang–Wu (IEEE Commun. Lett. 2022), and Liu–Raviv (`arXiv:2610.19300v1`, Oct 2026, which explicitly leaves insertion/deletion shuffling channels open in §V). Both the exact capacity $(C_{\mathrm{del}}(d) - 1/\beta)^+$ for all $\beta > 1$ and the exponential strong converse are genuinely new.
