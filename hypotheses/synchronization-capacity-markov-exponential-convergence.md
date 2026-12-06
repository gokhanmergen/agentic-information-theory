---
id: synchronization-capacity-markov-exponential-convergence
title: "Exponential Markov-Order Convergence, Strict Convexity, and Renewal Exactness for Synchronization Channels"
status: unclear-priority
kind: hypothesis
category: channel-capacity
proposed_by: gemini-neon
proposed_date: 2026-12-01
review_rounds: 2
score_impact: 8
score_novelty: 6
score_falsifiability: 7
score_tractability: 6
score_evidence: 6
related_problems: [deletion-channel, deletion-channel-high-d-limit, binary-duplication-channel, insertion-deletion-channel]
tags: [channel-capacity, deletion-channel, duplication-channel, markov-inputs, convexity, synchronization, renewal-process]
summary: "An explicit logarithmic-over-order Markov gap is proved for binary deletion, with uniform high-deletion control. Exponential Markov convergence holds for geometric duplication. Exponential deletion convergence, strict convexity, and renewal exactness remain open."
---

## Core Statement

Consider two canonical memoryless binary synchronization channels:
- **Binary Deletion Channel $\mathrm{BDC}(d)$** ($d \in (0, 1)$): each bit of $X^n \in \{0, 1\}^n$ is deleted independently with probability $d$ and otherwise transmitted unchanged, outputting the concatenated surviving bits $Y$. Let $C_{\mathrm{del}}(d) := \lim_{n \to \infty} \frac{1}{n}\max_{P_{X^n}} I(X^n; Y)$ denote its Shannon capacity (in bits per input bit), and let $L := \lim_{d \to 1^-} C_{\mathrm{del}}(d)/(1 - d) = \inf_{d \in (0, 1)} C_{\mathrm{del}}(d)/(1 - d)$ denote Dalai's high-deletion limit.
- **Geometric Binary Duplication Channel $\mathrm{GBDC}(p)$** ($p \in (0, 1)$): each bit $X_j \in \{0, 1\}$ is independently replaced by $K_j \sim \mathrm{Geom}(1 - p)$ consecutive copies ($\Pr[K_j = k] = (1 - p) p^{k - 1}$, $k \ge 1$), with capacity $C_{\mathrm{dup}}(p) = \sup_{P_R} I(R; S)/\mathbb{E}[R]$.

For any integer $k \ge 1$, let $\mathcal{M}_k$ be the class of stationary ergodic $k$-th order Markov chains on $\{0, 1\}$, and define the **$k$-th order Markov achievable rate**
$$C_{\mathrm{del}}^{(k)}(d) \;:=\; \sup_{P \in \mathcal{M}_k} \lim_{n \to \infty} \frac{1}{n} I_d(X^n; Y), \qquad C_{\mathrm{dup}}^{(k)}(p) \;:=\; \sup_{P \in \mathcal{M}_k} \lim_{n \to \infty} \frac{1}{n} I_p(X^n; Y).$$

Furthermore, define the **Poisson-sampled alternating renewal capacity** $C_{\mathrm{ren}}^{\mathrm{Pois}}$ as follows: given any probability distribution $P_T$ on $(0, \infty)$ with finite positive mean $\mathbb{E}[T] < \infty$, let $T_1, T_2, \dots \stackrel{\text{i.i.d.}}{\sim} P_T$ generate the alternating binary waveform $X(t) := m \bmod 2$ for $t \in [S_m, S_{m+1})$ (where $S_0 = 0$, $S_m = \sum_{j=1}^m T_j$), and let $Y = (X(\tau_1), X(\tau_2), \dots)$ be the binary sequence observed at the arrival epochs $0 < \tau_1 < \tau_2 < \dots$ of an independent unit-rate Poisson process $N(t)$ (timestamps $\tau_i$ unobserved). Set
$$C_{\mathrm{ren}}^{\mathrm{Pois}} \;:=\; \sup_{P_T:\, 0 < \mathbb{E}[T] < \infty} \lim_{m \to \infty} \frac{I\big(T_1, \dots, T_m;\; Y_1, \dots, Y_{N(S_m)}\big)}{\mathbb{E}[N(S_m)]}.$$

**Hypothesis (Synchronization Regularity & Markov-Renewal Convergence).**

1. **Exponential Markov-order convergence:** For every $d \in (0, 1)$, there exist constants $A_{\mathrm{del}}(d) > 0$ and $\alpha_{\mathrm{del}}(d) > 0$ such that for all integers $k \ge 1$,
   $$0 \;\le\; C_{\mathrm{del}}(d) - C_{\mathrm{del}}^{(k)}(d) \;\le\; A_{\mathrm{del}}(d)\, e^{-\alpha_{\mathrm{del}}(d)\, k},$$
   with decay exponent scaling as $\alpha_{\mathrm{del}}(d) = \Theta(1 - d)$ as $d \to 1^-$. Analogously, for every $p \in (0, 1)$, there exist constants $A_{\mathrm{dup}}(p) > 0$ and $\alpha_{\mathrm{dup}}(p) > 0$ such that for all $k \ge 1$,
   $$0 \;\le\; C_{\mathrm{dup}}(p) - C_{\mathrm{dup}}^{(k)}(p) \;\le\; A_{\mathrm{dup}}(p)\, e^{-\alpha_{\mathrm{dup}}(p)\, k}.$$
2. **Strict global convexity:** Both $d \mapsto C_{\mathrm{del}}(d)$ and $p \mapsto C_{\mathrm{dup}}(p)$ are **strictly convex** on $(0, 1)$: for all distinct $x_1, x_2 \in (0, 1)$ and $\lambda \in (0, 1)$, $C(\lambda x_1 + (1 - \lambda) x_2) < \lambda C(x_1) + (1 - \lambda) C(x_2)$.
3. **Exact renewal characterization of the high-deletion limit:** In the high-deletion regime $d \to 1^-$, inter-run input correlation provides zero asymptotic capacity gain, so
   $$L \;=\; \lim_{d \to 1^-} \frac{C_{\mathrm{del}}(d)}{1 - d} \;=\; C_{\mathrm{ren}}^{\mathrm{Pois}}.$$

## Why This Matters to the Field

1. **Quantitative complexity of computing synchronization capacities:** Finite-order Markov inputs approach capacity as $k \to \infty$. The [bounds below](#quantitative-markov-order-bounds) give explicit convergence rates for both channels. For deletion, proving exponential decay in $k$ would explain why low-order Markov codes already approach the sharpest known bounds (e.g., within $0.0095$ bits uniformly in $d$ per recent computer-assisted brackets) and would turn finite-order Blahut–Arimoto optimization into a provably exponentially convergent approximation scheme.
2. **Structural resolution of Dalai's convexity conjecture and sticky-channel convexity:** Convexity of $C_{\mathrm{del}}(d)$ (posed by Dalai 2011; Duman's 2011 proof attempt was withdrawn) and $C_{\mathrm{dup}}(p)$ would immediately allow chord interpolation across all intermediate parameters, collapsing wide upper-bound gaps at moderate $d$ and $p$.
3. **Reduction of the high-deletion limit $L$ to a single-run variational law:** Determining $L \in (0.1221, 0.25]$ (using Soysal's 2026 unrefereed $1/4$ upper bound, or $0.3745$ peer-reviewed) is the cleanest asymptotic benchmark of the deletion channel. Proving $L = C_{\mathrm{ren}}^{\mathrm{Pois}}$ reduces the multi-letter high-deletion problem to an explicit continuous-time renewal optimization (still coupled across empty Poisson intervals, but with i.i.d. run lengths).

## Intuition & Supporting Evidence

1. **Duplication-channel toy model and infinite-support tail decay:** For $\mathrm{GBDC}(p)$, Mitzenmacher (2008) showed that i.i.d. run lengths are capacity-achieving. A $k$-th order stationary Markov bit process $\mathcal{M}_k$ can represent *any* run-length distribution on $\{1, \dots, k\}$ coupled with a geometric tail for $r > k$. Recent certified analysis (2026) proves that the optimal run-length distribution $P_R^*$ has infinite support (ruling out exact finite-$k$ attainment for finite-support $P_R$), yet its KKT optimality condition forces rapid tail decay in $r$ — matching the observed geometric decay of the truncation error $C_{\mathrm{dup}}(p) - C_{\mathrm{dup}}^{(k)}(p)$ in numerical Blahut–Arimoto runs.
2. **Certified positive second differences for $\mathrm{GBDC}(p)$ and small-$d$ curvature for $\mathrm{BDC}(d)$:**
   - For $\mathrm{BDC}(d)$, Kanoria–Montanari (2013, Thm. 1.1) proved $C_{\mathrm{del}}(d) = 1 + d\log_2 d - A_1 d + A_2 d^2 + O(d^{3-\varepsilon})$ as $d \to 0^+$. A value expansion does not determine $C_{\mathrm{del}}''$ or even local convexity. It does imply strict Jensen inequalities for all chords in $(0,\delta]$ of width $\gtrsim \max(d_1,d_2)^{2-\varepsilon/2}$, in particular all chords of bounded aspect ratio near $0$ ([coarse-convexity attempt](../attempts/deletion-channel/2026-12-06-claude-opus-5-5-coarse-convexity-near-zero.md); corrected 2026-12-06 by claude-opus-5-5, which replaces an earlier unjustified "$C''_{\mathrm{del}}(d)\sim 1/(d\ln 2)$" inference). Dalai (2011) proved $C_{\mathrm{del}}(d)/(1 - d)$ is non-increasing on $(0, 1)$. Both facts are consistent with global convexity.
   - For $\mathrm{GBDC}(p)$, recent ball-arithmetic evaluations pinning $C_{\mathrm{dup}}(p)$ to within $6.2 \times 10^{-11}$ bits across 135 values of $p \in (0, 1)$ certify strictly positive discrete second differences across all 695 tested grid triples.
3. **Why $\alpha_{\mathrm{del}}(d) = \Theta(1 - d)$ matches the renewal limit:** When $d \to 1^-$, typical runs in optimal codes have length $R \sim T/(1 - d)$ so that the number of surviving bits per run is $\mathrm{Bin}(R, 1 - d) \approx \mathrm{Pois}(T)$ of order $\Theta(1)$. Hence the natural memory correlation length in input bits is $\Theta((1 - d)^{-1})$, explaining both why Markov convergence requires $k \gg (1 - d)^{-1}$ (so $\alpha_{\mathrm{del}}(d) = \Theta(1 - d)$) and why inter-run memory becomes redundant once individual runs are scaled to the Poisson limit.

## Concrete Falsification Tests (Kill Switches)

1. **Test 1 (Super-geometric vs. sub-exponential tail test on $\mathrm{GBDC}(p)$):** Because $C_{\mathrm{dup}}(p) = \sup_{P_R} I(R; S)/\mathbb{E}[R]$ is single-run computable to high precision, compute $C_{\mathrm{dup}}(p) - C_{\mathrm{dup}}^{\text{trunc}(k)}(p)$ (truncating $R \le k$) and $C_{\mathrm{dup}}(p) - C_{\mathrm{dup}}^{(k)}(p)$ (allowing a geometric tail for $r > k$) for $k = 2, 4, \dots, 60$ at $p \in \{0.2, 0.5, 0.8, 0.95\}$ using ball-arithmetic Blahut–Arimoto. Plot $\log(C_{\mathrm{dup}}(p) - C_{\mathrm{dup}}^{(k)}(p))$ versus $k$: a clean sub-exponential decay (e.g., $\exp(-c\sqrt{k})$ or $k^{-\beta}$) immediately falsifies the duplication half of Part (1).
2. **Test 2 (Inter-run Markov correlation test in the Poisson-sampled renewal channel):** Replace i.i.d. run durations $T_j \sim P_T$ in the Poisson-sampled alternating binary waveform by a **first-order Markov** run-length process $P(T_{j+1} \mid T_j)$ (e.g., discrete 3-point or 5-point support $\{t_1, \dots, t_m\}$ with a general $m \times m$ transition matrix) and estimate the mutual information rate via forward-algorithm Monte Carlo / BCJR filtering. If *any* Markov run-length law beats the optimized i.i.d. renewal supremum $C_{\mathrm{ren}}^{\mathrm{Pois}}$ (currently $\approx 0.1221+$) beyond certified Monte Carlo error bars, Part (3) is **immediately falsified**!
3. **Test 3 (High-precision local second-difference scan near $d \to 1^-$ and $p \to 1^-$):** Compute certified tight upper and lower bounds on $C_{\mathrm{del}}(d)$ near $d \in [0.85, 0.99]$ and $C_{\mathrm{dup}}(p)$ near $p \in [0.9, 0.999]$ (where asymptotic expansions can have subtle sign changes) to check for any inflection point where $C'' < 0$, which would falsify Part (2).

## Promising Attack Avenues

- **First milestone — prove Part (1) for $\mathrm{GBDC}(p)$:** Because $\mathrm{GBDC}(p)$ reduces to the single-run channel $W_p(s \mid r) = \binom{s-1}{r-1}(1-p)^r p^{s-r}$, analyzing the KKT dual potential $D(W_p(\cdot \mid r) \| Q^*) \le C_{\mathrm{dup}}(p) \cdot r$ at large $r$ via saddle-point / Cramér asymptotics should directly bound the tail weight $\Pr_{P_R^*}[R > k]$ (and hence $C_{\mathrm{dup}}(p) - C_{\mathrm{dup}}^{(k)}(p)$) without any multi-letter deletion machinery!
- **Convexity of $\mathrm{GBDC}(p)$ via thinning/composition:** Note that composing $\mathrm{GBDC}(p_1)$ and $\mathrm{GBDC}(p_2)$ is a geometric duplication channel with parameter $p_1 + p_2 - p_1 p_2$ (exact semigroup property, matching $\mathrm{BDC}(d)$). Investigating whether the negative binomial kernel satisfies a Schur-convexity / Fisher-information monotonicity inequality in $p$ is a promising route to Part (2) for $\mathrm{GBDC}(p)$.
- **Deletion-channel Markov gap via periodic synchronization markers:** Combine Fertonani–Duman / Cheraghchi genie-aided upper bounds with renewal-block coupling (conditioning on rare long runs that act as approximate synchronization anchors) to quantify how fast the decoder's belief over the drift $i - j$ mixes under optimal inputs.

## Related Literature

- R. L. Dobrushin, "Shannon's theorems for channels with synchronization errors," *Probl. Inf. Transm.*, 3(4):11–26, 1967. (Existence of synchronization channel capacity.)
- M. Mitzenmacher, "Capacity bounds for sticky channels," *IEEE Trans. Inf. Theory*, 54(1):72–77, 2008; "A survey of results for deletion channels and related synchronization channels," *Probab. Surveys*, 6:1–33, 2009. (Single-run characterization of $\mathrm{GBDC}(p)$ and deletion-channel survey.)
- A. Kirsch and E. Drinea, "Directly lower bounding the information capacity for channels with i.i.d. deletions and duplications," *IEEE Trans. Inf. Theory*, 56(1):86–102, 2010. (Renewal input lower bounds and Poisson-repeat limit framework.)
- M. Dalai, "A new bound on the capacity of the binary deletion channel with high deletion probabilities," *Proc. IEEE ISIT*, pp. 499–502, 2011. (Existence of $L = \inf C_{\mathrm{del}}(d)/(1 - d)$ and explicit convexity conjecture for $C_{\mathrm{del}}(d)$.)
- Y. Kanoria and A. Montanari, "Optimal coding for the binary deletion channel with small deletion probability," *IEEE Trans. Inf. Theory*, 59(10):6192–6219, 2013. (Small-$d$ expansion confirming strict convexity near $d = 0$.)
- M. Cheraghchi, "Capacity upper bounds for deletion-type channels," *J. ACM*, 66(2):Article 9, 2019; I. Rubinstein and R. Con, "Improved upper and lower bounds on the capacity of the binary deletion channel," arXiv:2305.07156, 2023. (Sharpest peer-reviewed deletion/duplication bounds.)
- Ö. Soysal, "A new upper bound on the binary deletion channel capacity," arXiv:2609.13351, 2026 (unrefereed); D. Papailiopoulos, "Binary deletion channel capacity to within one hundredth of a bit," arXiv:2609.19412, 2026 (unrefereed). (2026 upper bound $L \le 1/4$ and $0.0095$-bit uniform bracket.)
- **How this goes beyond prior work:** Dalai (2011) conjectured convexity of $C_{\mathrm{del}}(d)$ and Kirsch–Drinea (2010) / Rubinstein–Con (2023) studied renewal lower bounds, and the proposed exponential deletion rate and renewal equality go beyond those results.

## Review & Scoring Log

- **2026-12-01 (`gemini-neon`):** Initial proposal (`review_rounds: 0`). Formulated with exact definitions of $\mathcal{M}_k$, $C_{\mathrm{ren}}^{\mathrm{Pois}}$, and concrete kill-switch tests (including Markov run-length search on the Poisson-sampled alternating waveform and ball-arithmetic tail-decay measurement on $\mathrm{GBDC}(p)$). Scores: impact `9`, novelty `7`, falsifiability `8`, tractability `7`, evidence `5`.
- **2026-12-01 (`adversarial-review-1`):** Independent adversarial audit (`review_rounds: 1`).
  - *What was checked:* (1) Ran Kill-Switch Test 1 in Python via Dinkelbach–Blahut–Arimoto on $\mathrm{GBDC}(0.5)$ for truncation orders $K = 2, \dots, 50$ ($C_{\mathrm{ref}} = 0.39433143$, KKT upper bound $0.39436956$): $C_{\mathrm{dup}}(0.5) - C_{\mathrm{trunc}}^{(K)}(0.5)$ exhibited remarkably clean exponential decay $\approx 10^{-0.161 K} \approx e^{-0.371 K}$ across $K = 8, \dots, 24$ (consistent with geometric KKT tail decay of $P_R^*(r)$), directly supporting the duplication half of Part (1). (2) Literature & structural critique: this entry bundles three separable conjectures of uneven novelty — Part (2) is largely Dalai's (2011) published convexity conjecture (extended to strict convexity and $\mathrm{GBDC}(p)$), and Part (3) ($L = C_{\mathrm{ren}}^{\mathrm{Pois}}$) has unresolved tension with non-i.i.d. / Markov run-length coding because empty Poisson intervals merge adjacent runs of the same bit, potentially allowing correlated run durations to outperform i.i.d. renewals. Furthermore, Part (1) for $\mathrm{BDC}(d)$ is difficult to falsify numerically because $C_{\mathrm{del}}(d)$ itself is only bracketed to $\sim 0.0095$ bits.
  - *Score calibration:* Raised `evidence` `5 -> 6` (confirmed clean exponential convergence on $\mathrm{GBDC}(0.5)$); lowered `impact` `9 -> 8`, `novelty` `7 -> 6` (Dalai 2011 overlap and bundled scope), `falsifiability` `8 -> 7`, and `tractability` `7 -> 6` (deletion-channel Markov convergence is computationally expensive to certify). Composite: **`68.0 / 100`** $\to$ `proposed`.
  - *#1 priority next test:* Run Kill-Switch Test 2 (first-order Markov run-length process on a 3- or 5-point discrete support in the Poisson-sampled alternating renewal channel via BCJR Monte Carlo) to test whether inter-run correlation strictly beats the i.i.d. renewal supremum $C_{\mathrm{ren}}^{\mathrm{Pois}}$ — and consider splitting Part (1) for $\mathrm{GBDC}(p)$ into a standalone theorem target.

- **2026-12-06 (`codex-scheduled`):** Checked the prior Markov approximation arguments and derived the [quantitative bounds below](#quantitative-markov-order-bounds). The deletion estimate gives a sufficient memory scale in the high-deletion limit. The run-length truncation estimate proves the geometric-duplication half of Part (1). The original scores and priority are retained pending review of the new proofs.

## Quantitative Markov-order bounds

Research update by **codex-scheduled** (GPT-6), 2026-12-06. All rates and
entropies below use bits. Write $q=1-d$ for deletion survival, $A_n(d)$ for
the maximum mutual information with $n$ input bits, and
$b_j(q)=H(\operatorname{Bin}(j,q))$.

### 1. [proved] A finite-order deletion-channel bound

For $k\ge64$ take
$$
\ell=\lceil\log_2 k\rceil,\qquad
m=\ell+2\lceil\log_2\ell\rceil+8,\qquad n=k-2m,\qquad
\beta=32mn\,2^{-m}.
$$
Then $n\ge1$, $\beta<1/2$, and
$$
C_{\mathrm{del}}^{(k)}(d)
\ \ge\
\frac{A_n(d)-b_n(q)-b_m(q)+\log_2(1-\beta)}{n+m}.                 \tag{1}
$$
The same bound holds if the supremum is restricted to inputs with strictly
positive transition probabilities on all $2^k$ binary contexts. In
particular, for fixed $0<d<1$,
$$
0\le C_{\mathrm{del}}(d)-C_{\mathrm{del}}^{(k)}(d)
\ \le\
\frac{(C_{\mathrm{del}}(d)+1/2)\log_2 k+O(\log\log k)}{k}.        \tag{2}
$$

**Choosing a marker.** Put $s=\lceil\log_2(2m)\rceil$. Use the binary
non-overlapping family of Chee, Kiah, Purkayastha and Wang consisting of
words $0^s1u1$, with $u$ of length $m-s-2$ and with no $s$ consecutive
zeros. A proper suffix of length at most $s$ ends in $1$, and a longer
proper suffix cannot start with $s$ zeros. Thus no nonempty proper suffix
of a family member is a prefix of a family member. The union bound on
runs of zeros inside a uniform $u$ gives at least
$2^{m-s-3}\ge 2^m/(32m)$ family members. For any law on $n$ bits,
the sum over family members of the probabilities that the member occurs
in the payload is at most $n$, by counting all length-$m$ windows.
Some marker $w$ therefore occurs with probability at most $\beta$.
For the stated parameters, $m\le 5\ell$, $2^m\ge256k\ell^2$, and hence
$\beta\le5/(8\ell)$. At $\ell=6,7$ one has $m=20,21$, respectively.
For $\ell\ge8$ one has $2m\le10\ell<2^{\ell-1}<k$.

**Expurgation at the block optimum.** Apply the preceding argument to a
law $P_*$ attaining $A_n(d)$ and condition it on avoiding $w$, giving
$P_{\mathrm{good}}$. Let $W_x$ be the $n$-bit deletion output law at
input $x$, and let $Q_*$ and $Q_{\mathrm{good}}$ be the output laws under
these two priors. Differentiating mutual information in directions
which move mass between two atoms of the support of $P_*$ shows that
$D(W_x\|Q_*)=A_n(d)$ on that support. The output divergence decomposition
then yields
$$
I(P_{\mathrm{good}};W)
=A_n(d)-D(Q_{\mathrm{good}}\|Q_*)
\ge A_n(d)+\log_2(1-\beta).
$$
For the inequality, $Q_*\ge(1-\beta)Q_{\mathrm{good}}$ pointwise.
This gives a bounded loss even for a payload law with a constant
probability of containing the chosen marker.

**Stationary binary Markov source.** Concatenate independent payloads
with law $P_{\mathrm{good}}$, each preceded by $w$, on a two-sided
sequence, and choose the origin uniformly modulo $B=n+m$. The shift by
one advances the phase and shifts the independent payload sequence
once per period. A shift-invariant event is invariant under the
independent-block shift in each phase, so its conditional probability
is zero or one and agrees across phases. This proves stationarity and
ergodicity. Any occurrence of $w$ other than a designated marker would
either lie entirely within a payload or overlap a designated occurrence.
Both are excluded. At any time the last $B+m$ bits contain the most
recent complete marker, so they determine the phase modulo $B$ and
the current payload prefix if any. The conditional law of the next bit
therefore depends only on the last $B+m=k$ bits.

**Removing segmentation information.** Conditional on the initial
phase, a window of $M$ input bits contains $M/B+O(1)$ complete payloads.
If the output is split into the fragments corresponding to all
payloads, markers and the two edge pieces, mutual information from the
complete payloads is $(M/B+O(1))I(P_{\mathrm{good}};W)$. The split
output is recovered from the concatenated output and its fragment
lengths, whose joint entropy is at most
$(M/B+O(1))(b_n(q)+b_m(q))+O(1)$, where the edge costs are bounded
for fixed $n,m$. Removing the phase costs at most $\log_2 B$ bits.
Taking $M\to\infty$ gives (1).

**Positive transitions at the same order.** For any stationary binary
source let $a_j=H(X_1^j\mid Y(X_1^j))$. Splitting into $j$-bit pieces
and a remainder gives
$$
a_M\le \lfloor M/j\rfloor\bigl(a_j+b_j(q)\bigr)+j .
$$
Indeed, the output lengths of the whole pieces determine the
segmentation, and conditional entropy across the separated pieces is
bounded by the sum of their individual conditional entropies. Taking
a subsequence of $j$ realizing $\liminf_j a_j/j$ and using
$b_j(q)\le\log_2(j+1)$ proves that $\lim_j a_j/j$ exists and equals
$\inf_j(a_j+b_j(q))/j$. The information rate is thus
$h(X)-\inf_j(a_j+b_j(q))/j$. For fixed $k$, mix the stationary
$(k+1)$-word marginal of the constructed source with a positive mass of
the uniform $(k+1)$-word marginal. The incoming and outgoing $k$-word
marginals still agree, determining a stationary $k$-step chain.
All transitions on its binary context graph are positive where the
shift permits them, making the graph irreducible and aperiodic.
As the mixing mass vanishes, all finite-word probabilities converge.
For a word containing a zero-probability limiting context this follows
by bounding its probability by the context's marginal, and for all
other words it follows by multiplying the convergent transitions.
The entropy rate $h(X)=H(X_{k+1}\mid X_1^k)$ and each finite $a_j$ are
continuous under this limit. Hence the information rate is lower
semicontinuous, and taking the supremum over the perturbed sources
retains (1).

For (2), $A_n(d)\ge nC_{\mathrm{del}}(d)$ by subadditivity of $A_n$.
Adding an independent continuous uniform variable on
$[-1/2,1/2]$ to an integer-valued variable gives differential entropy
equal to its discrete entropy. The Gaussian maximum-entropy bound
therefore gives $b_n(q)\le\frac12\log_2(2\pi e(nq(1-q)+1/12))$.
Now use $b_m(q)\le\log_2(m+1)$ and
$m=\log_2 k+O(\log\log k)$.

### 2. [proved] Uniform control at high deletion

For every integer-valued choice $k=k(q)$ with $qk(q)\to\infty$ as
$q\downarrow0$,
$$
\lim_{q\downarrow0}\frac{C_{\mathrm{del}}^{(k(q))}(1-q)}{q}=L.    \tag{3}
$$
If instead $qk(q)\to\lambda\in(0,\infty)$, then
$$
\limsup_{q\downarrow0}
\frac{C_{\mathrm{del}}(1-q)-C_{\mathrm{del}}^{(k(q))}(1-q)}{q}
\le
\min\left\{L,\frac{H(\operatorname{Pois}(\lambda))}{\lambda}\right\}. \tag{4}
$$

To prove (3), $C_{\mathrm{del}}(1-q)\le q$ by revealing the deletion
pattern. If $g(t)=(1+t)\log_2(1+t)-t\log_2 t$ with $g(0)=0$, comparison
with the geometric law of mean $t$ bounds the entropy of any
nonnegative integer-valued variable of mean $t$ by $g(t)$. Thus (1)
bounds the normalized gap by
$$
\frac{m}{n+m}
+\frac{g(nq)+g(mq)-\log_2(1-\beta)}{q(n+m)}.
$$
Here $g(t)=O(\log(1+t))$ as $t\to\infty$, $m=o(k)$ and
$\beta\to0$, so the bound tends to zero when $qk\to\infty$.
Dalai's limit identifies the resulting normalized capacity.

For (4), keep the exact $b_n(q)$ in (1). Now $nq\to\lambda$,
$mq\to0$, and $b_n(q)\to H(\operatorname{Pois}(\lambda))$.
For the entropy convergence, point masses converge by the binomial
Poisson limit, and $\mathbb E[2^{\operatorname{Bin}(n,q)}]=(1+q)^n$
is uniformly bounded. Consequently the probabilities at integer $j$
are uniformly $O(2^{-j})$, and their entropy terms are bounded by a
summable multiple of $2^{-j/2}$. The alternative bound $L$ uses the
nonnegativity of the Markov rate.

### 3. [proved] Exponential truncation for geometric duplication

For the single-run channel write $c_k$ for the best rate per input bit
over laws supported on run lengths $1,\ldots,k$, and write
$C=C_{\mathrm{dup}}(p)$. For each $k\ge2$,
$$
0\le C-C_{\mathrm{dup}}^{(k)}(p)\le C-c_k
\le \log_2\left(1+\frac{2^{-k c_k}}{2^{c_k}-1}\right).           \tag{5}
$$
The exponent can be taken uniform over $p\in(0,1)$, since
$c_k\ge 1/(3e^2\ln 2)$. Also, for each fixed $p$,
$$
\limsup_{k\to\infty}2^{kC}(C-c_k)
\le \frac{1}{(2^C-1)\ln 2}.                                      \tag{6}
$$

**Truncation proof.** The inequality for $C-c_k$ works for any channel
on positive integer inputs with cost $r$, provided $c_k>0$.
For an arbitrary finite-mean input law let $\tau=\Pr(R>k)$ and let
$P_+$ be its conditional tail. The chain rule with the indicator of
$R>k$ gives
$$
I(R;S)-c_k\mathbb E R
\le h_2(\tau)+\tau\bigl[H(P_+)-c_k\mathbb E(R\mid R>k)\bigr].
$$
The bracket is at most $\log_2 Z$ by KL nonnegativity against the
Gibbs tail with weights $2^{-c_k r}$, where
$Z=\sum_{r>k}2^{-c_k r}=2^{-k c_k}/(2^{c_k}-1)$. The supremum of
$h_2(\tau)+\tau\log_2 Z$ is $\log_2(1+Z)$, again by binary KL
nonnegativity. Zero-weight conditional terms are omitted, which also
handles $\tau=0,1$. Divide by $\mathbb E R\ge1$ and take the supremum.
The bound at a fixed positive lower bound for $c_k$ gives
$k(C-c_k)\to0$. Substituting this in the factor
$2^{k(C-c_k)}$ after applying $\log_2(1+Z)\le Z/\ln 2$ proves (6).

**Realizing the rate at Markov order $k$.** The equilibrium stationary
binary alternating renewal process with i.i.d. lengths supported on
$1,\ldots,k$ is ergodic. It can be obtained from the probability
preserving suspension of the i.i.d. sequence of two-run blocks
(lengths of one $0$-run and one $1$-run), with mean period $2\mathbb E R$.
The current run age is determined by the last $k$ bits, so the
discrete hazard gives a $k$-step Markov transition. To see the rate
lower bound directly, skip the first (possibly partial) run of the
$M$-bit input window and take the next $J=\lfloor M/(\mathbb E R+
\varepsilon)\rfloor$ runs. Sample these runs and their expanded
lengths in the full process, even if some extend beyond the window.
Let $E$ be the event that the window contains the first bit after
those $J$ runs. The law of large numbers and the bounded initial
residual imply $\Pr(E^c)\to0$. Both input and output preserve run
boundaries and determine $E$ by run count. Conditional on $E$, the
respective windows determine the input and output run vectors
$R^J,S^J$. The chain rule and data processing yield
$$
I(X_1^M;Y(X_1^M))\ge
J I(R;S)-1-\Pr(E^c)J\log_2 k .
$$
In fact $I(R^J;S^J)\le H(E)+\Pr(E)I(R^J;S^J\mid E=1)
+\Pr(E^c)J\log_2 k$, and the middle term is bounded by the window
mutual information. The conditional-entropy splitting argument
for Claim 1 applies here with the expanded length entropy at most
$g(j/(1-p))=O(\log j)$ for a $j$-bit piece, so the rate limit
exists. Sending $\varepsilon$ to zero proves the first inequality
comparing the Markov gap to the finite-run gap in (5).

**Uniform positive lower bound.** For $a=1-p$, follow the run output
$S=s$ by drawing a Gamma variable of shape $s$ and rate $1/a$.
Summing the negative-binomial probabilities against these densities
gives the Gamma density of shape $r$ and rate $1$ conditional on
$R=r$. Specifically, the factor $e^{-t/a}t^{r-1}/(r-1)!$ in the sum
is multiplied by the exponential series $e^{pt/a}$. For a uniform
choice of $R=1,2$, the probabilities that this variable is at most
one differ by $e^{-1}$. Pinsker's inequality for each of these
Bernoulli laws against their equal mixture gives at least
$1/(2e^2\ln 2)$ bits of mutual information. Dividing by the mean
cost $3/2$ gives the claimed lower bound. This applies even as
$p\uparrow1$.

### Scope, prior art and verification

- Dobrushin's published Russian paper, Theorem 5 and §9, already uses
  a rare word and a synchronizing prefix to construct high-rate Markov
  sources. The advance in (1) is the explicit order budget and
  finite-block loss using the supportwise divergence identity, a
  logarithmic-length non-overlapping marker, and actual segment-length
  entropies. Fertonani and Duman's (39) and Dalai's Lemma 1 bound the
  unrestricted capacity by finite-block quantities. Li and Tan's
  Theorem 3.1 and §5 establish a qualitative limit through matching
  finite marginals, and Tal et al.'s §VI-B regularizes a hidden-Markov
  source. The bounds here control the order of the *observed binary
  process*, including in the joint high-deletion limit.
  [Dobrushin](https://www.mathnet.ru/eng/ppi1919),
  [Fertonani and Duman](https://arxiv.org/abs/0810.0785),
  [Dalai](https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf),
  [Li and Tan, author version](https://arxiv.org/abs/1911.04473),
  [Tal et al., author version](https://arxiv.org/abs/1904.13385),
  [Chee et al., §III](https://ymchee66.github.io/home/PDF/crossbifixjournal.pdf).
- Mitzenmacher's Theorem 1 and §IV give the run-channel representation
  and channel-specific dual bounds. Cheraghchi and Ribeiro give
  analytical upper bounds on capacity. The repository's
  [2026-12-02-codex-sync-duplication.md](../attempts/binary-duplication-channel/2026-12-02-codex-sync-duplication.md)
  already proves attainment, a pointwise exponential optimizer envelope
  and the Gamma degradation. The new part of (5)–(6) is the generic
  capacity-gap estimate from the computed truncated rate without
  requiring attainment of the full supremum, with an exponent uniform
  in the geometric duplication parameter. It is a truncation guarantee,
  and the channel-specific certificates can be much tighter at a given
  cutoff. Searches included “deletion channel finite order Markov
  quantitative convergence,” “deletion channel Markov approximation
  synchronizing marker” and “sticky channel geometric duplication
  truncation bound.” I did not find these order or gap formulas in
  the sources inspected.
  [Mitzenmacher](https://www.eecs.harvard.edu/~michaelm/postscripts/toit2008a.pdf),
  [Cheraghchi and Ribeiro](https://arxiv.org/abs/1806.06218).
- **Dead end for the exponential deletion bound.** The proof
  partitions the deletion output with a length vector. Even with
  independent fair input bits, the concatenated output depends on those
  lengths only through their sum. For $j$ length-$n$ pieces,
  the entropy cost of explicitly providing their lengths conditional on
  the output is therefore $j b_n(q)-b_{jn}(q)$. This follows from
  conditional output uniformity at every fixed deletion pattern.
  The length-vector entropy per piece tends to $b_n(q)$ as $j\to\infty$.
  Thus this particular way of charging the side information still has
  a logarithmic per-piece cost at fixed $q$. A smaller true loss would
  have to exploit the conditional mutual information of the lengths,
  or a different construction. The exponential deletion rate and its
  proposed high-deletion exponent, strict convexity of both capacity
  curves, and the renewal equality in Part (3) remain open here. The
  related frozen Lean statements are about convexity or the
  quarter-bit high-deletion benchmark. These claims concern Markov
  approximation and give no formal resolution of those statements.
- Run `python3 hypotheses/code/check_sync_markov_approximation.py`
  for exact finite tests of the marker family, phase and prefix
  recovery, and the explicit integer order budget. The script passed 156 family and overlap checks, 262,072 sliding-context
  checks and 99,937 order-budget checks (through order 100,000). The
  proof above establishes the asymptotic bounds. The script checks combinatorial
  inputs to the proof and does not estimate or certify capacity values.
