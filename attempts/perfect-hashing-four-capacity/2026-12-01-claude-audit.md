---
problem: perfect-hashing-four-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict: verified for the formal statement and for Theorem 1. Novelty is likely, but an expert in the area should confirm it.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

What we audited: `2026-12-01-gemini-4-neon-bounds-and-constructions.md` and
`lean/InfoTheory/Solutions/PerfectHashingFourCapacity.lean`.

- **Lean.** The proof passes the trusted verifier. We found no escape hatches.
- **Statement.** The frozen statement faithfully encodes `limsup (1/n) log₂ M(n) < 6/19`. The set
  the `sInf` ranges over is nonempty and bounded below, so the value is not a junk default.
- **Theorem 1.** We re-derived the informal proof of
  $R_4 \le \frac{9\log_2 3}{8(3\log_2 3+1)} \approx 0.309838$ by hand, and found no gap.
  Every algebraic identity was rechecked with sympy.
- **Not Lean-checked.**
  - The Lean file proves only the weaker bound $R_4 \le 314/1000$. It does **not** prove 0.309838 or 0.309011.
  - The 0.309011 bound (Theorem 2) also depends on Aaltonen's $q$-ary MRRW1 bound, which is
    external, and on an interval-arithmetic script. Several of Claims 4–6 are mislabeled; see below.

## Lean check

```
$ <scratchpad>/leanlock.sh python3 scripts/verify_proof.py --verify perfect-hashing-four-capacity
VERIFIED perfect-hashing-four-capacity: OK proof of InfoTheory.Problems.PerfectHashingFourCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
EXIT 0
$ python3 scripts/verify_proof.py --check-lock
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
```

**Escape grep.** We searched the solution for `sorry`, `axiom`, `native_decide`,
`implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`, `macro`, `elab`, `syntax`,
`ofReduceBool` and `Lean.`. There were no hits apart from one kernel `decide` (line 279, a
finite `Fin 4` fact). The imports are the Problem file, the Certificate, and three Mathlib modules.

**Top-level structure.**
- `proof` places `314/1000` in `capSet` with witness `N = 10^9`, then applies `csInf_le` using
  the certificate's `capSet_bddBelow`.
- `rate_le_314_1000` combines two lemmas, with $m = \lfloor 39n/100\rfloor$ and rate threshold 0.314:
  - `hansel_channel_bound`: (1 − collision) · ((M−2)/M) · log₂(M−2) ≤ (5/24)m + (3/8)(n−m);
  - `sum_diag_pXY_le`: the collision probability is ≤ 3/1000 for n ≥ 10⁹.
- The final arithmetic is 0.997·0.999·0.314 = 0.31275 > 0.31 + o(1). The collision lemma needs
  0.39·(½)log₂3 < 0.314; the Lean proof uses 3¹⁰ ≤ 2¹⁶ to get this.

## Faithfulness

- **`IsFourHashCode`.** Any four pairwise-distinct codewords have a coordinate where all four
  symbols are distinct. This is exactly Fredman–Komlós / Körner $(4,4)$-hashing, and the
  zero-error list-of-3 code for the 4/3 channel.
- **`fourHashRate`.**
  - Definition: the `sInf` of the eventual upper bounds $r$ on $\log_2|C|/n$, over all nonempty
    4-hash codes of length $n \ge N$, with $N > 0$.
  - This equals $\limsup_n \frac1n\log_2 M(n)$.
  - Edge cases: $n = 0$ is excluded by $N > 0$, and `log2` is `Real.log x / Real.log 2`.
  - The set is nonempty (it contains $\log_2(4/3)+\varepsilon$) and bounded below by 0 (certificate).
    So `sInf` is not the junk value 0, and `Statement` is not vacuous.
  - The proof does more than exploit the definition: it exhibits a genuine eventual bound,
    holding for *every* 4-hash code of length ≥ 10⁹.
- **The units are bits throughout**, matching DGR's 6/19.

## Proof check (Theorem 1, by hand)

1. **Hansel for a fixed pair $(x,y)$.**
   - For each coordinate $i$, the bipartite graphs $(A_i, B_i)$ cover all pairs in
     $V = C\setminus\{x,y\}$. This holds because separating $x, y, u, v$ forces $\{u_i, v_i\}$ to
     be the two symbols not in $\{x_i, y_i\}$.
   - The random-$b$ argument gives $\sum_v 2^{-\tau(v)} \le 1$. Jensen then gives
     $\log_2(M-2) \le \bar\tau$, which is (1). ✓
2. **Coupling.** $Y \sim P_{X|U}$ is conditionally independent of $X$ given $U$. This gives a
   symmetric joint law with both marginals $\mathrm{Unif}(C)$. Averaging (1) is legitimate
   because the inequality holds pointwise for $x \neq y$. ✓
3. **Collision.**
   - Under $W_{1/4}$, $W(u\mid x) = 4^{-m}3^{m-2d}$, and $I(W_{1/4}) = 2 - H(3/4,1/12,1/12,1/12) = \tfrac12\log_2 3$.
     We checked this numerically.
   - The three-regime split (Chebyshev, small posterior, large posterior) is a standard
     strong-converse estimate and is correct. ✓
4. **Coordinate identity.**
   - $\sum_{a\ne b}P(a,b)(1-p_a-p_b) = \sum_a (p_a - P(a,a))(1-2p_a)$ uses symmetry and the
     marginals. ✓
   - Terms with $p_a > 1/2$ are ≤ 0 and are dropped. ✓
   - On prefix coordinates, $P(a,a) \ge \mathbb E[\Pr(X_i=a\mid U_i)^2]$ by conditional Jensen.
     This is valid because $U_i$ depends only on $X_i$ (the channel is memoryless).
   - The denominators are $q_v = (1+8p_v)/12$. Engel's inequality then gives $Q_{\rm sep}$. ✓
5. **Certificates.** sympy confirms each of these exactly:
   - the factorization $\phi_{\rm sep} = x(1-x)(11+16x)(1-2x)/((1+8x)(11-8x))$;
   - the tangent-line certificate $(4x-1)^2(187+11x+432x(\frac12-x))$;
   - the Case 2 certificate;
   - the two suffix certificates.

   We also ran random search over the simplex (2·10⁵ Dirichlet samples). The maxima were
   0.2083328 ≤ 5/24 for the prefix and 0.3749987 ≤ 3/8 for the suffix.
6. **Balancing.**
   - The rate bound is $\max(w\cdot\tfrac12\log_2 3,\; \tfrac5{24}w + \tfrac38(1-w))$.
   - At $w^* = 9/(4(3\log_2 3+1))$ both terms equal $9\log_2 3/(8(3\log_2 3+1))$.
   - Recomputed value: **0.3098379964232100**, against 6/19 = 0.3157894737.

**Where it beats DGR.**
- With a noiseless prefix (erasure), the prefix coordinates contribute 0, at a cost of 2 bits each.
  That gives $\max(2w, \tfrac38(1-w))$, which yields $6/19$ at $w = 3/19$; we reproduced this.
- The noisy prefix instead contributes $5/24$ per coordinate at a cost of only $0.79$ bits. That
  is more Hansel slack bought per bit.
- **Uniform case.** At uniform frequencies the coupled pair has
  $\Pr[X_i\ne Y_i] = 1-(1/4+1/3) = 5/12$ on the prefix. This is exactly the
  Elias–Bassalygo radius $2\theta(1-\tfrac{4}{3}\tfrac{\theta}{2})$ at the GV radius
  $\theta = 1/4$. So in the uniform case the method is "Hansel + Elias–Bassalygo" in place of
  Della Fiore–Costa–Dalai's "Hansel + Plotkin", which is tight at 6/19.
- **New ingredient.** The single tangent-line certificate makes the bound hold for *arbitrary*
  coordinate frequencies.
- **Consistency with DFCD Remark 5** (arXiv:2012.00620v3), which says that at $(b,4)$ the
  quadratic form is maximized only at uniform distributions when all frequencies are ≤ 1/2.
  The slack therefore had to come from a distance-type argument; DFCD used only Plotkin, which
  gives exactly 6/19 at $b = 4$.
- So the improvement is plausible, not suspicious.

**Theorem 2 (0.309011): checked, but only at [sketch] level.**
- Step A is correct: $1-p_a-p_b \le s_i$ for $a\ne b$, which gives $d_{\min}/n \ge 2(R-\Delta)$.
- In Step B, the concavity reduction is valid. In Case 2 the $(p_1, t)$ grid also contains
  non-sorted configurations, but these only add extra points.
- `certify_bounds.py` reran and passed. However, Step A evaluates MRRW1 at one point and assumes
  it is monotone in $\delta$; this is true but not certified. The margin is 3.7·10⁻⁷.
- The result also relies on Aaltonen (1990) being correctly transcribed:
  $\theta = \frac34 - \frac\delta2 - \frac12\sqrt{3\delta(1-\delta)}$, $R \le h(\theta)+\theta\log_2 3$ bits.
- It is not in Lean. Label: `[proved]` modulo Aaltonen; numerically certified; not formal.

**Mislabeled side claims (attempt file):**
- **Claim 4** ("exact limit of the channel-coupling + Hansel method").
  - The subadditivity step is fine.
  - The single-letter maximization is only sketched ("Lagrange … at most two distinct nonzero
    entries"). We checked it numerically: the maximum is ≈ 0.42062 at (3/4, 1/12, 1/12, 1/12).
  - "Exact limit of the method" is a heuristic claim about a whole family of methods. It should
    be `[sketch]` for the inequality and `[heuristic]` for the "limit" reading.
- **Claim 5** ($(b,4)$, $b\ge5$) applies to **uniform-frequency codes only**. It gives no new
  bound on $R_{(b,4)}$, and DFCD Theorem 4 already shows strictness for $b \ge 5$. It should be
  restated as a uniform-frequency computation.
- **Claim 6** (length-2 barrier) is stated for *any* distribution π on $\{0,1,2,3\}^2$, but the
  proof (van der Waerden) covers only π with uniform marginals. It should be `[proved]` only for
  doubly-stochastic π, with the general case labelled `[conjectural]`.
  - Numerical support for the general case: 10⁵ random Dirichlet π found
    max $P(E_1\cup E_2) = 0.178658$, below the bound $1-(29/32)^2 = 0.178711$.
    So the claim is probably true, but it is unproved.

## Novelty (where we looked)

- **arXiv:2012.00620, all three versions, full text** (v1 is "Further strengthening of upper
  bounds for perfect k-Hashing"; v3 is IEEE T-IT 2022).
  - A web search snippet claimed this paper gives a (4,4) bound of "0.31477". **This is false.**
    None of v1, v2, v3 contains 0.3147 or any (4,4) bound below 6/19.
  - v3 Theorem 4 covers only $b > 4$ and uses Plotkin.
- **arXiv:1802.08396** (Bhandari–Radhakrishnan): concerns large $q$; cites 6/19 as the best bound.
- **Web searches** (2026-12-01) for improvements of 6/19, for "(4,4)-hashing", "4-hash codes" and
  "4/3 channel" in 2025–2026, and for Hansel plus minimum-distance methods. They found nothing
  below 6/19.
- **The problem file's own Nov-2026 sweep** reports full-text reads of 1805.04151, 2002.11025,
  2101.10916, 2401.16288, 2505.05239, 2611.08230 and 2611.11262.
- **DGR journal version.** Both IRIS copies returned HTML or 403 to automated fetch, so we read
  DGR's argument only through DFCD's account of it.
- **Conclusion.** We found no prior upper bound below 6/19 for $q = k = 4$, and no use of a
  noisy-channel prefix with Hansel. The improvement is likely new.
  - Caveat: the argument is short. Before a T-IT submission, ask a Dalai-group expert (or check
    the DGR journal text) whether the noisy-prefix variant was considered and discarded.

## Recommended problem-file / status changes

1. Keep `formal_status: proved`. Change `formal_status_note` so it says the Lean file proves
   **$R_4 \le 0.314$**, that 0.309838 is the informal (hand-checked) Theorem 1, and that
   0.309011 is not Lean-checked and depends on Aaltonen's MRRW1.
2. In the "What is known" entry, change "kernel-checked … proves $R_4 \le 0.309838$" to the
   accurate split above. Mark 0.309011 "numerically certified, relies on Aaltonen (1990)".
3. Note the structural explanation: at uniform frequencies the method is
   Hansel + Elias–Bassalygo, against DFCD's Hansel + Plotkin.
4. Downgrade Claims 4–6 in the gemini attempt as listed above (`[sketch]`/`[heuristic]`, and
   restrict Claim 6 to doubly-stochastic π).
5. The attempt status can move to `community-reviewed` for Claims 1–2, citing this audit.
   Independent human review is still advisable before a T-IT submission.

### Reproduction

The checks are in the session scratchpad, which may be cleared. Re-running them takes the
commands below plus a short sympy script that re-derives the certificates in Step 5.

- `verify_proof.py` output, as above.
- `certify_bounds.py`, rerun with the scratch venv: all assertions pass.
