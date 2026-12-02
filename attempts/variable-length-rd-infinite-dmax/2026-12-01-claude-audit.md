---
problem: variable-length-rd-infinite-dmax
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict: `verified`**, with one housekeeping issue. The audited attempt is `2026-12-01-gemini-4-neon-outlier-fallback-resolution.md`.

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

- The Lean proof checks.
- The frozen `Statement` faithfully encodes the open question Polyanskiy and Wu state verbatim, and it is not vacuous.
- The construction is sound.

The housekeeping issue: gemini's attempt file carries `status: verified` in its own frontmatter. That breaks AGENTS.md, which says status starts at `unverified` and is changed later by a reviewer. It should be reset; see Recommended changes.

## Lean check

```
$ leanlock.sh python3 scripts/verify_proof.py --verify variable-length-rd-infinite-dmax
VERIFIED variable-length-rd-infinite-dmax: OK proof of InfoTheory.Problems.VariableLengthRdInfiniteDmax.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
$ leanlock.sh python3 scripts/verify_proof.py --check-lock
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
```

Both ran on 2026-12-01 at commit `5e84f4b`, with a clean working tree for the problem and solution files.

I grepped `Solutions/VariableLengthRdInfiniteDmax.lean` (3520 lines) for `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`, `macro`, `elab`, `syntax`, `run_cmd` and `#eval`. The only hit is the word "opaque" inside a docstring on line 3089, which is harmless.

## Faithfulness

**Source.** I read P&W, *Information Theory: From Coding to Learning*, in the author draft `itbook-export.pdf` (16 Aug 2024). Remark 25.1 is on p. 491. After showing that $D_{\max}=\infty$ forces fixed-length $R(D)=\infty$, the remark says:

> for quadratic distortion and Cauchy-distributed S, Dmax = ∞ … Using variable-length codes, Sⁿ can be compressed non-trivially into W with bounded entropy (but unbounded cardinality) H(W). An open question: Is H(W) = nR(I)(D) + o(n) attainable?

This is a genuine question posed in the literature. The catalog did not invent it.

**Frozen `Statement`.** It asks: for all $D>0$ and $\varepsilon>0$, there is $N$ such that for all $n\ge\max(N,1)$ there exist a measurable `enc : ℝⁿ → ℕ` and a `dec`, with `vlCodeDistortion ≤ D` and `vlCodeEntropy ≤ n·(cauchyInfoRD D + ε)`. I checked it for junk values and vacuity:

- **Main vacuity risk.** If `cauchyInfoRD D` were `⊤`, the entropy bound would become `⊤` and the statement would be trivial, since a scalar quantizer meets the distortion bound. This is ruled out: the certificate `Known/Certificates/VariableLengthRdInfiniteDmax.lean` proves `cauchyInfoRD_lt_top`, and the solution uses it to extract a near-optimal coupling (`proof`, Step 1).
- **`cauchyInfoRD` matches true mutual information.** It is the `sInf` over couplings with Cauchy first marginal and $\int^-(s-\hat s)^2\le D$ of Mathlib's `klDiv μ (P_S ⊗ μ_Ŝ)`.
  - `klDiv` returns `⊤` exactly when $\mu\not\ll\nu$ or the log-likelihood ratio is not $\mu$-integrable.
  - For probability measures, the negative part of the log-likelihood ratio has integral at most $1/e$. So non-integrability means $I=\infty$, and `klDiv` equals the true mutual information.
  - Hence `cauchyInfoRD` is the textbook $R^{(I)}(D)$ in nats; it is neither inflated nor deflated.
- **Distortion and entropy are not hidden by junk values.** Both are `lintegral`/`tsum` in `ℝ≥0∞`, so infinite values show up as `⊤` rather than as junk `0`.
  - `vlCodeEntropy` uses `(μ (enc⁻¹'{k})).toReal`. This is safe because the measure is finite.
  - `cauchyMeasure` is proved to be a probability measure in the certificate.
- **Quantifier form.** "$H(W)=nR^{(I)}(D)+o(n)$" is equivalent to "$\forall\varepsilon\ \exists N\ \forall n\ge N:\ H\le n(R+\varepsilon)$", given the unconditional converse $H(W)\ge nR^{(I)}(D)$ recorded on the problem page. Requiring $\mathbb E d_n\le D$ exactly, rather than $D+o(1)$, makes the statement stronger, not weaker.
- **Scope.** The catalog fixes the standard Cauchy(0,1). P&W raise the question for that example. Location and scale are equivalent to it after rescaling $D$.

The general $D_{\max}=\infty$ question (other heavy-tailed sources, other distortions) is not settled formally. The same construction should extend to any memoryless real source that has a quantizer with pointwise error at most $D$ and finite output entropy. That extension is `[heuristic]`: it is not checked.

## Proof check

I re-derived the architecture.

1. **Choose the ingredients.**
   - Pick a coupling $\mu_2$ with distortion at most $D$ and $I\le R^{(I)}(D)+\varepsilon/16$.
   - Mix it with weight $\lambda$ against a scalar-quantizer coupling $\mu_1$ at distortion $D/4$ with finite entropy $H_1$. This creates distortion slack $\lambda D/2$ at a rate cost of at most $\lambda H_1\le\varepsilon/16$. The mixed mutual information is bounded via convexity of $I$ in the channel, `Bridge.mutualInfo_convex_channel`.
   - Truncate at $A$ with $p_A=P(|S|>A)\le2/(\pi A)$.
2. **Discretize the body.**
   - Discretize $[-A,A]$ into $K$ bins and clamp reconstructions to $[-A,A]$.
   - Conditioning on the body costs at most a factor $1/q_A$ in distortion, plus $4A\eta+\eta^2$ from binning.
   - On mutual information, $q_A\,I(\text{body})\le I(S;\hat S)$. This follows from KL data processing plus the chain-rule identity in `mul_mutualInfo_some_le`. I checked the identity: $I(Q_{\rm opt})=q_A I(Q^{\rm body})+q_A D(Q^{\rm body}_Y\|Q_Y)+(1-q_A)D(Q_{Y|\rm none}\|Q_Y)$. It is the standard decomposition when conditioning on a function of $X$.
3. **Build the code.**
   - **Normal event:** the encoder sends the outlier mask (entropy $n\,h_b(p_A)$), scalar-quantized outliers (entropy $n\,p_A\,H(Q_\Delta(S)\mid|S|>A)$, which is $O(n\ln A/A)$), and a body codeword from a finite-alphabet covering code at rate $\approx I(\text{body})$ on the $m\approx q_An$ body coordinates.
   - **Fallback event:** used when the body count is below $n/4$ or the body is not covered. Its probability is $\gamma_n\le4/n+\zeta$, and the encoder then sends $Q_\Delta(S^n)$.
   - **Distortion:** pointwise at most $D$ everywhere, since $\Delta=2\sqrt D$ gives per-letter error at most $D$ and covered body blocks have average at most $D-\delta_0/4$ plus binning.
4. **Bound the fallback entropy.** The fallback term $\gamma_n H(Q_\Delta(S^n)\mid F)$ is controlled through subadditivity and the uniform tail-entropy lemma.
   - The lemma (`exists_tail_hNat_bound`): if $H(p)<\infty$, then $\sum_k h(q_k)\to0$ uniformly over sub-measures $q\le p$ of vanishing mass.
   - I checked the lemma's proof: monotonicity of $h$ on $[0,e^{-1}]$ handles the tail, and $h(x)\le4x^{3/4}$ handles the head. It is correct.
   - This is the step where heavy tails could have broken the argument. Here it costs only $o(n)$.

The total is $H(W)\le n(R^{(I)}(D)+\tfrac38\varepsilon)+O(1)$. The Lean proof carries out every step with explicit constants.

## Novelty and literature

Where I looked:

- **P&W, Remark 25.1, p. 491 (read directly).** It states the question as open.
- **Kontoyiannis and Zhang, "Arbitrary source models and Bayesian codebooks in rate-distortion theory," IEEE T-IT 48(8):2276–2290, 2002 (read pp. 2276–2281).**
  - Their Theorems 1–4 treat variable-rate codes for arbitrary sources at a fixed distortion level, in terms of $K_n(D)$.
  - Their Theorem 5, credited to Kieffer [18], identifies $\lim\frac1nK_n(D)$ with $R(D)$. It assumes a reference letter with $E[\rho_1(X_1,\hat a)]<\infty$ (p. 2281). That assumption fails for Cauchy under squared error.
  - So this classical variable-rate coding theorem does **not** already answer P&W's question. Kontoyiannis–Zhang's Remark 8 concerns the converse only.
- **Web search** for variable-rate or entropy-constrained coding with infinite $D_{\max}$ and no moment condition. It found nothing that settles the Cauchy case.
- **Not checked:** Kieffer's original papers, and Gray–Linder–Li-type entropy-constrained quantization theorems. As I recall it, the latter assume moments of order $2+\delta$, which Cauchy lacks. This is an unverified recollection.

I found no prior resolution. The method is a careful but fairly standard truncation argument: mask, body covering, and a finite-entropy fallback. Its novelty is that it answers a stated textbook question, not a new technique.

## Recommended changes

1. **Gemini's attempt file.** Reset `status: verified` to `unverified`, or to `community-reviewed` citing this audit. AGENTS.md does not let an author self-assign `verified`.
2. **Problem file.**
   - Keep `status: solved` / `formal_status: proved`.
   - In "What is known", add that Kieffer's and Kontoyiannis–Zhang's variable-rate theorem needs a finite-distortion reference letter, which fails here. That is why the question was open and why the fallback quantizer is the key idea. Cite KZ 2002, p. 2281, Thm 5.
   - Note that general $D_{\max}=\infty$ sources are only covered heuristically.
3. **Problem file references.** Optionally add Kontoyiannis–Zhang 2002.
