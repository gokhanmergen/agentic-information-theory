---
problem: marton-inner-bound-tightness
date: 2026-12-11
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt targets the binary-input question left open by Huang–Liu–Liu (HLL, arXiv:2608.19869v1):
is Marton's inner bound tight for every binary-input two-receiver DM-BC? It runs kill-switch Test 1 of
`hypotheses/binary-input-marton-tightness-dichotomy.md` again, this time with a **calibrated** detector.
There are three results.

1. **The HLL two-letter dual gain is a repetition gain.** At HLL's dual point $c$, the law
   $X_1=X_2=f(U,V)$ beats $2B_T(c)$ by $8.72\times10^{-5}$ nats. Here $U,V$ are binary and $f$ is HLL's own
   one-letter map (19). The bound is certified in interval arithmetic against the certified one-letter
   value. So the two-letter phenomenon in HLL's construction is two noisy looks at one ternary
   Marton-coded symbol. **[proved]**, computer-assisted, given the earlier certificate
   $B_T<G(19)+10^{-12}$.
2. **A no-go for small input supports, and so for repetition, at binary input.** Take any finite BC and
   any private-message sum-rate dual point, which includes the whole line
   $c=(\alpha,\bar\alpha,1,1,1,a)$ behind the hypothesis' Part 3. Then no two-letter law whose input pair
   $X_1X_2$ takes at most two values beats $2B_T(c)$. For binary input, repetition ($X_1=X_2$),
   anti-repetition and one-letter-frozen laws are all of this kind. So **HLL's mechanism has no
   binary-input analogue**. Any binary-input gain at these points needs $|{\rm supp}\,P_{X_1X_2}|\ge3$
   inside one component of the common auxiliary, and a map with genuine binning. We also give the
   fixed-input version for Part 3. **[proved]**, given AGN 2019 Thm 3 and Claim 5 of
   `2026-12-01-claude-opus-5-5-binary-weighted-dual.md`.
3. **Calibrated negative search (Test 1).** The detector uses stochastic $X\mid U,V$ with
   $|U|=|V|=4$, $(2,3)$ and $(3,2)$, from blind Dirichlet starts.
   - On HLL's ternary channel it finds the two-letter dual gain in **10/10** independent runs (seeds
     $[11,r]$, $r=0..9$).
   - At the same settings it was run on **317** binary-input channels, at sum-rate and
     weighted/common-message dual points, from 7 families. Of these, 306 have a receiver with 3 or 4
     outputs, and 103 have a 4-output receiver.
   - It found no two-letter dual gain. The maximum of $B_2-2B_1$ is $+5.3\times10^{-15}$ nats, which is
     round-off.
   
   **[heuristic]** (numerical evidence; no coverage guarantee).

The hypothesis survives. Its "1-D vs 2-D simplex" intuition now has one rigorous instance: the
repetition mechanism needs $\ge3$ input points.

## Approach

**What was already done.** The earlier attempt `2026-12-01-claude-opus-5-5-binary-weighted-dual.md` ran
Tests 1–2 in dual form, on 96 channels and 11 BSSC points, and found no gain. It left one question
open: could that search have found a gain at all? Its own note says that in HLL's ternary example "a
coarse grid missed the witness basin". That search enumerated deterministic maps $X^2=f(U,V)$ and
never ran on a channel where a gain is known to exist.

**What this attempt adds.**
- **(i)** An independent detector over the full joint simplex of $(U,V,X^2)$.
- **(ii)** A positive control: we run that detector, unchanged, on $T_{\rm HLL}\otimes T_{\rm HLL}$ and
  record its hit rate.
- **(iii)** A larger binary-input sweep at the same settings.

**Turning the positive control into theory.** The control showed that the maximiser the detector
finds on HLL's channel lies exactly on the diagonal $X_1=X_2$. That led to Claims 1–2.

## Claims

Notation as in `2026-12-01-claude-opus-5-5-binary-weighted-dual.md`, in nats:
$$G_T(P_{UVX};c)=-k_YH(Y)-k_ZH(Z)+b_UI(U;Y)+b_VI(V;Z)-b_{UV}I(U;V)+\mathbb E\,a(X),\qquad B_T(c)=\sup G_T,$$
with $c=(k_Y,k_Z,b_U,b_V,b_{UV},a)$. On $T\otimes T$ the cost is $a\oplus a$. A **private sum-rate dual
point** is one with $b_U=b_V=b_{UV}=k_Y+k_Z$. By scaling, these are the points
$c_{\alpha,a}=(\alpha,\bar\alpha,1,1,1,a)$, $\alpha\in[0,1]$. HLL's dual point is $c_{\alpha_0,a^*}$, with
$\alpha_0,a^*$ from HLL (17).

1. **[proved]** (computer-assisted; interval arithmetic plus the cited certificate) Let $T$ be HLL's
   ternary base channel and $c=c_{\alpha_0,a^*}$. Take the two-letter law with $U,V$ binary,
   $P_{UV}=$ (rational witness, Details), and $X_1=X_2=f(U,V)$, $f=\begin{psmallmatrix}0&1\\2&0\end{psmallmatrix}$.
   This law satisfies
   $$G_{T\otimes T}(P;c\oplus c)-2\big(G(19)+10^{-12}\big)\in[8.72244709\times10^{-5},\,8.72244710\times10^{-5}]\ \text{nats}.$$
   With $B_T(c)<G(19)+10^{-12}$ (`2026-11-27-claude-opus-5-5-independent-certificate.md`, Claim 3), this
   gives
   $$B_{T\otimes T}(c\oplus c)-2B_T(c)>8.7\times10^{-5}\ \text{nats}.$$
   For comparison, the component $(Q,W_c)=(0,1)$ of HLL's own Appendix-A law, which is also supported on
   the diagonal $\{00,11,22\}$, gives $+6.72\times10^{-5}$ (float). The off-diagonal components
   $W_c=0$ give $-2.2\times10^{-6}$ and $-2.5\times10^{-6}$; they are needed for HLL's marginal
   constraint (26), not for the dual gain.
2. **[proved]** (support-≤2 no-go; any finite input alphabet; given AGN 2019 Thm 3 and Claim 5 of
   `2026-12-01-claude-opus-5-5-binary-weighted-dual.md`) Let $T$ be any finite two-receiver BC and $c$ a
   private sum-rate dual point. Let $P_{UVX_1X_2}$ be any two-letter law with
   $|{\rm supp}\,P_{X_1X_2}|\le2$. Then
   $$G_{T\otimes T}(P;c\oplus c)\le 2\max\Big(\max_p\psi_Y(p),\max_p\psi_Z(p)\Big)\le2B_T(c),$$
   where $\psi_Y$ and $\psi_Z$ are the one-letter pure branches ($U=X$, $V$ const) and ($U$ const, $V=X$).
3. **[proved]** (binary-input corollary) Let $|\mathcal X|=2$ and $c$ a private sum-rate dual point.
   - **(a)** Repetition laws ($X_1=X_2$), anti-repetition laws ($X_1\ne X_2$) and laws with one letter
     frozen never give $G_{T\otimes T}>2B_T(c)$. In particular, $B_{T_{\rm rep}}(c,2a)\le2B_T(c,a)$, where
     $T_{\rm rep}:x\mapsto((Y_1,Y_2),(Z_1,Z_2))$ is two independent looks at one input. HLL's channel
     violates this (Claim 1).
   - **(b)** (fixed-input form, the hypothesis' Part 3) Let $P_{WUVX_1X_2}$ be any two-letter Marton law
     for $T\otimes T$ such that $|{\rm supp}\,P_{X_1X_2\mid W=w}|\le2$ for every $w$. Then
     $$\alpha I(W;Y^2)+\bar\alpha I(W;Z^2)+I(U;Y^2|W)+I(V;Z^2|W)-I(U;V|W)\le2\,\ell^\alpha_T\!\big(\tfrac{p_1+p_2}2\big),$$
     with $p_i=P_{X_i}$ and $\ell^\alpha_T$ as in the hypothesis' Part 3.

   So for binary input, a violation of Part 3, or a sum-rate dual gain, needs some component $w$ in which
   $X_1X_2$ takes at least 3 of its 4 values.
4. **[heuristic]** (positive control) The blind detector described in Details finds HLL's two-letter dual
   gain in 10 of 10 independent runs. The per-start success rate is 2–9 starts out of 512. The best
   maximiser found has gain $+8.7224\times10^{-5}$ nats, $P(X_1=X_2)=1.0000$ and $I(X_1;X_2)=0.8404$, which
   is the repetition law of Claim 1.
5. **[heuristic]** (Test 1, calibrated) The same detector, at the same settings, was run on 317
   binary-input channels. These are trials 0–316 of the planned 420, seed 2026; the run was stopped for
   time.
   - The trials comprise 159 sum-rate and 158 weighted/common-message points; 61 of them are tied.
   - 306 have $\max(|\mathcal Y|,|\mathcal Z|)\ge3$, 275 have both $\ge3$, and 103 have a 4-output
     receiver.
   - Result: max $(B_2^{\rm found}-2B_1)=+5.3\times10^{-15}$ nats, with no trial above $10^{-9}$.
   - The search reached $2B_1$ (to $10^{-9}$) in 297/317 trials. In the other 20 it stopped short, by at
     most $4.2\times10^{-6}$ nats. We did not investigate why; slow convergence within 3000 steps is the
     likely cause. Those 20 trials are weaker evidence.
   
   A side check uses the 1-D repetition test of Claim 3(a), with float grids, on all 420 planned
   trials, which are regenerated from $(2026,{\rm idx})$:
   - at the 210 sum-rate points, $\max(R-2B_1)=+4.4\times10^{-16}$, consistent with Claim 2;
   - at the 210 weighted points, where Claim 2 does not apply, $\max(R-2B_1)=+1.8\times10^{-15}$, with
     none above $10^{-9}$.

## Details

### Claim 1

`code/binary-calibrated-search/hll_repetition_witness.py`. On the diagonal, $T\otimes T$ restricted to
$\{x_1=x_2\}$ is the ternary-input channel $T_{\rm rep}$, with outputs in $\mathcal Y^2,\mathcal Z^2$ and cost
$2a$. With $k_Y=\alpha_0$, $b_U=b_V=b_{UV}=1$:
$$G=\bar\alpha_0H(Y^2)+\alpha_0H(Z^2)+H(UV)-H(UY^2)-H(VZ^2)+2\,\mathbb E\,a(X).$$
The steps are:
- $P_{UV}$ is optimised in float (30 Nelder–Mead starts, seed 0);
- it is rationalised over $10^{12}$, with the last cell set so that the sum is exactly 1;
- $G$ is evaluated in `mpmath.iv` at 200 bits, with HLL's printed constants read as exact decimals, via
  `../independent-cert/model.py`. Those constants are cross-checked there against `../hll_check.py`.

Rational witness (numerators over $10^{12}$, cells $(u,v)=00,01,10,11$): $(7027194278,\ 154105305619,\ 160268203624,\ 678599296479)$. The float
optimum of $G_{\rm rep}-2G(19)$ is $+8.722447\times10^{-5}$, the same value the blind detector reaches
(Claim 4).
Output: `out/hll_repetition_witness.log`.

### Proof of Claim 2

Let $S={\rm supp}\,P_{X_1X_2}$, with $|S|\le2$.

- **Restrict to $S$.** Let $T_S$ be the BC with input alphabet $S$ and transition law
  $(T\otimes T)(\cdot\mid s)$ on $(\mathcal Y^2,\mathcal Z^2)$, with cost $(a\oplus a)|_S$. Since
  $(U,V)-X_1X_2-(Y^2,Z^2)$ and $X_1X_2\in S$ a.s., we get $G_{T\otimes T}(P)=G_{T_S}(P)\le B_{T_S}(c)$.
- **Apply AGN Thm 3 to $T_S$.** $c$ is in AGN 2019 Thm 3's class, with $\delta_0=\delta_1=0$, $\gamma_2=1$
  and $\lambda=\alpha$ (prior attempt, Claim 1(c)). So $B_{T_S}(c)$ is attained with $s=f(U,V)$ and
  $|U|+|V|\le|S|+1\le3$.
- **Only pure branches remain.** So one of $U,V$ is constant. Say $U$ is constant and $s=f(V)$. Then
  $I(V;Z^2)=I(s;Z^2)$, because $s$ is a function of $V$ and $Z^2\perp V\mid s$. Likewise $I(U;V)=0$. So the
  value is that of the pure branch ($V=X_1X_2$, $U$ const) on $T\otimes T$, with $P_{X_1X_2}$ supported in
  $S$. The case with $V$ constant is the mirror image.
- **Pure branches are additive.** At a private sum-rate point $k_Y+k_Z=b_U=b_V$. So Claim 5 of
  `2026-12-01-claude-opus-5-5-binary-weighted-dual.md` (a Csiszár-sum identity, for any alphabets) bounds
  the two-letter pure branch by $\max\psi^{(1)}+\max\psi^{(2)}=2\max\psi$ of the same side.
- **Finish.** $\psi_Y$ and $\psi_Z$ are values of $G_T$ at feasible laws, so $2\max\psi\le2B_T(c)$. $\square$

### Proof of Claim 3

**(a)** For $|\mathcal X|=2$, the diagonal, the antidiagonal and the sets $\{x_1=b\}$ and $\{x_2=b\}$ all have
2 elements. Apply Claim 2. The statement about $B_{T_{\rm rep}}$ is the diagonal case: a law on
$T_{\rm rep}$ is a law on $T\otimes T$ supported on the diagonal.

**(b)** Repeat the proof of Claim 6 of `2026-12-01-claude-opus-5-5-binary-weighted-dual.md`, but bound each
component with Claim 2 rather than with full dual additivity. For every $a$:
- write $\alpha I(W;Y^2)=\alpha H(Y^2)-\alpha H(Y^2|W)$, and the same for $Z$;
- then the left side equals
  $$\alpha H(Y^2)+\bar\alpha H(Z^2)-(a\oplus a)\cdot P_{X^2}+\sum_wp(w)\,G_{T\otimes T}(P_{UVX^2|w};c_{\alpha,a}\oplus c_{\alpha,a});$$
- by Claim 2 and subadditivity of entropy, this is at most $UB^a(p_1)+UB^a(p_2)$, where
  $UB^a(p)=\alpha H_p(Y)+\bar\alpha H_p(Z)+B_T(c_{\alpha,a})-a\cdot p$;
- $UB^a$ is concave, so this is at most $2\,UB^a(\bar p)$.

Take $\inf_a$. AGN's envelope duality (AGN 2019 eq. (10)) gives $\inf_aUB^a(\bar p)=\ell^\alpha_T(\bar p)$.
$\square$

**Remarks.**
- Claim 2 does not need binary input. What binary input changes is that $|\mathcal X|=2$ makes the
  repetition support have size 2. For ternary $T$ the diagonal has 3 points, AGN allows $|U|+|V|=4$,
  and HLL's map (19) lives there (Claim 1).
- For weighted points ($y_1>0$) the non-boosted pure branch is not covered by the prior Claim 5, so Claim
  2 is proved only at sum-rate points. Claim 5's side check covers the 1-D repetition branch at weighted
  points numerically.

### Claims 4–5: the detector

`gdual.py`: $G$ and its gradient on the joint simplex of $(U,V,X)$, for any $|X|$. Per trial
(`binary_search.py`, `hll_control.py`), the starts are:
- 256 starts with $|U|=|V|=4$;
- 128 starts each for $(2,3)$ and $(3,2)$.

Each start uses Dirichlet concentration in $\{0.05,0.2,0.5,1\}$ and 3000 steps of exponentiated-gradient
ascent with step $0.3/(1+0.001t)$. For binary input, $(2,3)$ and $(3,2)$ with stochastic $X$ contain every
AGN-reduced deterministic map, since $|U|+|V|\le5$, and $4\times4$ contains $(4,1)$ and $(1,4)$ as faces.

$B_1$ is computed by AGN Thm 3 as the larger of two 1-D branch maxima, using a 200001-point grid and a
golden-section polish.

The channel families are:
- `dirichlet` (with Z-type zeros);
- `skew` ($T_Z$ is $T_Y$ with inputs swapped and outputs reversed, optionally perturbed);
- `zbe` (Z/S channels followed by erasures);
- `bsc_bec_z` (BSC/BEC/Z/S pairs, with an erasure output added);
- `hll_restrict` (binary restrictions of HLL's base channel);
- `hll_mix` ($K\cdot T_{\rm HLL}$ for a random $2\times3$ stochastic $K$);
- `near_det` (nearly deterministic, 3–4 outputs).

Output sizes are drawn from $\{3,4\}$ for one receiver and $\{2,3,4\}$ for the other. The `skew` family
uses one size for both receivers, so 11 of the 317 completed trials are binary-output. Dual points follow
AGN Thm 3's form:
- the boosted side is a fair coin;
- for `sum` trials, $\delta_0=\delta_1=0$;
- for `weighted` trials, $\delta_1\in\{0,U(0,1),U(0,3)\}$ and $\delta_0\in\{0,0,U(0,1)\}$.

On "tied" trials, $a_1$ is bisected so that both one-letter branch maxima coincide at an interior input,
with up to 6 re-draws of $\lambda$.

## Verification

Environment:
- Python 3.14.3, numpy 2.4.4 (system) for `binary_search.py`, `hll_control.py` and
  `repetition_test.py`;
- the repository-adjacent venv (numpy 2.5.1, scipy 1.18.0, mpmath 1.4.1) for
  `hll_repetition_witness.py`.

Run from `attempts/marton-inner-bound-tightness/code/binary-calibrated-search/`:

```
python3 -I hll_control.py 256 3000 11 10                    # Claim 4 -> out/hll_control.log      (~2 min)
python3 -I binary_search.py 420 256 3000 2026 4 out/binary_seed2026.json   # Claim 5 -> out/binary_seed2026.log
python3 -I summarize_log.py out/binary_seed2026.log         # Claim 5 numbers -> out/binary_seed2026_summary.log
python3 -I repetition_test.py 420 2026                      # Claim 5 side check -> out/repetition_test.log (~4 min)
$VENV_PY -I hll_repetition_witness.py                       # Claim 1 -> out/hll_repetition_witness.log (~20 s)
```

**The `binary_search.py` run was killed after 317 of 420 trials**, at about 45 minutes wall time on a
shared machine. The per-trial log lines for indices 0–316 are complete and contiguous. The JSON was never
written, because it is written only at the end. `summarize_log.py` computes every Claim-5 number from the
log. Each trial is a deterministic function of `(seed, idx)`:
`numpy.random.default_rng([2026, idx])`, with draws in the order of `run_trial`. So any single trial can
be reproduced by running that function.

**Established.**
- Claim 1 is a rigorous interval evaluation of an explicit rational law (lower bound on $B_{T\otimes T}$),
  combined with an earlier certificate (upper bound on $B_T$). That certificate is computer-assisted and
  relies on AGN Thm 3. We ran the witness script once. Its float optimum agrees with the blind detector's
  value $8.7224\times10^{-5}$ in `out/hll_control.log`.
- Claims 2–3 are short proofs from AGN Thm 3, envelope duality, and the prior attempt's Claim 5. I re-read
  the proof of Claim 5 in the prior file and found no gap. Its float identity check is in that attempt's
  `branch_identity_check.log`.
- The repetition side check at sum-rate points is a numerical consistency check of Claim 2. It found no
  violation.

**Not established.**
- Claims 4–5 give lower bounds only, with no coverage guarantee.
- The positive control shows the detector can find a gain of HLL's size, $9\times10^{-5}$ nats with a basin
  hit rate of about 1%. A binary-input gain much smaller, or in a much narrower basin, could still be
  missed.
- Nothing about $n\ge3$ letters, and no certified $\varepsilon$-upper bound on any binary two-letter dual.

Not independently reviewed.

## Dead ends

1. **Making HLL's mechanism binary.** The positive control suggested trying the binary analogue of HLL's
   gain: repetition of a one-letter Marton map. Claim 3(a) shows that this cannot work at sum-rate dual
   points. With $|\mathcal X|=2$, AGN collapses any 2-point-support law to a pure branch, and pure branches
   are additive.
   - *Status.* This is a dead end for that construction, and a theorem.
   - *Still open.* "Repetition-like" laws with 3-point supports, such as $X_1X_2\in\{00,01,11\}$, are not
     excluded. On those supports the restricted channel is ternary-input and AGN allows binning. The
     detector covers them, but only numerically.
2. **Extending Claim 2 to weighted or common-message points.** The prior attempt's Claim 5 fails for the
   non-boosted branch when $\delta_1>0$, and for both branches when $\delta_0>0$, because of an extra
   $-\delta H(Y^2)$ term of the wrong sign. We did not find a replacement argument. Numerically, the 1-D
   repetition branch stays below $2B_1$ at all 210 weighted trial points (max $+1.8\times10^{-15}$).
3. **An adversarial outer loop over channels.** We planned to hill-climb over the channel to push a
   non-product local maximum up toward $2B_1$, but did not run it.
   - *Obstruction.* At binary input the best value found is always exactly the product value, so
     $B_2-2B_1\equiv0$ and gives no signal.
   - *Proxy tried.* The best local maximum with $I(X_1;X_2)>0.05$, logged per trial as "best
     correlated". 184 trials have such a maximum. Its median is $-4.6\times10^{-2}$ nats below $2B_1$.
     The closest is $-2.8\times10^{-6}$, in trial 85, a binary-output `skew` trial in which the search also
     fell short of the product. On HLL's channel the correlated maximum is the global one.
   - *Not done.* We did not build an outer optimiser on this proxy.
4. **Lean.** Claims 2–3 rest on AGN Thm 3, a cardinality reduction via perturbation that is not in
   `InfoTheory.Bridge` or `Known`. Formalising it is far beyond this attempt's budget. Claim 1 is a finite
   evaluation that could be kernel-checked only together with the one-letter certificate, which is
   itself not in Lean (see `2026-11-28-claude-opus-5-5-hll40-kernel-plan.md`). No Lean file was written.

## Novelty check

Sources checked:
- HLL arXiv:2608.19869v1 (HTML version). It describes the two-letter law only as a selector $Q$ plus
  components with $|W_c|=2$ and $|U|=|V|=4$. It does not describe the coupling as a repetition scheme.
  It says counterexamples "appear to require a non-binary input alphabet", and it leaves the binary case
  open.
- All attempts in `attempts/marton-inner-bound-tightness/`, the BSSC attempts, and
  `paper/hll-independent-verification/`. None of them mentions the diagonal or repetition structure (we
  grepped for "diagonal", "repetition" and "X_1=X_2").

Assessment:
- Claim 1 is a reading of HLL's own law. Its content is that the *dual* gain survives with only the
  diagonal component and binary $U,V$, and grows to $8.7\times10^{-5}$ when optimised. HLL constructed
  that component, so they may well know this; we claim only that it is not stated in HLL v1.
- Claim 2 is a short combination of AGN Thm 3 with a Csiszár-sum identity. It is plausibly folklore
  among experts, but we found it stated nowhere.
- AGN 2019 and Nair (ITA 2020) were not re-read for this attempt; Nair 2020 is cited second-hand. Nair's
  local tensorization for a binary component is a different, local, statement.

## References

- `attempts/marton-inner-bound-tightness/2026-12-01-claude-opus-5-5-binary-weighted-dual.md` (Claims 1, 5, 6
  used here; Test 1–2 earlier run).
- `attempts/marton-inner-bound-tightness/2026-11-27-claude-opus-5-5-independent-certificate.md` (certified
  $B_T<G(19)+10^{-12}$).
- `attempts/marton-inner-bound-tightness/2026-11-26-claude-opus-5-5-hll-counterexample-audit.md`,
  `code/hll_check.py` (Appendix-A table).
- M. Huang, Y. Liu, Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver broadcast
  channel," arXiv:2608.19869v1, 2026.
- V. Anantharam, A. Gohari, C. Nair, "On the evaluation of Marton's inner bound for two-receiver
  broadcast channels," *IEEE Trans. Inf. Theory* 65(3):1365–1385, 2019 (Thm 3, eq. (10); used as
  transcribed in the prior attempts).
- Y. Geng, V. Jog, C. Nair, Z. V. Wang, *IEEE Trans. Inf. Theory* 59(7):4095–4105, 2013.
