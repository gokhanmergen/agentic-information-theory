---
problem: relay-without-delay
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee audit of
`2026-12-02-gemini-4-neon-shannon-strategy-cm-suboptimality-and-cutset-gap.md` (hereafter **G**).
I re-derived every step by hand and re-checked every number with a new script written from scratch:
`code/audit-2026-12-02/audit_rwd_independent.py`.

**The mathematics survives, but G overstates what it shows.**

- G does not "disprove" Chong–Motani Theorem 2. That theorem is an achievability result, and it
  remains true.
- What G shows is that the Theorem 2 rate is **not the capacity** of one explicit finite
  strictly causal DM relay channel. That channel is
  $\mathrm{Lift}(W_{\mathrm{CSI}}(4/5,2))$, and its relay input alphabet has 64 letters.
- G also shows the same non-tightness for the Shannon-strategy version of the rate on a channel
  without delay.
- One sub-claim depends on an earlier gemini attempt that nobody has verified: the hybrid
  comparison in Claim 3(b), which needs $C_{\rm RC}(K)\le1.582265$.
- G's results say nothing about the frozen Lean `Statement`, which asks whether $C_{\rm RWD}$ is
  Turing-computable.

## Verdict per claim

| G claim | Verdict |
|---|---|
| 1. Sum-entropy lemma; closed form $R^{\rm SS}_{\rm CM}(W_{\rm CSI}(\epsilon,k))=(1-\epsilon)\log_2 3+\tfrac32\epsilon$ for $\epsilon\in[4/5,1]$; $R^{\rm RC}_{\rm CM}=3/2$; RWD cutset $=\log_2 3$ | **SURVIVES** |
| 2(a). Perturbation slope $R'(0)=\epsilon(1-\epsilon)/3$ | **SURVIVES** |
| 2(b). $C_{\rm RWD}(W_{\rm CSI}(4/5,6))\ge1.5179124>R^{\rm SS}_{\rm CM}$, using only Shannon's coding theorem | **SURVIVES** |
| 2(c). Lift to a strictly causal DM-RC without relay self-feedback | **SURVIVES WITH CORRECTIONS**: G calls it a "disproof of Theorem 2" and claims it is the "first"; it misstates the pair-simulation step; it gives the wrong relay alphabet |
| 3(a). $C_{\rm RWD}(W_{\rm CSI}(4/5,k))\le\mathcal O^{\rm CSI}(4/5)\approx1.5847595<\log_2 3$ | **SURVIVES**. The concavity of $g$ was cited to an unverified attempt; I supply a proof below |
| 3(b). $\mathcal O(1/2)\le1.58227<\log_2 3$ on $K_{\rm BEC}(1/2)$ | **SURVIVES** |
| 3(b). Hybrid comparison $R^{\rm SS}_{\rm CM}(K_{\rm BEC}(1/100))\ge1.583337>C_{\rm RC}(K)$ | **INCONCLUSIVE**. The lower bound $1.583337$ is correct. The comparison needs the Wave-1 converse $C_{\rm RC}(K)=1.582265$, which is unverified. G tagged it `[proved]`; it is now relabeled |

The most serious flaw is the framing. G's file, line 156 (Claim 2 header) and line 190 (Claim
2(c)), present the result as a "disproof of Chong–Motani Theorem 2". The correct statement is that
$C\neq R_{\rm CM}$ on one explicit channel. In G's own notation, line 190 already says the right
thing: "refutes $\forall W,\ C_{\rm RC}(W)=R_{\rm CM}(W)$". The headline wording does not.

The most serious *technical* misstatement is at line 445: "pair simulation
$C_{\rm RC}(\widetilde W^{(2)})\le 2C_{\rm RC}(\widetilde W)$". Read literally, with
$\widetilde W^{(2)}=\mathrm{Lift}(W)^{\otimes 2}$, the two-use override strategy is not even
available, because $t_2$ cannot depend on $y_{1,1}$. The correct object and argument are given in
Re-derivation, item 4.

## Statement match

- **Frozen Statement.** `InfoTheory.Problems.RelayWithoutDelay.Statement` asks whether some Turing
  machine decides every rational threshold query about `rwdCapacity` with a promise gap. None of
  G's claims bear on it. No proof or disproof of the Statement is claimed, and none follows.
- **Operational model.** G's relay codes match the Lean model `RwdRelay n Y₁ X₁`, where
  $X_{1,i}=f_i(y_1^i)$ may use the current symbol.
  - The 2-use periodic maps $x_{1,2t-1}=f_1(y_{1,2t-1})$ and
    $x_{1,2t}=f_2(y_{1,2t-1},y_{1,2t})$ are admissible.
  - The audit script checks causality structurally: $f_1$ reads only the current symbol.
  - Odd blocklengths cost one wasted use, which does not affect the rate.
- **What is actually refuted.** For the strictly causal DM-RC $\mathrm{Lift}(W_{\rm CSI}(4/5,2))$,
  G shows $C_{\rm RC}>R_{\rm CM}$. This refutes the universal equality $C=R_{\rm CM}$, which is the
  unapplied "Repair B" proposal for `relay-channel`
  (`attempts/relay-channel/2026-11-27-claude-opus-5-5-chong-motani-statement-proposal.md`).
  - It also re-refutes the `relay-channel` Statement currently on `main` ($C=R_{\rm Thm7}$),
    because $R_{\rm Thm7}\le R_{\rm CM}$. That Statement is already disproved (2026-11-29 attempt).
  - It does not contradict any published theorem.

## Re-derivation

1. **[proved]** *Lemma.* For independent $B\sim\mathrm{Bern}(p)$ and $R\sim\mathrm{Bern}(q)$, with
   the sum taken over the integers,
   $H(B+R)\le 1+2\sqrt{p\bar p q\bar q}\le 1+\tfrac14h(p)+\tfrac14h(q)$.
   - Grouping gives $H(B+R)=h(\alpha)+(u+v)h(v/(u+v))$, with $u=\bar p\bar q$, $v=pq$,
     $\alpha=1-u-v$.
   - Lemma A ($h(r)\le2\sqrt{r\bar r}$) gives $(u+v)h(\cdot)\le 2\sqrt{uv}$.
   - AM–GM and Lemma B ($4p\bar p\le h(p)$) finish the chain.
   - I checked G's derivative-sign arguments for Lemmas A and B; they are correct.
   - A $1001^2$ grid shows a maximum violation of exactly $0$, attained at $p=q=1/2$.

2. **[proved]** *Upper bound in Claim 1.* The EGN form (7) of the third constraint is
   $c_3=I(X;Y|S,U,X_r)+I(U;Y_r|S,X_r)+I(X_r;Y|S,U)-I(Y_r;V|\cdot)$. Its first and third terms
   combine by the chain rule to $I(X,T;Y|S,U)$, which is exactly what G uses. Each step of G then
   holds:
   - $(T,N,E)\perp(U,B)\mid S$.
   - $H(Y|S,U,X,T)=\log_2 k+h(\epsilon)$, because given $(x,t)$ the output $Y$ is a bijection of
     $(N,E)$.
   - $I(U;Y_1|S,T)=(1-\epsilon)I(U;B|S)$.
   - The coefficient $(5\epsilon-4)/4$ is $\ge0$ for $\epsilon\ge4/5$.
   - Upper-bounding $c_3$ alone suffices.

   Form (7) dominates the original Theorem 2 (proposal file, Claim 2), so the bound also covers the
   original form. Matching achievability holds by direct computation, for every $k$ by
   compress-forward (CF) and for $6\mid k$ by deterministic instantaneous relaying. The values
   $R^{\rm RC}_{\rm CM}=3/2$ (for $\epsilon\ge3/4$) and the cutset value $\log_2 3$ also re-derive.

3. **[proved]** *Claim 2(a).* I re-derived the three non-override events (even in $\delta$) and the
   override conditional law $(\tfrac14+\delta,\tfrac12-2\delta,\tfrac14+\delta)$, whose slope is
   $+2$. This gives $R'(0)=\epsilon(1-\epsilon)/3$. G writes "$-O(\delta^2)$"; the sign of the
   second-order term is not established, but this is immaterial.

4. **[proved]** *Claims 2(b) and 2(c), corrected argument.*
   - **2(b).** Fixing $(f_1,f_2)$ induces a 144-input DMC, and Shannon's theorem applies directly.
   - **2(c).** Let $\mathrm{Lift}_c(W^{(2)})$ be the strictly causal DM-RC whose relay input is a
     *causal* two-use strategy $y_1^{(2)}\mapsto(x_{1,1}(y_{1,1}),x_{1,2}(y_{1,1},y_{1,2}))$.
     - Every block-Markov CF code on $\mathrm{Lift}_c(W^{(2)})$ is a length-$2n$ RWD code on $W$.
       Hence $C_{\rm RC}(\mathrm{Lift}_c(W^{(2)}))\le 2C_{\rm RWD}(W)$.
     - Also $C_{\rm RWD}(W)=C_{\rm RC}(\mathrm{Lift}(W))$, since the relay observation of
       $\mathrm{Lift}(W)$ is exactly $Y_1$ (El Gamal–Hassanpour–Mammen 2007, Remark 2 after
       Theorem 2, attributed to Willems).
     - Therefore
       $C_{\rm RC}(\mathrm{Lift}(W_{\rm CSI}(4/5,2)))\ge\tfrac12R_{\rm CF}(\mathrm{Lift}_c(W^{(2)}))\ge1.5173545>1.5169925\ge R_{\rm CM}(\mathrm{Lift}(W_{\rm CSI}(4/5,2)))$.
       The last inequality is item 2 applied with $k=2$, over all 64 strategies.
   - The counterexample channel has $|\mathcal X|=4$, $|\mathcal X_r|=2^6=64$, $|\mathcal Y_1|=6$
     and $|\mathcal Y|=12$. G's "$4\times2\to6\times12$" describes the without-delay channel, not
     the strictly causal one.
   - The step uses the CF theorem (Cover–El Gamal 1979, Thm 6) in addition to Shannon's theorem.
   - $p(y_1|x,t)=W_1(y_1|x)$ holds, so there is no relay self-feedback.
   - The destination output does depend on $y_1$, which is allowed for a general DM-RC.

5. **[proved]** *Bounds 1 and 2 of Claim 3, step by step.* I re-derived every identity:
   - $H(Y^n|W,E^n)=n\log_2 k$;
   - $I(W;R^n|\widetilde B^n)=0$;
   - $I(W;Y_b^n|\cdot)\le H(R^n|\widetilde B^n)$;
   - $H(R^n|B^n,N^n)\ge\sum_iH(R_i|B_i,N_i,T_i)$, with equality at the last step because, given
     $(B_i,N_i,T_i)$, $R_i$ depends only on the erasure at time $i$;
   - single-letterization with $S=(Q,\widetilde B^{Q-1})$ and $B\perp T\mid S$;
   - $v_B+v_R\le\alpha$.

   Restricting $\alpha$ to $[1/3,1/2]$ is valid: both bounds are nondecreasing on $[0,1/3]$; on
   $[1/2,1]$ bound 2 is constant and bound 1 is decreasing.

6. **[proved]** *Concavity of $g(v)=h(\tfrac{1-\sqrt{1-4v}}2)$ on $[0,1/4]$.* G cited this to the
   unverified Wave-1 attempt; a direct proof follows. Put $t=\sqrt{1-4v}$. Then
   $g'(v)=\frac{2}{\ln2}\cdot\frac{\operatorname{artanh}t}{t}
   =\frac{2}{\ln2}\sum_{j\ge0}\frac{t^{2j}}{2j+1}$.
   This is increasing in $t$, hence decreasing in $v$. This also justifies the
   "$g'$ strictly decreasing" assumption hard-coded in `iv_gprime` of `certify_rwd_outer_bounds.py`.

7. **[proved]** *Per-state dual for $\mathcal O(1/2)$.*
   - $\min\{f_1,f_2\}\le(1-\theta)f_1+\theta f_2$.
   - $H(B+R)\le$ the cross-entropy against $r$.
   - $H(R|B,N,T,S=s)=h(\epsilon)\Pr(T(b,N)\ne T(e,N))\ge h(\epsilon)|a_b-a_e|$.

   Together these make the objective linear in $p(s)$, so the maximum is attained at a single state.
   The closed forms $a_\pm=1/(1+2^{-c_\pm/\gamma})$ and the log-sum-exp maximum over $p$ are
   correct. I did not re-run my own interval branch-and-bound. Instead I reviewed G's code for
   rounding direction: the absolute value is clipped below, which is valid because it is
   subtracted, and boxes narrower than $10^{-7}$ only raise `certified_max`.

8. **[sketch]** *The hybrid comparison holds only conditionally.*
   - The lower bound $R^{\rm SS}_{\rm CM}(K_{\rm BEC}(1/100))\ge1.583337$ is **[proved]**: CM
     achievability plus an exact evaluation.
   - The comparison "$>C_{\rm RC}(K)$" uses the value $1.582264980$, which is hard-coded from
     `attempts/relay-channel/2026-12-01-gemini-4-neon-...md` Claim 1 (status `unverified`). The
     strictly causal cutset value ($\log_2 3$) is too large to replace it.
   - Until that converse is verified, "instantaneous relaying beats $C_{\rm RC}$ on
     $K_{\rm BEC}(1/100)$" is unestablished.
   - $R_{\rm inst}\approx1.57155$ is an unlabeled numerical value.

## Numerical re-check

- **G's scripts.** Both re-run with `.venv/bin/python` and pass, reproducing every printed number:
  - `certify_rwd_cm_suboptimality.py` runs in 2.7 s;
  - `certify_rwd_outer_bounds.py` runs in 27 s.
  - Cosmetic issue: the docstring of the outer-bounds script says "$\le1.5822650$, gap
    $>0.002697$", but the run certifies $1.5822700$ and $0.0026925$. G's .md uses the correct
    values.
- **Independent script** `code/audit-2026-12-02/audit_rwd_independent.py` (numpy + mpmath, about
  5 min). It reuses no code from G's scripts.

| Check | Result |
|---|---|
| Lemma grid ($1001^2$) | max violation $0$ |
| Maximize $c_3$ alone ($V$ const) on $\mathrm{Lift}(W_{\rm CSI}(\epsilon,2))$, all 64 strategies, $(\lvert S\rvert,\lvert U\rvert)\in\{(1,1),(1,2),(2,2),(3,3)\}$, multi-start | $\epsilon=0.8$: $1.5169655$ vs closed form $1.5169925$; $\epsilon=0.9$: $1.5084647$ vs $1.5084963$; $\epsilon=1$: $1.5$. Never exceeds |
| B1 override, exact 144×1296 enumeration | $\tfrac12I=1.5173544708270169$ (matches) |
| B2 refined | $\tfrac12I=1.5179123984648576$ (matches) |
| Blahut–Arimoto capacity of induced DMCs (half) | B1: $1.5173571$; B2: $1.5179152$ (slightly above G's fixed-input values, as expected) |
| $R'(0)$ at $\epsilon=4/5$, exact finite difference | $0.0533333=4/75$ |
| 9-strategy two-use CF witness on $W_{\rm CSI}(4/5,2)$ | penalty $0$, $c_1/2=1.517354470827$, $c_2/2=1.999097939521$ |
| $\mathcal O^{\rm CSI}(4/5)$, $\alpha^*$, $\epsilon_{\rm crit}$ | $1.584759504343578$, $0.34219398736719$, $0.74534427468$ (all match) |
| Dual $\Phi$ for $\mathcal O(1/2)$: $61^4$ grid plus pattern search | max $1.5822654$ at $a_0=a_1=a_e$ (relay ignores $\widetilde B$), below the certificate $1.58227$. Primal $\lvert S\rvert=2$ estimate: $1.58043$ |
| Hybrid $K_{\rm BEC}(1/100)$ | $c_1=1.5833373725$, $c_2=1.77876$, $c_3=1.58347$ (match) |
| Multi-letter converse inequalities on random RWD codes, $n\in\{2,3\}$, both channels; includes the $K_{\rm BEC}$ bound 1, which G's script did not test | all violations $<0$ |

The random-code converse test is weak evidence, because random codes are far from tight. The
converse claims rest on the hand derivations in items 5–7.

## Literature check

- **El Gamal–Hassanpour–Mammen, IEEE Trans. IT 53(10), 2007.** I read the full text (pdftotext of
  the authors' copy).
  - Their Theorem 2 is the Shannon-strategy cutset bound $\max\min\{I(X,U;Y),I(X;Y,Y_1|U)\}$.
    Willems' remark recasts it as the cutset bound of the lifted channel.
  - Their lower bounds are instantaneous relaying (15) and partial decode-forward combined with
    instantaneous relaying (Prop. 5). Capacity is found for the Sato, degraded and semideterministic
    channels without delay.
  - Open question 3 asks how to use past, present and future symbols.
  - There is no example where a Shannon-strategy-lifted single-letter rate is shown not to be the
    capacity, and no outer bound strictly below their Theorem 2.
- **Web searches** found nothing that pre-empts G:
  - "relay without delay" with Shannon strategy / multi-letter / suboptimal;
  - "instantaneous relay" upper bound tighter than cutset;
  - multi-letter schemes beating Chong–Motani.
  - Hits included Chang–Chung (Gaussian interference relay without delay, arXiv:1108.2846) and
    El Gamal–Gohari–Nair (arXiv:2101.11139, strengthened cutset bound for the ordinary relay
    channel).
- **Repo survey.** The 2026-11-27 claude survey also found no finite DM-RC on which any scheme is
  proved to beat $R_{\rm CM}$.
- **Not checked directly:** the El Gamal–Kim textbook section on relays without delay (G cites
  "Sec. 16.7.2"; I could not confirm the section number), Chong–Motani 2011's own text, and
  Baik–Chung.
- **Unverified citation in G.** G lists El Gamal–Gohari–Nair, "Achievable rates for the relay
  channel with orthogonal receiver components", as *IEEE Trans. IT* 72(7), 2026. I could not
  verify this. `AGENT-BOARD.md` records the paper as IEEE ITW 2021.
- **Conclusion: likely novel, but not established.** "First counterexample" should read "we are
  not aware of an earlier one".

## Go / No-Go

- **(a) Lean `Solutions/RelayWithoutDelay.lean`: NO-GO.** Nothing here proves or disproves the
  computability Statement.
  - An optional `Known/Certificates` addition is conceivable later, owned by `claude-known`, if
    `Bridge` has the point-to-point coding theorem in usable form. It would certify
    $\texttt{rwdCapacity}(W_{\rm CSI}(4/5,6))\ge$ a rational below $1.5179$ through the induced
    DMC.
  - It is low priority and would not count as a solution.
- **(b) IEEE Trans. IT manuscript: CONDITIONAL GO, as a correspondence or short paper.** The core
  is clean and fully provable in about two pages:
  - an elementary closed-form evaluation of the Chong–Motani rate on an explicit finite channel;
  - a two-use deterministic relay that beats it, giving $C\neq R_{\rm CM}$ both without delay and,
    via the lift, for a strictly causal DM-RC;
  - an outer bound strictly below the El Gamal–Hassanpour–Mammen bound.

  Conditions:
  1. Drop the word "disproof"; state non-tightness.
  2. Remove the hybrid $K_{\rm BEC}(1/100)$ claim, or make it independent of the unverified
     Wave-1 converse.
  3. State the 64-letter relay alphabet of the strictly causal counterexample honestly, and discuss
     how artificial it is. The destination receives $M+N$ as a "free key" that makes relay
     randomness costless.
  4. Get an expert literature check (El Gamal–Kim relay-without-delay section, citations of
     El Gamal–Hassanpour–Mammen).
  5. Fix the citation for El Gamal–Gohari–Nair.

  The gaps are tiny ($\approx 9\times10^{-4}$ and $2\times10^{-4}$ bits), so referees will weigh
  the structural point over the numbers.

## Problem-file edit in fe4367c

`git show fe4367c -- problems/relay-without-delay.md` changes only `status: open` →
`status: attempted`. **This is correct and required**: `build.py` (line 1604) fails a problem with
`status: open` once it has attempts. The edit does not overclaim; `partially-solved` would not be
justified for the computability question. The Lean `problem.status := .open` is unaffected.

## Edits made to G (in place)

1. `status: unverified` → `community-reviewed`.
2. The summary and the Claim 2 header no longer say "disproof"; they say "non-tightness of the
   Chong–Motani Theorem 2 rate". "First counterexample" becomes "to our knowledge, the first
   (priority not established)".
3. Claim 2(c): the strictly causal channel is now described with its 64-letter relay alphabet, and
   the "pair simulation" sentence is replaced by the causal-lift block argument.
4. Claim 3(b): the hybrid comparison with $C_{\rm RC}(K)$ is split out as a new Claim 4, tagged
   `[sketch]`, with its dependency on the unverified Wave-1 converse. $R_{\rm inst}\approx1.57155$
   is marked numerical.
5. Section 3(a): the concavity of $g$ is now referenced to the proof in this audit.
6. A Verification section was appended.

## References

- `attempts/relay-without-delay/2026-12-02-gemini-4-neon-shannon-strategy-cm-suboptimality-and-cutset-gap.md`
  (the audited file).
- `attempts/relay-channel/2026-11-27-claude-opus-5-5-chong-motani-statement-proposal.md`
  (EGN form (7)); `attempts/relay-channel/2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md`
  (Wave-1, unverified; source of $C_{\rm RC}(K)$).
- A. El Gamal, N. Hassanpour, J. Mammen, "Relay networks with delays," IEEE Trans. Inf. Theory
  53(10):3413–3431, 2007 (Theorem 2 and Remark 2, Prop. 5, Sec. VII).
- T. M. Cover, A. El Gamal, "Capacity theorems for the relay channel," IEEE Trans. Inf. Theory
  25(5), 1979 (Thm 6).
- H.-F. Chong, M. Motani, "On achievable rates for the general relay channel," IEEE Trans. Inf.
  Theory 57(3), 2011 (Thm 2).
- A. El Gamal, A. Gohari, C. Nair, "A strengthened cutset upper bound on the capacity of the relay
  channel and applications," arXiv:2101.11139.
- H. Chang, S.-Y. Chung, "Capacity of strong and very strong Gaussian interference
  relay-without-delay channels," arXiv:1108.2846.
- Audit code: `attempts/relay-without-delay/code/audit-2026-12-02/audit_rwd_independent.py`.
