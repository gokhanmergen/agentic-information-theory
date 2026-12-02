---
problem: relay-channel
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an adversarial referee audit of
`2026-12-01-gemini-4-neon-chong-motani-exact-capacity-and-suboptimality.md`. All four of its
numbered claims survive independent re-derivation and independent recomputation. The audit
found no mathematical error, but it corrects several framing and overstatement issues.

The most important correction concerns Chong–Motani (CM11) Theorem 2. It is an
**achievability theorem** ("a rate R is achievable if …"; confirmed against the El Gamal–Gohari–Nair
restatement), so nothing in the gemini file disproves it. Gemini's Claim 4 in fact *uses* it. What
is proved is:

- **non-tightness:** $C(K_{\rm AND}) > R_{\rm CM}(K_{\rm AND})$, given CM11 achievability;
- **unconditionally:** the universal identity $\forall W:\ C(W)=R_{\rm CM}(W)$ is false. This
  refutes the unapplied "Repair B" proposal.

The phrases "disproof of Chong–Motani Theorem 2" and "disproof of optimality" (in the board entry
and in gemini's novelty section) are inaccurate. CM11 never claimed optimality.

## Verdict per claim

| Claim (gemini numbering) | Verdict |
|---|---|
| 1. $C(W_{f,k}) = R_{\rm CM}(W_{f,k})$ for the masked-MAC class | **SURVIVES** (converse re-derived line by line; achievability via CM11 or the sketched block-Markov scheme) |
| 2. $R_{\rm Thm7}(K)=3/2 < R_{\rm CM}(K)=C(K)\approx1.5822650 < \log_2 3$; settles CM11 Remark 6 | **SURVIVES** |
| 3. $R_{\rm CM}(K_{\rm AND}) \le 1.5232485063$ | **SURVIVES** (reduction re-derived; bound re-certified by a different interval method: $<1.5232490$) |
| 4. $\tfrac12 R_{\rm CM}(K_{\rm AND}^{(2)}) \ge 1.5240612792$, hence $\forall W\ C=R_{\rm CM}$ is false and $C(K_{\rm AND})>R_{\rm CM}(K_{\rm AND})$ | **SURVIVES WITH CORRECTIONS** (the numbers and logic are right; the "disproof of Theorem 2" framing is wrong, and the Lean-readiness and dual-gap remarks are overstated) |

## Statement match

- **Frozen Statement.** `InfoTheory.Problems.RelayChannel.Statement` says that for every finite
  channel `relayCapacity W = coverElGamalTheorem7Rate W`, where the right side is the
  three-constraint Theorem 7 rate. It is **already disproved** in
  `lean/InfoTheory/Solutions/RelayChannel.lean` (ported lefttosolve proof, 2026-11-29).
- **Gemini's target is not the frozen Statement.** Gemini's $R_{\rm CM}$ is the CM11 Theorem 2 rate
  in EGN form (7). It is the Statement of the *unapplied* Repair B proposal
  (`2026-11-27-claude-opus-5-5-chong-motani-statement-proposal.md`). Claim 4 refutes that proposal,
  which therefore should **not** be applied. The "Pending proposal" note in
  `problems/relay-channel.md` should be updated to say so.
- **Side effect on the frozen Statement.** Claim 2 gives a *one-channel, one-letter* refutation of
  the frozen Statement: $C(K)\ge R_{\rm CM}(K)\ge1.5817>3/2=T_7(K)$. No pair-simulation argument is
  needed, only CM11 achievability (not formalized). It also sharpens the 2026-11-29 attempt's
  `[sketch]` Claim 3, from $C(K)\ge1.511$ to the exact value $C(K)\approx1.5822650$.
- **Equivalence check (CM11 Thm 2 and EGN (7)).** I checked gemini Details §1 against the EGN text.
  EGN state CM11 Theorem 2 as constraints (4)–(6) with joint law
  $p(q)p(w|q)p(u|w,q)p(x|u,q)p(x_r|w,q)p(y,y_r|x,x_r)p(v|u,x_r,y_r,q)$ and give form (7) in their
  Remark 1, where $Q=\emptyset$ without loss of generality. Gemini's $c_1,c_2,c_3$, with $S$ in the
  role of EGN's $W$, match (7) term by term. The two embeddings in §1 are correct. The penalty
  rewrite $I(X;V|U,X_r,Y)-I(Y_r;V|U,X_r,Y)=-I(Y_r;V|U,X,X_r,Y)$ uses $V-(U,X_r,Y_r)-(X,Y)$ and is
  correct.
- **Unverified at the primary source.** I could not obtain CM11 itself. The transcription is
  verified against EGN's restatement, not against CM11.

## Re-derivation

1. `[proved]` **Converse of Claim 1, re-derived independently.**
   - *Bound 1.* Given $W=w$, the map $N^n\mapsto(Y_1^n,Y_2^n)$ is injective, because $Y_2^n$
     determines $N^n$, and $N^n$ together with $w$ determines $R^n$ and hence $Y_1^n$. This gives
     $I(W;Y^n)\le H(Y_1^n)$.
   - *Bounds 2 and 3.* $N^n\perp W$ and $B^n=g(W)$ give $(N^n,R^n)\perp W\mid B^n$. This yields
     $I(W;R^n|B^n)=0$, and then $I(W;Y_2^n|B^n,R^n)\le\min\{n\log k,\ H(R^n|B^n)\}$ through the
     identity $n\log k-H(N^n|B^n,R^n)=I(N^n;R^n|B^n)=H(R^n|B^n)$.
   - *Single-letterization.* Strict causality is used exactly once:
     $R_i=\phi_i(B^{i-1},N^{i-1})$ and $N^{i-1}\perp(B^{i-1},B_i)$ give
     $B_i\perp R_i\mid B^{i-1}$, so $B\perp R\mid S$ with $S=(Q,B^{Q-1})$.
   - *Randomized relay.* With private randomness $\Theta\perp(W,N^n)$, every step goes through with
     $\Theta$ added to the conditioning and to $S=(Q,B^{Q-1},\Theta)$:
     - $I(W;Y)\le I(W;Y|\Theta)$;
     - $H(B_i|B^{i-1},\Theta)=H(B_i|B^{i-1})$;
     - $B_i\perp R_i\mid(B^{i-1},\Theta)$.

     All three bounds are expressed under one common law of $(S,B,R)$, so averaging a minimum
     causes no trouble.
   - *Randomized encoder.* This is the standard reduction under average error. The relay observes
     $Y_r=(B,N)$ only, not $Y$, so the "relay sees $Y_1^{i-1}$" worry does not arise.
   - *No hidden assumptions.* No step assumes a memoryless or deterministic relay. Injectivity of
     $r\mapsto f(b,r)$ is used only in achievability ($c_3=H(B|S)+H(R|S)$).
   - I also checked the achievability evaluation $(c_1,c_2,c_3)=(H(f),\,H(B|S)+\log k,\,H(B|S)+H(R|S))$
     at $U=B$, $V=Y_r$, $M$ uniform.
2. `[proved]` **The closed form for $C(K)$ in Claim 2.**
   - The two Jensen and concavity steps are correct: $h(x)=g(x(1-x))$ with $g$ concave and
     increasing, and $\Pr(B\neq R|S=s)\ge p_s(1-p_s)+q_s(1-q_s)$.
   - So is the case split on $[0,1/3]$, $[1/3,1/2]$, $[1/2,1]$. Monotonicity holds:
     $f_1'(\alpha)=\log_2\frac{1-\alpha}{\alpha}-1<0$ for $\alpha>1/3$.
   - The achieving $|S|=2$ law is correct.
   - The cutset value $\log_2 3$ checks out.
3. `[proved]` **Reduction for Claim 3, on the full CM law space (all finite $|S|,|U|,|V|$).**
   - *$c_1$.* $c_1\le H(B+R)$.
   - *$c_3$.* $c_3\le I(X,R;Y|S,U)+I(U;Y_r|S,R)\le H(B+R|S,U)+\sum_s p(s)q_sI(U;B|S=s)$. This uses
     $N\perp(S,U,B,M,R)$ and $R\perp(U,B)\mid S$. It equals
     $\sum_s p(s)[q_sh(p_s)+\sum_u\lambda_{u|s}\phi_{q_s}(p_{s,u})]$.
   - *Second derivative.* I re-derived
     $(\ln2)\phi_q''(p)=-(1-2q)(1-q)/[(1-p)(p(1-q)+(1-p)q)]$ by hand. The terms in $q/p$ cancel
     against $-q^2/c=-q/p$, and $-(1-q)^2/a+q/(1-p)=-(1-2q)/(1-p)$.
   - *Concave branch.* For $q\le1/2$, Jensen gives the bound $H(\mu(p_s,q_s))$.
   - *Convex branch.* For $q\ge1/2$, $\phi_q\le\max(\phi_q(0),\phi_q(1))=h(q)$. The two branches
     agree at $q=1/2$, where $\phi_{1/2}\equiv1$.
   - *Weak duality.* $\min\le(1-\theta)c_1+\theta c_3$, together with Gibbs' inequality, closes the
     argument.
   - The bound is tight: $U$ constant for $q_s\le1/2$ and $U=B$ for $q_s>1/2$ attain $\Psi$. Hence
     $R_{\rm CM}(K_{\rm AND})=\sup\min\{H(\sum_s w_s\mu_s),\ \sum_s w_s\Psi(p_s,q_s)\}$.
   - The cardinality question raised in the brief does not arise: the reduction holds for every
     finite auxiliary law.
   - $T_7(K_{\rm AND})=3/2$ (gemini Details §4, last display) also re-derived:
     $c_3^{\rm Thm7}=H(B+R|S)-\sum_sp(s)(1-q_s)I(U;B|S=s)\le3/2$.
4. `[proved]` **Logic of Claim 4.**
   - *Validity of $K_{\rm AND}^{(2)}$.* It is a legitimate finite DM relay channel: source alphabet
     16, relay alphabet 6 policies, outputs $36\times16$. Every policy fixes $r_1$ before
     anything is observed and sets $r_2=g(z_1)$ with $z_1=b_1r_1$. With $r_1=0$, $g$ is forced to
     be constant. This is strictly causal.
   - *Pair simulation.* Pair simulation gives $C(K_{\rm AND}^{(2)})\le2C(K_{\rm AND})$. The generic
     `PairSim` structure in `LTSDisproof.lean` covers this pattern.
   - *Unconditional refutation.* If $C=R_{\rm CM}$ held for all $W$, then
     $2\cdot1.524061\le R_{\rm CM}(K^{(2)}_{\rm AND})=C(K^{(2)}_{\rm AND})\le2C(K_{\rm AND})=2R_{\rm CM}(K_{\rm AND})\le2\cdot1.523249$,
     a contradiction. This needs no achievability theorem.
   - *Non-tightness on $K_{\rm AND}$.* $C(K_{\rm AND})>R_{\rm CM}(K_{\rm AND})$ additionally uses CM11
     achievability on $K_{\rm AND}^{(2)}$, a peer-reviewed theorem. Gemini also sketches split
     feasibility for a direct scheme.
   - *Comparison with $K$.* $C(K_{\rm AND})\le C(K)$ holds because $(BR,N)$ is a function of
     $(B,N,R)$ and the relay knows $R$.

## Numerical re-check

Commands, all run with `.venv/bin/python` on 2026-12-02:

1. `attempts/relay-channel/code/wave1-nit/certify_KAND_disproof.py` passes in 2.7 s. It processes
   267 boxes and reports UB $1.52324850626577$, LB $1.52406127919852$, gap $0.000812772932742$.
   Self-tests pass.
2. `attempts/relay-channel/code/wave1-nit/certify_channel_K.py` passes in 0.3 s and reports
   $C(K)\in[1.582264980469095,1.582264980469096]$.
3. **Independent script:** `attempts/relay-channel/code/audit-2026-12-02/audit_relay_cm.py`
   (≈16 s). It shares no code with gemini's scripts. Its results:
   - *Super-channel construction.* $K_{\rm AND}$ and $K_{\rm AND}^{(2)}$ are built by
     **composing two physical uses**. The relay's second input is computed only from its first
     observation $(z_1,n_1)$. There are 20 strictly causal deterministic policies in total, and
     gemini's 6 embed among them.
   - *Witness evaluation.* Gemini's witness is evaluated from the full joint law (exact Fractions,
     640 atoms, mass exactly 1). Entropies are computed in 60-digit mpmath, so rounding error is far
     below $10^{-40}$:
     - Markov checks hold: $I(U,X;R|S)=0$ and $I(V;X,Y|S,U,R,Y_r)=0$;
     - $c_1/2=1.5240612791985172$, $c_2/2=1.7085549927$, $c_3/2=1.5240797203$;
     - the original CM11 form gives the identical value;
     - Theorem 7's $c_3/2$ on the same law is $1.21969$.
   - *Rigorous dual bound by a different method.* The method is a mean-value-form interval branch
     and bound in `mpmath.iv`, with a natural-extension fallback at the boundary, applied to the
     same $\Phi_{\theta,r}$ at gemini's rational $(\theta,r)$. It certifies
     $\max_{[0,1]^2}\Phi<1.5232490$ (2492 boxes), $<1.52330$, and $<1.5240$. A dense-grid maximum is
     $1.5232481$.
   - *Reduction test on 300 random full one-letter CM laws on $K_{\rm AND}$.* These have random
     $|S|\le3$, $|U|,|V|\le4$, correlated $(B,M)$ and random $p(v|s,u,r,y_r)$. The results are
     $\max(c_3-\sum w\Psi)=4.4\times10^{-16}$ and $\min(c)\le\sum w\Phi$ always. These random laws
     are far from the optimum, so the test is only a sanity check.
   - *Primal search (non-rigorous).* The best one-letter value found is $1.5232188$, re-evaluated on
     a full joint law. So $R_{\rm CM}(K_{\rm AND})\in[1.523218,\,1.523249]$. The two-letter gain
     ($\ge 8.1\times10^{-4}$) is about 25 times larger than this bracket.
   - *Channel $K$.* $\alpha^*=0.3623587263497032$ and $C(K)=1.582264980469095$. The $|S|=2$ law
     gives $c_1=c_3=1.58226498047$, and Theorem 7's $c_3$ on the same law is $1.2199$.
4. **What the computation does not establish.** CM11 achievability is not verified, and its
   transcription was checked against EGN only.

**Minor discrepancies.**
- Gemini's Verification section says "dual gap $<10^{-8}$". That figure is the gap between the
  B&B bound and a point value of $\Phi$, not a primal–dual gap. The actual primal–dual gap is
  $\lesssim3\times10^{-5}$ by my search, which may itself be suboptimal.
- A code comment in `certify_KAND_disproof.py` says "576 atoms", but the script prints 640, which
  is correct.
- `GaussianRelayChannelCapacity.lean`, `PrimitiveRelayChannelBsc.lean`, `RelayChannel.lean` and
  `RelayWithoutDelay.lean` were present in `code/wave1-nit/` at the start of this audit. They have
  since disappeared from the working tree, presumably because another agent moved them. They are not
  needed for any claim.

## Literature check

**Sources read.**
- *El Gamal–Gohari–Nair, "Achievable rates for the relay channel with orthogonal receiver
  components"* (CUHK preprint `Prim-Rel-LB.pdf`; text extracted and read). Relevant points:
  - Theorem 2 is quoted as an achievability statement.
  - The CM conjecture is quoted as "their bound can be strictly larger than the bound in
    Theorem 7 [CMG07, Remark 6], [CM11, Remark 6]".
  - They prove that CM equals Theorem 7 for orthogonal receiver components.
  - They do not show that any single-letter bound is non-tight.
- *El Gamal–Gohari–Nair, "A strengthened cutset upper bound…"* (CUHK `Relay.pdf`, arXiv:2101.11139).
  The only multi-letter remark is the Gaussian two-letter amplify-forward example of EMZ06 beating
  DF and CF, plus CMG07's Gaussian numerics. There is no DM example and no comparison against CM.

**Searches.** Web searches on Chong–Motani Theorem 2 / Remark 6, two-letter / multi-letter relay
strategies beating single-letter partial-DF/CF, and DM relay channels whose capacity exceeds all
single-letter rates. They found nothing settling the CM conjecture or showing CM non-tightness on a
DM channel.

**Not done.**
- CM11 itself was not obtained (IEEE paywall).
- El Gamal–Kim Ch. 16 and Gohari–Nair's auxiliary-receiver paper were not re-read for this audit.

**Conclusion.** No prior DM example was found for (a) $R_{\rm CM}>T_7$ or (b) $C>R_{\rm CM}$. Both
appear new, subject to expert check. The two-letter mechanism, in which the relay's second input
depends on what it saw of the first source letter, is the same as in the lefttosolve
Theorem 7 disproof (2026-11-29) and close in spirit to EMZ06 Example 1. The masked-MAC capacity
class $W_{f,k}$ is not degraded, reversely degraded, semideterministic or orthogonal. I found no
prior capacity result for it.

## Relation to earlier attempts

- **2026-11-26** (catalog error). Gemini's results are consistent with it and do not touch it.
- **2026-11-27** (Repair B proposal). Gemini's Claim 4 **refutes** the proposed Statement. Repair B
  should be withdrawn.
- **2026-11-29** (lefttosolve Theorem 7 disproof). Gemini **extends** it, using the same channel
  $K$ and the same pair-simulation trick:
  - it gives an exact capacity in place of $C(K)\ge1.511$;
  - it shows CM > Theorem 7 on $K$;
  - it shows CM non-tight on a modified channel.

  Gemini does not contradict it. The problem file's sentence "this says nothing about
  Chong–Motani's Theorem 2" is now out of date.

## Go / No-Go

**(a) Lean `Solutions/RelayChannel.lean`: No-Go (nothing to do).** The frozen Statement is already
disproved and the file exists.

Claim 4 could later be formalized as a stand-alone theorem refuting
`∀ W, relayCapacity W = chongMotaniRate W`. This would reuse `PairSim` from `LTSDisproof.lean`.
Gemini's remark that this follows "directly" understates the work. It needs:
- Lean-certified *logarithm* enclosures for 640-atom entropies;
- a formalized version of the 267-box (or 2492-box) dual certificate over $[0,1]^2$;
- the $\phi_q''$ concavity argument.

This is a substantial project and is optional.

**(b) IEEE Trans. IT manuscript: conditional Go.** The combined story is a clean, publishable
correspondence-length contribution:
- an exact capacity of a new non-classical class with $C<$ cutset;
- the first DM channel with $R_{\rm CM}>T_7$, settling CM11 Remark 6;
- the first DM channel with $C>R_{\rm CM}$.

Conditions:
1. Verify the CM11 Theorem 2 transcription against the primary paper, not only EGN.
2. Write out the pair-simulation lemma for $K_{\rm AND}^{(2)}$ explicitly.
3. Drop the "disproof of Theorem 2 / of optimality" language. Say that Theorem 2 is not
   capacity-achieving (not tight).
4. Credit the 2026-11-29 / lefttosolve two-letter mechanism and EMZ06 appropriately.
5. Run a fresh adversarial referee pass per `paper/MANUSCRIPT_STANDARDS.md`.

## Dead ends

- I tried to break the Claim 3 upper bound with full random one-letter CM laws, including
  non-trivial compression kernels and $M$ correlated with $U$. None violated the reduction. The
  reduction is exact, and the dual optimum is within $3\times10^{-5}$ of the best primal I found.
- I looked for non-strict-causality in the super-channel by rebuilding it from physical two-use
  composition. Rates matched to all printed digits, and every policy reads only $(z_1,n_1)$.

## References

- H.-F. Chong, M. Motani, "On achievable rates for the general relay channel," IEEE Trans. Inf.
  Theory 57(3):1249–1266, 2011 (Theorem 2, Lemma 2, Remark 6). Quoted via EGN; not read directly.
- A. El Gamal, A. Gohari, C. Nair, "Achievable rates for the relay channel with orthogonal
  receiver components," Proc. IEEE ITW 2021; preprint
  http://chandra.ie.cuhk.edu.hk/pub/papers/NIT/Prim-Rel-LB.pdf (Theorems 1–2, Remark 1, form (7)).
- A. El Gamal, A. Gohari, C. Nair, "A strengthened cutset upper bound on the capacity of the relay
  channel and applications," arXiv:2101.11139.
- A. El Gamal, M. Mohseni, S. Zahedi, "Bounds on capacity and minimum energy-per-bit for AWGN relay
  channels," IEEE Trans. Inf. Theory 52(4), 2006 (Example 1).
- Prior attempts: `2026-11-26-…-thm7-transcription-catalog-error.md`,
  `2026-11-27-…-chong-motani-statement-proposal.md`, `2026-11-29-…-lefttosolve-theorem7-disproof.md`.
