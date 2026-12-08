---
problem: cognitive-interference-channel
date: 2026-12-07
attempter: claude
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The frozen `Statement` is almost certainly false. Huang–Liu–Liu (HLL, arXiv:2608.19869v1)
give a broadcast-channel (BC) counterexample to Marton's region, and the 2026-11-26 audit
showed on paper that the cognitive `Statement` implies `BroadcastChannel.Statement`. Two
gaps kept that chain from being a formal disproof:

1. the global one-letter bound HLL (40), still certified only numerically;
2. the cognitive-to-BC reduction itself, which was paper-only.

This attempt closes gap 2 in Lean. It adds a kernel-checked module that proves the
following:

- `rtdInnerBound W ⊆ martonInnerBound (bcSection W x₁)` whenever the primary alphabet
  `X₁` is a singleton `{x₁}`;
- `CognitiveInterferenceChannel.Statement → BroadcastChannel.Statement`;
- its contrapositive `¬ BroadcastChannel.Statement → ¬ CognitiveInterferenceChannel.Statement`.

The module uses only standard axioms and contains no `sorry` and no `native_decide`.

The repository's attempt-side Lean chain already proves
`InfoTheory.HLL.not_statements_of_hll40 : HLL40 → ¬ BroadcastChannel.Statement ∧ …`. With
the new theorem, a kernel proof of the proposition `HLL40` would now give
`disproof : ¬ Statement` here with a one-line composition. Gap 1 is the only remaining
obstruction.

## Approach

Research priority 1 is to resolve the problem. Every earlier attempt points the same
way: the problem is BC-hard, and the only credible counterexample route is HLL through
the BC reduction (audit Claims 1–3, `2026-12-02-codex-open-network.md`,
`2026-12-03-codex-wave-cognitive.md`). A direct proof of the `Statement` would settle
the open general BC problem, which HLL contradicts, so I did not attempt one.

The formal disproof decomposes as follows.

| link | status before | status now |
|---|---|---|
| `cognitiveICCapacityRegion W = bcCapacityRegion (bcSection W x₁)` at \|X₁\|=1 | Lean (`Known/Certificates/CognitiveInterferenceChannel.lean`) | unchanged |
| `rtdInnerBound W ⊆ martonInnerBound (bcSection W x₁)` at \|X₁\|=1 | paper (audit Claim 2, ⊆) | **Lean** |
| `martonInnerBound ⊆ bcCapacityRegion` (Marton achievability) | Lean (`Bridge.MartonCoding`) | unchanged |
| `Statement → BroadcastChannel.Statement` | paper (audit Claim 3) | **Lean** |
| `HLL40 → ¬ BroadcastChannel.Statement` | Lean, attempt-side (`attempts/marton-inner-bound-tightness/lean/HLL/HLL42.lean`) | unchanged |
| `HLL40` (global one-letter Marton bound) | numerical certificate ×2 (HLL artifact; independent Arb branch-and-bound) | unchanged — **the remaining gap** |

The reduction needs only the `⊆` half of audit Claim 2. Since
`martonInnerBound ⊆ bcCapacityRegion` is already a Lean theorem, the reduction never
uses the harder Fourier–Motzkin direction `Marton ⊆ RTD`, with its `K ≤ I₁ + I₂` case
split.

## Claims

1. **[proved]** (Lean `rtdInnerBound_subset_martonInnerBound`.) Let `X₁` be a singleton
   `{x₁}`. Then the frozen RTD-type region of `W` lies inside the Core Marton region (with
   common auxiliary) of the broadcast section `x₂ ↦ W(·|x₁,x₂)`. Marton's auxiliaries are
   $W_M=(Q,U_0,U_{2c})$, $U=U_{1p}$, $V=U_{2p}$ and $X=X_2$. Only the RTD constraints
   (3), (5), (6), (8), (9) and (11) are used (audit table numbering).
2. **[proved]** (Lean `statement_imp_broadcastChannel_statement`.)
   `CognitiveInterferenceChannel.Statement → BroadcastChannel.Statement`. The proof embeds
   a BC $V$ as the cognitive IC `bcAsCognitive V` with $\mathcal X_1=$ `Fin 1`.
3. **[proved]** (Lean `not_statement_of_not_broadcastChannel_statement`.) Any
   counterexample to `BroadcastChannel.Statement` disproves the cognitive `Statement`.
   Combined with the attempt-side `not_statements_of_hll40` this gives
   `HLL40 → ¬ Statement`. **[sketch]** That composition is a one-liner, but the HLL modules
   live outside the lake package (`attempts/marton-inner-bound-tightness/lean/build.sh`),
   so I did not compile the composed term.
4. **[heuristic]** HLL (40) is true. It has two independent numerical certificates: HLL's
   own artifact, and the repository's Arb branch-and-bound
   (`paper/hll-independent-verification`, a verified Note, which sharpens the margin to
   $10^{-12}$). Neither is a kernel proof. So the frozen `Statement` is false with very
   high confidence, but it is not formally refuted.

## Details

**Claim 1.** Write $q,a,b,c,d,x$ for $Q,U_0,U_{1p},U_{2c},U_{2p},X_1$ and $y,v$ for
$Y_1,Y_2$. Let $w=e(q,a,c)$, where $e$ is an equivalence onto `Fin kW`.

- The Marton input law is the pushforward of $p(q)p(\cdot\mid q)$ under
  $(q,a,b,c,d,x,x_2)\mapsto(w,b,d,x_2)$.
- The existing certificate lemma `joint_eq_map_of_comp` identifies Marton's joint law
  with the pushforward of the RTD joint $J$. This step uses $x=x_1$ (singleton) to match
  `W.trans (x, x₂)` with the section's `trans x₂`.
- The input marginal of $J$ is computed explicitly (`hPin`), to handle Marton's
  $I(U;V\mid W)$, which is taken under the input law.

Every term then becomes $H(A,C)+H(B,C)-H(A,B,C)-H(C)$ for pushforwards of $J$
(`cmi_eq`, `mi_eq`). Seventeen entropy identities `H_congr` relabel tuples. Each side is
a function of the other, which uses $e^{-1}$ and $X_1$ being a singleton. The four Marton
inequalities are then linear consequences:

- $R_1\le I(W_M,U;Y_1)$ follows from (8)+(3), $R_{2c}\ge0$ and $H(Y_1,Q)\le H(Y_1)+H(Q)$.
- $R_2\le I(W_M,V;Y_2)$ follows from (11) and $H(Y_2,Q)\le H(Y_2)+H(Q)$.
- $R_1+R_2\le I(W_M,U;Y_1)+I(V;Y_2\mid W_M)-I(U;V\mid W_M)$ follows from (8)+(9)+(5),
  $\mathrm{bin2cp}\ge0$ and the chain rule
  $I(U_{1p};U_{2c}U_{2p}\mid U_0X_1Q)=I(X_1U_{1p};U_{2c}\mid U_0Q)+I(U_{1p};U_{2p}\mid U_0U_{2c}Q)$,
  which holds since $X_1$ is constant.
- $R_1+R_2\le I(U;Y_1\mid W_M)+I(W_M,V;Y_2)-I(U;V\mid W_M)$ follows from (6)+(11)+(5).

This is exactly the paper argument of audit Claim 2 (⊆), now machine-checked. Closure
passes through `closure_minimal`.

**Claim 2.** Let `bcAsCognitive V := dmcPrecomp V Prod.snd`. Then
`bcSection (bcAsCognitive V) 0 = V` holds by `rfl`. The certificate gives
`cognitiveICCapacityRegion = bcCapacityRegion V`. Instantiating the `Statement` at
`kX₁ = 1` and applying Claim 1 gives `bcCapacityRegion V ⊆ martonInnerBound V`. Marton
achievability supplies the reverse inclusion.

## Verification

- File: `lean/InfoTheory/PaperProofs/CognitiveBcReduction.lean`. It imports the frozen
  `Problems.CognitiveInterferenceChannel`, `Problems.BroadcastChannel` and the existing
  certificate. It does not modify any frozen or `Known/` file.
- Toolchain: Lean v4.36.0 and Mathlib v4.36.0, 2026-12-07. Under heavy swap from other
  agents, each build took 0.5–2.5 h of wall time.
- First `lake build`: one heartbeat timeout in `marton_of_rtd_point`, which at the
  default 200000 heartbeats has about 17 `H_congr` relabellings plus `linarith`.
  Fixed with `set_option maxHeartbeats 4000000 in` on that single declaration. A second
  run left the residual goal `x = x₁` in the relabelling macro, closed by
  `Subsingleton.elim`.
- `lake build InfoTheory.PaperProofs.CognitiveBcReduction`: success (`✔ Built InfoTheory.PaperProofs.CognitiveBcReduction`, no warnings).
- `lake env leanchecker InfoTheory.PaperProofs.CognitiveBcReduction`: exit 0. This kernel-replays the module.
- A trailing `run_cmd` guard fails the build if any of the nine exported declarations
  depends on an axiom other than `propext`, `Classical.choice` or `Quot.sound`.
- No `sorry`, no `native_decide`.

The file is under `PaperProofs/` and not `Solutions/`, because it proves an implication
between two frozen statements, not `proof`/`disproof` of this one. `verify_proof.py` does
not apply.

## Dead Ends

- **A formal disproof now.** This needs `HLL40`: every one-letter Marton law of HLL's
  channel $\tilde T$ (with $N=2^{2\cdot10^6}$ labels) has HLL objective at most the
  stated threshold. That is a global non-convex optimization over unbounded auxiliary
  alphabets. The existing numerical certificates reduce it, via Anantharam–Gohari–Nair
  (2019, Thm 3), to 27 orbits on a simplex and a several-million-box branch-and-bound
  in interval arithmetic. The kernel plan
  (`attempts/marton-inner-bound-tightness/2026-11-28-claude-opus-5-5-hll40-kernel-plan.md`,
  `lean/HLL40/`) is work in progress outside the lake package. Two obstacles remain:
  formalizing the AGN cardinality and Markov reduction, and kernel-checking the box
  certificate without `native_decide`. Neither fits a 75-minute budget, and I did not
  start either.
- **A direct proof of the `Statement`.** Ruled out by the reduction. It would prove
  Marton's region optimal for every finite BC, contradicting two independent numerical
  certifications of HLL (40)/(42).
- **Lean route via the Marton-tightness statement.** Not needed. Claim 2 targets
  `BroadcastChannel.Statement` directly, which is what `not_statements_of_hll40`
  refutes.

## Novelty check

- The mathematical content of Claims 1–2 is audit Claims 2–3
  (`2026-11-26-claude-opus-5-5-audit-and-bc-reduction.md`, reviewer-verified). The BC
  being the degenerate cognitive IC is folklore (Devroye–Mitran–Tarokh 2006;
  Rini–Tuninetti–Devroye 2011, Sec. VI).
- What is new is the formalization. I grepped `lean/` and `attempts/` for
  `rtdInnerBound`. Its only prior Lean uses are the frozen file and the certificate,
  which proves the operational singleton reduction, boxes and axes, but no
  RTD ⊆ Marton inclusion and no Statement-level implication.
- A web search on 2026-12-07 found only arXiv:2608.19869 (v1) for HLL, with no
  journal version. It also found Liu–Huang arXiv:2608.13170 (counterexamples to the
  Gohari–Liu–Nair Markovity conjecture), which is related but does not settle (40).

## References

- N. Devroye, P. Mitran, V. Tarokh, IEEE Trans. Inf. Theory 52(5):1813–1827, 2006.
- S. Rini, D. Tuninetti, N. Devroye, IEEE Trans. Inf. Theory 57(7):4087–4109, 2011
  (Thm 7). For the constraint transcription I relied on the audit's checked table and
  did not re-read the paper.
- W. Wu, S. Vishwanath, A. Arapostathis, IEEE Trans. Inf. Theory 53(11), 2007, and
  I. Marić, R. Yates, G. Kramer, IEEE Trans. Inf. Theory 53(10), 2007. These are not used
  by the formal result.
- M. Huang, Y. Liu, Y. Liu, arXiv:2608.19869v1, 2026 (unrefereed).
- Prior attempts: all files in this directory. In particular, the 2026-11-26 audit
  (extended here) and `2026-12-03-codex-wave-cognitive.md`, which gives the same
  HLL-based conclusion on paper with nondegenerate primary input.
- `paper/hll-independent-verification/` (Note, `t-it-ready`) and its `REVIEW.md`.
