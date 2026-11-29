---
problem: marton-inner-bound-tightness
date: 2026-11-28
attempter: claude
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This file is a plan for a kernel-checked Lean disproof based on Huang–Liu–Liu [HLL,
arXiv:2608.19869v1], together with its first step, which is done. The step reduces both frozen
statements to two closed numerical facts about HLL's explicit channel $\tilde T$. The Lean
theorem is

```lean
theorem InfoTheory.HLL.not_statements_of_hll_facts (h40 : HLL40) (h42 : HLL42) :
    ¬ InfoTheory.Problems.BroadcastChannel.Statement ∧
      ¬ InfoTheory.Problems.MartonInnerBoundTightness.Statement
```

Here `HLL40` and `HLL42` are HLL's eqs. (40) and (42), slightly weakened:
- **`HLL40`**: every single-letter Marton law of $\tilde T$ has HLL functional $\le0.3008427$ nats.
- **`HLL42`**: some law of $\tilde T^{\otimes2}$ has HLL functional $\ge0.6016855$ nats.

The theorem compiles with the standard axioms only, and `leanchecker` passes. All the glue
between the two facts and `¬ Statement` is proved:
- Marton's coding theorem on $\tilde T^{\otimes2}$, taken from the existing Bridge theorem;
- blocking $\tilde T^{\otimes2}$ codes into $\tilde T$ codes, with padding and sub-codes;
- moving the alphabets onto the `Fin` types of the frozen statements;
- the chain rule and the closure arguments.

What remains is to prove `HLL40` and `HLL42` in Lean. `HLL42` is finite and symbolic, an
estimated 1.5–2.5 months. `HLL40` needs the Anantharam–Gohari–Nair cardinality theorem and a
branch-and-bound certificate in Lean, an estimated 3–6 months, and is the bottleneck.

## Approach

### Which frozen statement to target

There are two candidates.
- `BroadcastChannel.Statement` says `bcCapacityRegion W = martonInnerBound W` for every finite
  `W`. It is stated on the Core objects.
- `MartonInnerBoundTightness.Statement` says `bcCommonCapacityRegion W = martonCommonInnerBound W`.
  It uses the module's own common-message definitions.

**`BroadcastChannel` is the most direct target.** Three reasons:
- `Bridge.martonInnerBound_subset_bcCapacityRegion` is stated for exactly its objects.
- The certificate's `statement_iff_converse` already isolates the converse as the whole content.
- No bridging between definitions is needed.

The common-message statement costs only two small lemmas more, both proved here:
- `mem_bcCommonCapacityRegion_of_mem`: private-message codes are common-message codes with
  $M_0=1$.
- `sum_le_of_mem_martonCommonInnerBound`: its two sum-rate constraints are verbatim those of
  `martonInnerBound`.

So the theorem disproves both statements at once.

### Shape of the reduction

We followed the SDPI precedent, `not_statement_of_sdpiKLAt_ex_le` (c8019d1, closed in 32fe7ff).
First reduce `¬ Statement` to explicit numerical facts with all the glue proved. Then close the
facts separately.

The mathematical chain is Claim 7 of `2026-11-27-claude-opus-5-5-lifting-verification.md`
(the transfer):
1. Two-letter Marton coding on $\tilde T^{\otimes2}$ achieves a rate pair with
   $R_1+R_2=M_{\tilde T^{\otimes2}}(P)$.
2. Halving gives a point of $\mathcal C(\tilde T)$ with $R_1+R_2=\tfrac12M_{\tilde T^{\otimes2}}(P)$.
3. Every point of Marton's region satisfies $R_1+R_2\le M_{\tilde T}$.
4. These are incompatible when $M_{\tilde T^{\otimes2}}(P)>2M_{\tilde T}$.

Every step except the two numbers is now formal.

## Claims

All Lean claims are in `attempts/marton-inner-bound-tightness/lean/HLL/`, namespace
`InfoTheory.HLL`.

1. **[proved]** (Lean; generic capacity form) `not_statements_of_capacity_gap`. Let `W` be any
   finite DMBC, and suppose
   - every law with `Fin` auxiliaries has `martonSumRate W P ≤ c`, and
   - some `r ∈ bcCapacityRegion W` has `c < r.1 + r.2`.

   Then both frozen statements are false.
2. **[proved]** (Lean; `k`-letter form) `not_statements_of_kLetter_gap`. The second hypothesis can
   be replaced by: some `r ∈ bcCapacityRegion (bcPow W k)` has `k·c < r.1 + r.2`, with `k ≥ 1`.
3. **[proved]** (Lean; law form) `not_statements_of_law_gap`. Suppose
   - every single-letter law has `hllMarton W P ≤ c`, with `c ≥ 0`, and
   - some law of `bcPow W k` has `hllMarton (bcPow W k) P > k·c`, with auxiliaries in arbitrary
     finite types.

   Then both statements are false. Here `hllMarton` is HLL's functional (2),
   $\min\{I(W;Y_1),I(W;Y_2)\}+I(U;Y_1|W)+I(V;Y_2|W)-I(U;V|W)$, in bits.
4. **[proved]** (Lean; HLL instance) `not_statements_of_hll_facts : HLL40 → HLL42 → ¬ BC.Statement ∧ ¬ MIBT.Statement`.
   The channel `hllT` is defined in `HLL/Channel.lean`. Its parts:
   - the base channel (14)–(15), with conditionally independent outputs;
   - the receiver-revealed mixture of §II-A, with shaping components for the inputs $0,1$;
   - weights (32);
   - $N=2^{2\cdot10^6}$ labels.

   The two hypotheses are:
   ```lean
   def HLL40 : Prop := ∀ (kW kU kV : ℕ) (P : ProbDist (Fin kW × Fin kU × Fin kV × (Fin 3 × Fin hllN))),
       Real.log 2 * hllMarton hllT P ≤ 3008427 / 10 ^ 7
   def HLL42 : Prop := ∃ (A B C : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C)
       (P : ProbDist (A × B × C × (Fin 2 → Fin 3 × Fin hllN))),
       6016855 / 10 ^ 7 ≤ Real.log 2 * hllMarton (bcPow hllT 2) P
   ```
5. **[proved]** (Lean; operational glue, `HLL/Blocking.lean`)
   - `HasBCCode.subcode`: message sets can be shrunk without increasing the average joint
     error, by cyclic-window averaging.
   - `HasBCCode.succ` and `HasBCCode.pad`: padding with dummy input symbols.
   - `HasBCCode.of_bcPow`: a length-$m$ code for `bcPow W k` is a length-$mk$ code for `W`.
   - `isBCAchievable_of_bcPow` and `mem_bcCapacityRegion_of_bcPow`: if
     $r\in\mathcal C(W^{\otimes k})$ then $r/k\in\mathcal C(W)$, for all blocklengths, including
     those not divisible by $k$.
   - `bcCapacityRegion_subset_relabel`: invariance under relabelling of alphabets.
   - `isBCCommonAchievable_of_isBCAchievable` and `mem_bcCommonCapacityRegion_of_mem`: the
     embedding with $R_0=0$.
6. **[proved]** (Lean; Marton glue, `HLL/MartonGlue.lean`)
   - `martonSumRate_eq_hllMarton`: the chain rule.
   - `sum_le_of_mem_martonInnerBound` and `sum_le_of_mem_martonCommonInnerBound`: a uniform
     functional bound gives a sum-rate bound on the closed regions.
   - `exists_mem_martonInnerBound`: a law gives a region point with $R_1+R_2=$ the functional.
   - `hllMarton_relabel` and `martonSumRate_relabel`: invariance under bijective relabelling of
     all six alphabets.
7. **[proved]** (not formal; computer-assisted, in the cited attempt files) `HLL40` and `HLL42`
   are true.
   - The Arb re-certification gives $M_{\tilde T}\le0.3008418660991544625389$ nats, below
     $0.3008427$ with slack $8.3\times10^{-7}$.
   - It gives $M_{\tilde T^{\otimes2}}\ge0.6016856143239416436287$ nats, above $0.6016855$ with
     slack $1.1\times10^{-7}$.
   - These come from Claims 5 and 7 of `2026-11-27-claude-opus-5-5-lifting-verification.md`,
     and from Claim 2 of `2026-11-27-claude-opus-5-5-independent-certificate.md`.
   - The trust base is AGN 2019 Thm 3 (cited), Arb, and our branch-and-bound code. HLL's own
     printed values are stronger than both constants used here.

   Neither fact is proved in Lean. **Combined with Claim 4, this is the HLL disproof, with all
   non-numerical glue machine-checked.**

## Details

### 1. What compiled

Lean 4.36.0 and Mathlib v4.36.0, the repository's pinned toolchain. The modules are compiled
with `lean -R attempts/marton-inner-bound-tightness/lean -o …` in dependency order:
- `HLL.Blocking` (555 lines) imports `InfoTheory.Core` and
  `InfoTheory.Problems.MartonInnerBoundTightness`.
- `HLL.MartonGlue` (424 lines) imports `InfoTheory.Bridge.MartonCoding`.
- `HLL.Channel` (148 lines) imports `InfoTheory.Core`.
- `HLL.Reduction` (194 lines).

Each compiles with no errors, no warnings and no `sorry`. The end of `Reduction.lean` prints:

```
'InfoTheory.HLL.not_statements_of_hll_facts' depends on axioms: [propext, Classical.choice, Quot.sound]
'InfoTheory.HLL.not_statements_of_law_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'InfoTheory.HLL.not_statements_of_capacity_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`leanchecker HLL.Blocking HLL.MartonGlue HLL.Channel HLL.Reduction` replays all four modules
through the kernel with exit status 0.

To reproduce, run `sh attempts/marton-inner-bound-tightness/lean/build.sh`. It needs
`InfoTheory.Bridge.MartonCoding` in the lake cache, built with
`cd lean && lake build InfoTheory.Bridge.MartonCoding`, which takes about 45 s. Nothing is wired
into CI or into `lean/InfoTheory/Solutions/`.

### 2. Design choices that keep the hypotheses weak and concrete

- **The constants are weakened.** HLL print $0.30084186609915448$ for (40) and
  $0.60168561432394163$ for (42). Our certified values beat these by only about $10^{-17}$.
  - A Lean proof at that precision would need logarithms to about 19 digits.
  - The reduction needs only $2c_1<c_2$. We use $c_1=0.3008427$ and $c_2=0.6016855$, with
    $2c_1=0.6016854$.
  - That leaves $8.3\times10^{-7}$ of slack for the hard one-letter side and $1.1\times10^{-7}$
    for the finite two-letter side. Raising $c_1$ and lowering $c_2$ only weakens the hypotheses.
- **`HLL40` quantifies only over `Fin` auxiliaries.** That is all `martonInnerBound` needs.
- **`HLL42` is existential over auxiliaries in arbitrary finite types.** HLL's lifted law has
  $\tilde W=(W,K_1,K_2)$ with $K_\ell\in$ `Fin hllN`. The relabelling to `Fin` is proved.
- **Units.** `hllMarton` is in bits, because Core uses `log2`. The hypotheses multiply by `Real.log 2`
  to match HLL's nats.
- **The base joint.** HLL give only the marginals $T_{Y|X},T_{Z|X}$. We take the product joint.
  - Every quantity in `HLL40` and `HLL42` depends only on the marginals.
  - The capacity side uses Marton achievability, which holds for every joint. So nothing
    depends on this choice.
- **`hllN = 2 ^ 2000000` is never evaluated.** The generic theorems are polymorphic in the
  alphabets, and the instance only substitutes types. The input alphabet of the `Fin` copy is
  `Fin (Fintype.card (Fin 3 × Fin hllN))`.

### 3. The remaining chain, lemma by lemma

Notation: $T$ is `hllBase`, $\tilde T$ is `hllT`, and $p^*$ is HLL (16). All the analytic steps
are proved on paper in the 2026-11-27 lifting-verification file (Details §1–§5). The numbers are
certified in Arb there and in the independent-certificate file.

```
¬BC.Statement ∧ ¬MIBT.Statement
└─ not_statements_of_hll_facts                                   DONE (this file)
   ├─ HLL42  (two-letter, ≥ 0.6016855 nats)                      OPEN — finite, symbolic
   │  ├─ L42a  lifting lower bound (HLL (51)–(52))               general info theory
   │  ├─ L42b  explicit base law P*: marginals = p*, M_{T⊗2}(P*) ≥ γ'   certified numerics
   │  └─ L42c  I(U;V|W) ≤ log 4, arithmetic                      routine
   └─ HLL40  (one-letter, ≤ 0.3008427 nats)                      OPEN — hard
      ├─ L40a  mixture upper bound (HLL (9)–(12))                general info theory
      ├─ L40b  dual bound (HLL (24)): B_T ≤ τ ⇒ M_T(p) ≤ f_τ(p)   general info theory
      ├─ L40c  B_T ≤ τ  (global one-letter bound)                HARD
      │  ├─ L40c-i   AGN 2019 Thm 3 reduction                    research-level formalization
      │  └─ L40c-ii  interval branch-and-bound certificate        large certified computation
      ├─ L40d  sup_p Φ ≤ Φ(p*) + range ∇Φ(p*)  (Lemma B)         convex analysis + numerics
      └─ L40e  Φ(p*) + ε ≤ 0.3008427 nats                         certified numerics
```

**HLL42** is the two-letter lower bound. It is finite: no unbounded auxiliaries are involved.

- **L42a. Lifting lower bound (general).** Let $T$ be a finite DMBC on `Fin d`, with weights
  $\lambda,\delta$, map $\iota$ and $N$ labels. Let $P^*$ be a law of $(W,U,V,X_1,X_2)$ for
  $T^{\otimes2}$, with coordinate marginals $q_1,q_2$.
  - *Lifted law.* Take $K_1,K_2$ i.i.d. uniform on `Fin N`, independent of $P^*$. Set
    $\tilde W=(W,K_1,K_2)$ and $\tilde X_\ell=(X_\ell,K_\ell)$.
  - *Claim.* In bits,
    $M_{\tilde T^{\otimes2}}(\tilde P)\ge\lambda^2M_{T^{\otimes2}}(P^*)+\log_2N\sum_i\delta_i(q_1(\iota i)+q_2(\iota i))-(1-\lambda^2)I(U;V|W)$.
  - *Ingredients:*
    - (i) **The disjoint-mixture lemma.** Suppose the output reveals a selector $Q$ that is
      independent of the input side. Then every mutual and conditional mutual information is the
      $\pi_Q$-average of the per-selector ones. This lemma is reusable, and L40a needs it too.
    - (ii) The 9 selector pairs: the $(0,0)$ case is the base functional, the mixed cases give a
      label credit, and the both-shaping case also gives a label credit.
    - (iii) The label credit: $I(K;G_i(X,K))=q(i)\log_2N$, with $H(\mathrm{Unif}(N))=\log_2N$.
    - (iv) $\min$ handled through $M=\min(L_0,L_1)$.
  - *Status.* Proved on paper (§4 of the lifting-verification file). Nothing of it is in Lean yet.
  - **Estimate: 3–6 weeks.**
- **L42b. Explicit base law (finite).** This is HLL's Appendix-A law with $W=(Q,W_c)$,
  $|\mathcal U|=|\mathcal V|=4$, input `Fin 2 → Fin 3`.
  - Both coordinate marginals are exactly $p^*$. This is exact rational arithmetic, routine.
  - In nats, `Real.log 2 * hllMarton (bcPow hllBase 2) P* ≥ γ' := 0.18330448`. That leaves
    $1.1\times10^{-7}$ of slack against the certified $0.1833045943\ldots$.
  - This needs certified logarithm bounds for a few hundred rational arguments, to about
    $10^{-10}$. In Lean the tools are interval bounds from Mathlib's `Real.log` series lemmas and
    `norm_num`, split over several files to keep elaboration short.
  - **Estimate: 2–4 weeks**, mostly mechanical.
- **L42c. Assembly.** Three inputs:
  - $I(U;V|W)\le\log_2|\mathcal U|=2$, by `condMutualInfo ≤ condEntropy ≤ log2 card`. Bridge has
    `condEntropy_le_log2_card`.
  - $\log_2N=2\cdot10^6$ exactly.
  - The rational arithmetic
    $\lambda^2\gamma'+2\ln2\cdot2\cdot10^6\sum_j\delta_jp^*_j-(1-\lambda^2)\ln4\ge0.6016855$, which
    needs $\ln2$ to about $10^{-9}$.

  **Estimate: 2–4 days.**

**HLL40** is the one-letter upper bound, over all finite auxiliaries.

- **L40a. Mixture upper bound (general).** For every law $P$ of $\tilde T$,
  $M_{\tilde T}(P)\le\lambda M_T(P_{WUVX})+\sum_i\delta_i[h_2(p_{\iota i})+p_{\iota i}\log_2N]$.
  - *Ingredients:*
    - identity (10), which is the disjoint-mixture lemma again;
    - (11), $M_G(P)=I(W,U,V;G)-I(U;V|W,G)\le H(G)$ for a common deterministic output;
    - (9), $H(G_i)\le h_2(p_i)+p_i\log_2N$.
  - **Estimate: 2–4 weeks**, sharing the mixture lemma with L42a.
- **L40b. Dual bound (general).** Suppose $G_T(P_{UVX})\le\tau$ for all finite $U,V$. Then every
  law satisfies $M_T(P)\le\alpha H_p(Y)+\bar\alpha H_p(Z)+\tau-a\cdot p$. The proof decomposes
  over $W=w$ (Details §1 of the lifting-verification file). **Estimate: 1–2 weeks.**
- **L40c. The global one-letter bound $B_T\le\tau$.** This is the bottleneck. Our slack allows
  any $\tau\le G_T(19)+5\times10^{-7}+8.3\times10^{-7}/\lambda$, roughly $G_T(19)+1.3\times10^{-6}$.
  - **L40c-i. The AGN 2019 Thm 3 reduction.** Some maximiser has $|\mathcal U|+|\mathcal V|\le|\mathcal X|+1$
    and $X=f(U,V)$.
    - The determinism half has the two-line convexity proof of independent-cert Claim 1(b).
    - The cardinality half uses AGN's perturbation argument (their Lemma 1 and Prop. 3). It is a
      genuine research-level formalization, with no Mathlib or repository support.
    - **Estimate: 1–3 months; high risk.**
    - No easier substitute is known. The classical support lemma bounds $|\mathcal W|$, not
      $(|\mathcal U|,|\mathcal V|)$, and the Gohari–Anantharam bounds are also perturbation-based.
  - **L40c-ii. Branch-and-bound in Lean.** The domain is 27 orbit maps on the closed 3-simplex,
    plus two branches on the 2-simplex.
    - Our Python certificate uses about 2.5M boxes at $T_5$ (406 s, `bnb_T5.out`), with tangent
      and chord bounds of $\mp t\ln t$ and exact linear forms.
    - A Lean version must be kernel-checkable without `native_decide`, since only the three
      standard axioms are allowed.
    - So it needs a verified checker over exact rationals whose run fits in kernel reduction
      (`decide`, with GMP-accelerated `Nat`), plus certified rational bounds on $\ln$.
    - At 2.5M boxes this is beyond what kernel reduction is known to handle here. It needs
      certificate compression: higher-order local bounds, larger boxes using the extra slack,
      and symmetry.
    - **Estimate: 1–2 months of engineering**, with feasibility unproven.
- **L40d. Lemma B.** Three parts:
  - concavity of $p\mapsto H(T^\top p)$ on the simplex, from `Bridge.shannonEntropy_concave`
    (MethodOfTypes);
  - the tangent (supergradient) inequality for a concave function differentiable at $p^*$;
  - the gradient range $\varepsilon$ at $p^*$. With our slack, any $\varepsilon\le$ about
    $10^{-7}$ suffices, much easier than HLL's $1.85\times10^{-17}$.

  **Estimate: 2–3 weeks.**
- **L40e. Numerics at $p^*$.** This is $\lambda f_\tau(p^*)+\sum_j\delta_j[h_2(p^*_j)+p^*_j\ln N]+\varepsilon\le0.3008427$ nats.
  It needs a few dozen certified logarithms. **Estimate: about 1 week.**

**Final packaging.** Once `HLL40` and `HLL42` are proved:
- move `HLL/*.lean` into the package, for example under `lean/InfoTheory/Solutions/HLL/`;
- add `Solutions/BroadcastChannel.lean` and `Solutions/MartonInnerBoundTightness.lean`, each with
  `theorem disproof : ¬ Statement`;
- run `scripts/verify_proof.py --verify` for each.

**Estimate: 1–2 days.** The cognitive-IC statement (claimed-resolved via HLL) would also need
the specialisation $|\mathcal X_1|=1$ of its operational and RTD definitions to the BC. That is
not scoped here.

**What already existed and was reused:**
- `Bridge.martonInnerBound_subset_bcCapacityRegion` and `Bridge.martonJoint` (MartonCoding);
- `mutualInfo_nonneg`, `condMutualInfo_nonneg`, `map_comp_eq`, `shannonEntropy_map_equiv` and
  `shannonEntropy_swap` (Bridge);
- the cardinality bound `condEntropy_le_log2_card` and `shannonEntropy_concave`, available for
  L42c and L40d.

The chain rule and the injective-relabelling lemmas are private or absent in Bridge, so short
copies are proved in `MartonGlue.lean` under `InfoTheory.HLL` names. They do not collide with
`Known`/`Bridge` names, since the files are outside the package.

**Total estimate:**
- `HLL42`: about 1.5–2.5 months;
- `HLL40`: about 3–6 months, dominated by L40c, with real risk in L40c-i and L40c-ii.

The recommended order is L42a (with the disjoint-mixture lemma), then L42b and L42c, which closes
`HLL42` and leaves `HLL40` as the only hypothesis. Then L40a, L40b, L40d and L40e. L40c last.

## Verification

- **The reduction.** `lean` compiles all four modules cleanly; `#print axioms` gives the output
  in Details §1; `leanchecker` exits 0. Commands and toolchain are in Details §1. The run was
  2026-11-28, on a worktree branch of the main repository.
- **The hypotheses are faithful to HLL.** Checked by reading:
  - `hllT` matches §II-A and (30)–(35) as restated in §3 and §5 of the lifting-verification file;
  - the decimals of (14), (15) and (32) are identical to `code/independent-cert/model.py` and
    `code/lifting/lifted_instance_arb.py`;
  - `hllMarton` is HLL (2), and `martonSumRate_eq_hllMarton` proves it equals the min of the two
    sum-rate constraints of the Core `martonInnerBound`;
  - this check is a reading, not a proof: there is no formal link between `hllT` and HLL's PDF.
- **No vacuity, in either direction.**
  - `HLL40` and `HLL42` are believed true (Claim 7), so the theorem is not vacuously conditional.
  - The conclusion is not assumed: neither hypothesis mentions capacity regions or the
    statements.
- **Not checked.** No second party has reviewed these Lean files. Lean accepting them guarantees
  only the stated implication.

## Dead ends

- **HLL's printed constants as hypotheses** (first draft). This compiled, but it leaves
  $1.7\times10^{-17}$ and $1.4\times10^{-17}$ of slack. That would force about 19-digit
  logarithms in any Lean proof of the hypotheses. The constants were weakened as in Details §2.
- **Leaving the operational blocking lemma as a hypothesis.** It would be general, not
  concrete, so it was proved instead: Claim 5, about 550 lines. Two points needed care:
  - odd blocklengths, handled by padding;
  - message counts $\max(1,\lfloor2^{nR}\rfloor)$, handled by sub-codes chosen by cyclic-window
    averaging, a 15-line proof that avoids random selection.

## References

- M. Huang, Y. Liu, Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver
  broadcast channel," arXiv:2608.19869v1, 2026. Eqs. (2), (9)–(12), (14)–(16), (24), (30)–(35),
  (40), (42), (51)–(52), App. A.
- V. Anantharam, A. Gohari, C. Nair, IEEE TIT 65(3):1361–1371, 2019, Thm 3.
- K. Marton, IEEE TIT 25(3):306–311, 1979; El Gamal–Kim, *Network Information Theory*, Thm 8.3.
- Prior attempts in this folder:
  - `2026-11-26-claude-opus-5-5-hll-counterexample-audit.md`;
  - `2026-11-27-claude-opus-5-5-independent-certificate.md`, whose Claims 1–4 are the sources for
    L40c and L42b;
  - `2026-11-27-claude-opus-5-5-lifting-verification.md`, whose Claims 1–7 are the paper proofs
    of L40a, L40b, L40d, L42a and the transfer formalized here.
- Repository: `lean/InfoTheory/Bridge/MartonCoding.lean`, and
  `lean/InfoTheory/Known/Certificates/BroadcastChannel.lean` (`statement_iff_converse`).
- The SDPI precedent: `lean/InfoTheory/Solutions/SdpiKlVsChisqEquality.lean` and its history
  (c8019d1, 32fe7ff).
