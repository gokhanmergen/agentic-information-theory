---
problem: channel-simulation-permutation-invariant
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-12-01-gemini-4-neon-type-covering-resolution.md`: `verified`.** The Lean proof checks against a frozen `Statement` that matches the conjecture Polyanskiy and Wu actually state. The informal argument is correct. The result is genuinely settled.

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

One caveat on weight: the resolution is short. It is the classical Csiszár–Körner combinatorial type-covering lemma plus one trick: the encoder uses private randomness to sample the *joint type* from its true conditional law. The answer is new as a resolution of a stated textbook conjecture, but it is not deep. Any write-up should present it as an elementary corollary of type covering, not as a new technique.

This audit reviews `2026-12-01-gemini-4-neon-type-covering-resolution.md`.

## Lean check

```
$ leanlock.sh python3 scripts/verify_proof.py --verify channel-simulation-permutation-invariant
VERIFIED channel-simulation-permutation-invariant: OK proof of InfoTheory.Problems.ChannelSimulationPermutationInvariant.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
$ leanlock.sh python3 scripts/verify_proof.py --check-lock
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
```

- The run was on 2026-12-01 at commit `5e84f4b`; the Problems and Solutions files were clean in the working tree.
- I grepped `Solutions/ChannelSimulationPermutationInvariant.lean` (1111 lines) for `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`, `macro`, `elab`, `syntax`, `run_cmd` and `#eval`. There were no hits.

## Faithfulness

**What the source says.** Polyanskiy & Wu, *Information Theory: From Coding to Learning* (CUP 2024). I read the author-hosted draft `itbook-export.pdf` (dated 16 Aug 2024).

- §25.2* (pp. 497–502) sets up the game: Alice sees $A^n\sim P_A^{\otimes n}$, sends $W\in[2^{nR}]$, and Bob outputs $\hat B^n$.
- On p. 502 they ask for $\sup_F|P_{A^n\hat B^n}(F)-P^{\otimes n}_{AB}(F)|\to0$ over permutation-invariant $F$. They write: "We conjecture, however, that nevertheless the rate $R=I(A;B)$ should be sufficient to achieve also this stronger requirement."
- The contrast they draw is with §25.3* (Cuff's Theorem 25.8, rate $C(A;B)$ without common randomness). So "no common randomness" is the intended regime.

**Frozen `Statement`.** It quantifies over all finite $P$ on `Fin kA × Fin kB` ($k_A,k_B\ge1$) and all real $R>$ `mutualInfo P`, with $M=\max(1,\lfloor2^{nR}\rfloor)$. It uses a stochastic encoder and a stochastic decoder with no shared randomness. The bound $|Q(F)-P^{\otimes n}(F)|\le\varepsilon$ is required uniformly over `Finset`s $F$ that are invariant under simultaneous coordinate permutations. Checks:

- **Units.** `mutualInfo` is in bits (`Core/Entropy.lean`, $H(X)+H(Y)-H(X,Y)$ with $\log_2$), which matches $2^{nR}$. A nats/bits mismatch would have made the statement false, not vacuous. It is not present.
- **No junk values.** $F$ ranges over all subsets of a finite type, and `simJoint` is a genuine pmf (its `sum_one` is proved).
- **No weakened quantifiers.** The order $\forall\varepsilon\,\exists N\,\forall n\ge N\,\exists(\mathrm{enc},\mathrm{dec})\,\forall F$ is exactly what the conjecture asks.
- **Strict rate.** The statement uses $R>I(A;B)$ rather than $R=I(A;B)$. This is the standard reading.
- **Encoder randomness.** The formalization allows private randomness at the encoder. That is the standard no-common-randomness model (Cuff 2013, and P&W Thm 25.8). P&W's text does not say explicitly whether the encoder may randomize.
  - Remark `[sketch]`: the answer is the same for a deterministic encoder. Given its type $t_A$, $A^n$ is uniform on $T(t_A)$, which has exponentially many elements. A deterministic quantile map from $T(t_A)$ to the polynomially many joint types $t$ reproduces $P(\hat P_{A^nB^n}=t\mid t_A)$ up to an additive error $\le|\mathcal P_n(\mathcal A\times\mathcal B)|/|T(t_A)|$ per type. The total weight of small type classes vanishes unless $P_A$ is degenerate, and then $I(A;B)=0$. So the encoder-randomness choice in the formalization is harmless.

**Is it a real literature problem?** Yes. It is an explicitly stated conjecture in a 2024 textbook, so it is not a catalog invention. It is a soft one: a one-sentence conjecture in a starred section.

## Proof check

I re-derived each step of the informal argument.

1. **Orbits are joint type classes.** Two pairs are in the same simultaneous $S_n$-orbit iff they have the same joint type, so a permutation-invariant $F$ is a union of joint type classes $T(t)$. Suppose $q(t)\ge p(t)$ for all $t\in\mathcal G$, where both $q$ and $p$ sum to 1. Then for every union $\mathcal F$ of classes, $|q(\mathcal F)-p(\mathcal F)|\le p(\mathcal G^c)$: the $p-q$ direction is bounded on $\mathcal F\setminus\mathcal G$, and the $q-p$ direction follows by complementation. Correct.
2. **Size of conditional type classes.** $|T(t)|=|T(t_A)|\,|T_t(a^n)|$ by transitivity of $S_n$ on $T(t_A)$. Combined with $|T(t)|\ge(n+1)^{-|A||B|}2^{nH(t)}$ and $|T(t_A)|\le2^{nH(t_A)}$, $|T(t_B)|\le2^{nH(t_B)}$, this gives $|T_t(a^n)|/|T(t_B)|\ge(n+1)^{-|A||B|}2^{-nI(t)}$. Correct.
3. **Union bound.**
   - Inputs: $|U|\le(n+1)^{|A||B|}|A|^n$, $p\ge(n+1)^{-|A||B|}2^{-n(I+\delta/2)}$, and $m=\lceil2^{n(I+3\delta/4)}\rceil$.
   - Then $|U|(1-p)^m\le\exp\big(O(n)-(n+1)^{-|A||B|}2^{n\delta/4}\big)<1$ eventually. This is the doubly exponential covering, i.e. Csiszár–Körner type covering.
   - The disjoint union over the $\le(n+1)^{|B|}$ marginal types fits in $\lfloor2^{nR}\rfloor$. Correct.
4. **Encoder.** Alice samples $B'^n\sim P_{B|A}^{\otimes n}(\cdot\mid a^n)$ and sends an index whose codeword has *exactly* the joint type $\hat P_{a^n,B'^n}$ whenever that type is in $\mathcal G$. This makes $Q(T(t))\ge P^{\otimes n}(T(t))$ for $t\in\mathcal G$; in fact equality holds up to the fallback mass. The Sanov/Pinsker tail then gives $p(\mathcal G^c)\le\varepsilon$. Correct.
5. **Zero-probability symbols.** The convention $P_{B|A}(\cdot|a)=\delta_0$ when $P_A(a)=0$ only matters on $P_A^{\otimes n}$-null sequences. Correct.

The Lean file formalizes exactly this route: `permInv_abs_sum_le_of_type_ge`, `condTypeClass_card_ge`, `exists_covering_codebook`, then `proof`.

## Novelty and literature

Where I looked:

- **P&W pp. 497–503 (read directly).** On p. 499 they cite the "original version of the covering lemma [111]" (Csiszár–Körner) as the combinatorial, finite-alphabet statement. That lemma is the engine of this proof.
- **Kontoyiannis–Zhang (IEEE T-IT 48(8), 2002).** Read for the companion problem; not relevant here.
- **Web searches.** I searched for "permutation invariant" plus channel synthesis or simulation without common randomness, joint type and total variation. Hits were Cuff, *Distributed channel synthesis* (arXiv:1208.4415); Yu–Tan, *Exact channel synthesis* (arXiv:1810.13246) and its 2024–2026 follow-ups (arXiv:2401.16707, 2609.24120, 2608.26012); and arXiv:1305.5901. None of them addresses fooling permutation-invariant testers at rate $I(A;B)$ without common randomness.

I found no prior resolution. The mechanism is not new, though:

- Exact-type type covering is textbook Csiszár–Körner. I am citing it from memory and from P&W's pointer to [111]; I did not re-read Csiszár–Körner for this audit.
- Sampling the joint type from its true law is a one-line observation.

So the problem was open as stated, but the resolution is routine once the right reduction is seen.

## Recommended changes

1. **Problem file.** Keep `status: solved` / `formal_status: proved`.
   - Add one sentence to "What is known": the proof is an elementary corollary of the Csiszár–Körner type-covering lemma, and the conjecture is a one-line remark in P&W §25.2*, p. 502.
   - Add the remark above that a deterministic encoder also suffices (`[sketch]`).
2. **Gemini attempt file.** Its status can move to `community-reviewed` with this audit cited. The label `full-solution-claim` is accurate.
   - Soften the novelty paragraph: the claim of a "doubly-exponential type-covering argument" should say this *is* the classical Csiszár–Körner covering lemma.
3. **Manuscript.** If one is drafted, a short correspondence or technical-note scope is right. It must credit the type-covering lemma as the main tool.
