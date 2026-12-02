---
problem: binary-multiplier-two-way-channel
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

The attempt has two parts, one for each side of the gap.

**Upper side.** I give a computer-assisted proof that the catalog constant
`bmcHWParallelChannelBound` (the Hekstra–Willems bound with an adaptive parallel channel, in
the closed form of the problem file) satisfies
**0.64628315 ≤ C_HW ≤ 0.64628316** (Claims 1–2). Until now the value 0.64628 rested on floating-point
optimisation only, both in the literature as far as I can tell and in this folder. The upper
half also certifies that the known |U| = 3 optimiser is globally optimal to within 1e-8, for
every |U|.

**Lower side.** I evaluate Shannon's n-th derived-channel inner bound for the BMC exactly
(Claim 3): random coding over independent n-step adaptive strategies. I certify the symmetric
rates of explicit rational policies for n = 3, …, 7 and n = 10 (Claim 4). The best is
**0.6231009 (n = 10)**. This is above Schalkwijk 1982 (0.61914) and the directed-information
value 0.6191, but **well below the record 0.63072**. Two stationary "clockless" variants do
essentially nothing (Claim 7). **Neither record moves**: the bounds remain
0.63072 ≤ C_sym ≤ 0.64628. The gap is now pinned to the HW side at 1e-8 precision.

## Approach

*Upper side.* The 2026-11-26 survey reproduced 0.6462832 with a primal optimiser and a grid
dual, and its reviewer noted that neither is rigorous. The certificate file
`lean/InfoTheory/Known/Certificates/BinaryMultiplierTwoWayChannel.lean` lists the numerical
value of the right-hand side as "not certified". The HW functional is a sup of a min of four
terms. A Lagrangian relaxation with one weight and one tangent plane reduces it to the maximum
of an explicit function g(α, β) on the unit square. I certify that maximum with interval
branch and bound, using second-order (mean-value form) enclosures near the maximisers. The
matching lower bound is an exact-rational evaluation at the |U| = 3 point.

*Lower side.* The task brief suggested Shannon strategies of depth k with exact rate
evaluation. The 2026-11-30 dead end (its Claim 6) already showed that inputs which are
independent Bernoulli functions of a finite output state collapse to Shannon's inner bound.
The class that remains is inputs that also depend on the terminal's **own past inputs**, i.e.
general causally conditioned laws p(x_{1,t} | x_1^{t-1}, y^{t-1}). In a block of n uses these
are exactly Shannon's derived-channel strategies, and the rate has a closed finite form
(Claim 3). I optimised it with exact gradients and certified the results in interval
arithmetic.

## Claims

1. **[proved]** (computer-assisted; the duality step is proved below, the box computation is
   in `code/derived-channel-and-hw-certificate/hw_dual_certificate_upper.py`)
   `bmcHWParallelChannelBound ≤ 16157079/25000000 = 0.64628316`. Consequently, given the
   published Hekstra–Willems converse (as stated in Bloemen 1996, Thm 6.3 and Table 6.2),
   C_sym(BMC) ≤ 0.64628316.
2. **[proved]** (computer-assisted; `hw_primal_certificate_lower.py`)
   `bmcHWParallelChannelBound ≥ 0.64628315`. It is attained by the explicit rational |U| = 3
   point w = (w₀, 1−2w₀, w₀), α = (a₀, a₁, b₀), β = (b₀, a₁, a₀), where
   w₀ = 0.16435154, a₀ = 0.96851812, b₀ = 0.39816344, a₁ = 0.71026383. The certified term
   values are r₁ = r₂ ∈ [0.646283152959, 0.646283152960] and O₁ = O₂ ≈ 0.646283153964. With
   Claim 1, this point is within 1e-8 of the global supremum over all |U|.
3. **[proved]** *Exact rate of block Shannon strategies on the BMC.* Fix n. Let each terminal
   use a behavioural policy p_i(t, hᵢ) = P(X_{i,t}=1 | hᵢ), where hᵢ is its own in-block
   history of observations (x_{i,s}, y_s), s < t. Then the pair
   R₁ = (1/n) Σ_t E[ X_{2,t} · h(A_t) ] and R₂ = (1/n) Σ_t E[ X_{1,t} · h(B_t) ]
   is achievable, where A_t = P(X_{1,t}=1 | X₂^{t-1}, Y^{t-1}) and
   B_t = P(X_{2,t}=1 | X₁^{t-1}, Y^{t-1}). Here R₁ = (1/n) I(S₁; Yⁿ | S₂), with Sᵢ the induced
   random strategies. A symmetric policy gives R₁ = R₂.
4. **[proved]** (computer-assisted; `derived_channel_certify.py`, rational policies stored as
   JSON) The following symmetric rates are achievable on the BMC (certified lower bounds,
   12 digits):

   | n | certified symmetric rate | policy file |
   |---|---|---|
   | 1 | 0.616948643 (Shannon inner bound) | — |
   | 3 | 0.619644797931 | `policy_n3.json` |
   | 4 | 0.620647819919 | `policy_n4.json` |
   | 5 | 0.622199697424 | `policy_n5.json` |
   | 6 | 0.622324352656 | `policy_n6.json` |
   | 7 | 0.623033530197 | `policy_n7.json` |
   | 10 | **0.623100952781** | `policy_n10.json` |

   So C_sym ≥ 0.6231009 by a plain random-coding scheme with 10-step strategies. This is
   **not** a new lower bound: it is below Schalkwijk 1983 (0.63056) and
   Schalkwijk–Meeuwissen–Bloemen (0.63072).
5. **[heuristic]** The 2nd derived channel gives nothing beyond Shannon's inner bound. Its
   best value found is 0.6169486 (8 random starts, asymmetric policies; exact objective, local
   optimiser).
6. **[heuristic]** The optimal 3-step policy is Schalkwijk's 1982 "intermediate transmission"
   rediscovered by the optimiser. At t = 1 each terminal sends 1 with probability 0.672.
   - After Y = 1 the terminals return to the i.i.d. value 0.7035.
   - After Y = 0, the terminal that sent 0 (and so learned nothing) sends 1 with probability
     0.948. The terminal that sent 1 (and so learned that the other sent 0) sends 1 with
     probability 0.352.
   - Several step-3 entries are deterministic (0 or 1).
7. **[heuristic]** *Clockless stationary schemes gain almost nothing.* In these schemes the
   input depends on the last k local observations, with no block clock. The best found
   directed-information lower bound L_m (defined in Details 7) is 0.6171080 for k = 3
   (symmetric, m = 5); at the same policy, m = 7 gives the float sandwich
   0.6171231 ≤ rate ≤ 0.6171238. For k = 2 (asymmetric, m = 6) it is 0.6169565. For k = 1, 2 symmetric,
   every start converged to the i.i.d. point 0.6169486. All values are floats and the
   optimisation is local.
8. **[heuristic]** *Dead end for the record.* The local optima of unstructured block policies
   grow slowly with n: +0.0062 from n = 1 to n = 10. The landscape is very rugged: for n = 6,
   90 random starts produced spreads of about 5e-4, and warm starts stall. An n = 12 run
   warm-started from n = 10 had not improved on 0.62310 when I stopped. I see no evidence that
   this route reaches 0.6307 at any n that can be enumerated (4^{n−1} joint paths).

## Details

### 1. Proof of Claim 1

Fix λ ∈ [0, 1] and t₀ ∈ (0, 1). For any feasible (k, w, α, β) of the Lean set, write
r₁, O₁ = P₂h(P₁₁/P₂), r₂, O₂ = P₁h(P₁₁/P₁) for its four terms.

(a) min{r₁, O₁, r₂, O₂} ≤ (λ/2)(r₁ + r₂) + ((1−λ)/2)(O₁ + O₂), because the weights are
nonnegative and sum to 1.

(b) φ(P, c) = P·h(c/P) on {0 ≤ c ≤ P} is concave and 1-homogeneous. Its tangent plane along
the ray c/P = t₀ is c₁P + c₂c, with c₁ = h(t₀) − t₀h′(t₀) = −log₂(1−t₀) and
c₂ = h′(t₀) = log₂((1−t₀)/t₀). Hence O₁ ≤ c₁P₂ + c₂P₁₁ and O₂ ≤ c₁P₁ + c₂P₁₁. This includes
Lean's P₂ = 0 convention, where both sides are 0.

(c) r₁ + r₂ = Σ_u w_u(ρ₁ + ρ₂)(α_u, β_u), and P₁, P₂, P₁₁ are linear in w. Therefore every
element of the set is ≤ Σ_u w_u g(α_u, β_u) ≤ max_{[0,1]²} g, where

g(a, b) = (λ/2)(ρ₁ + ρ₂)(a, b) + ((1−λ)/2)[c₁(a + b) + 2c₂ab],

ρ₁(a, b) = b·h(a) + (1−b)[h((1−a)(1−p)) − (1−a)h(p)],

ρ₂(a, b) = a·h(b) + (1−a)[h((1−b)p) − (1−b)h(p)],

p = a(1−b)/((1−a)b + a(1−b)).

(d) Corner boxes. On boxes where (1−a)b + a(1−b) may vanish (near (0,0) and (1,1), including
Lean's junk value p = 0), I use ρ₁ ≤ h(a) and ρ₂ ≤ h(b). These hold for every p ∈ [0,1],
because the bracket in ρ₁ is I(X₁; B | X₂ = 0) ≤ H(X₁) = h(a) for X₁ ~ Bern(a) passed through
the parallel channel, and b·h(a) + (1−b)·h(a) = h(a). The same argument applies to ρ₂.

(e) With λ = 29060299/10⁸ and t₀ = 66353023/10⁸, branch and bound proves
max g ≤ 16157079/25000000.

- Boxes come from exact quartering of [0,1]², so the leaves cover the square by construction.
- On each box the bound is the minimum of two enclosures. One is the natural interval
  extension, with h evaluated through its monotone pieces, which is tight. The other is the
  mean-value form g(c) + ∇g(box)·(x − c), with ∇g(box) from forward-mode automatic
  differentiation over intervals. The mean-value form is used only when every argument of h
  and h′ stays strictly inside (0, 1) and the denominator stays positive, so g is C¹ on the
  box.
- Phase 1 searches with outward-rounded float intervals; its log₂ is padded by 4 ulps and is
  used only for the search.
- Phase 2 re-proves the bound on **every** leaf (13 117 leaves, minimum width 3.05e-5) with
  `mpmath.iv` at 80 bits. A leaf fails unless its rigorous upper bound is ≤ the target. The
  largest rigorous leaf bound is 0.646283159968.

All four certified quantities sit in the sSup set, or bound every element of it. Hence
`bmcHWParallelChannelBound ≤ 0.64628316`. ∎

A tighter target of 0.64628316 at the coarser multipliers (0.290603, 0.66353) **fails**
(the script reports the offending box). So the certificate is close to the true dual value,
and the dual is tight against the primal of Claim 2 to about 7e-9.

### 2. Claim 2

The script evaluates the Lean closed form at the stated rational point. It uses exact
rational p (Lean's `hwCrossover`; all denominators are positive) and `mpmath.iv` at 120 bits
for every h. The minimum of the four certified lower endpoints is 0.646283152959658.

### 3. Proof of Claim 3

*Achievability.* The derived channel K⁽ⁿ⁾ has inputs Sᵢ (deterministic strategies
x_{i,t} = s_{i,t}(y^{t−1})) and outputs Yⁿ at both ends. Shannon's (1961) inner bound applied
to K⁽ⁿ⁾ with independent inputs S₁ ⊥ S₂ gives the rate pair
((1/n)I(S₁; Yⁿ | S₂), (1/n)I(S₂; Yⁿ | S₁)), achievable on the BMC by coding over blocks.

A behavioural policy is realised by a random strategy. Draw independent coins
C(t, h) ~ Bern(p₁(t, h)) and set x_{1,t} = C(t, h_{1,t}), where h_{1,t} is computed
recursively from y^{t−1}. This is Kuhn's equivalence, and it gives the same joint law of
(X₁ⁿ, X₂ⁿ, Yⁿ).

*Identity.* Y is a function of (S₁, S₂). So
I(S₁; Yⁿ | S₂) = H(Yⁿ | S₂) = Σ_t H(Y_t | Y^{t−1}, S₂). Given (Y^{t−1} = y, S₂ = s₂), the
posterior of S₁ is ∝ P(s₁)·1[y is consistent with (s₁, s₂)]. Consistency depends on s₂ only
through x₂^{t−1}, which is a function of (s₂, y). Hence
law(X_{1,t} | Y^{t−1}, S₂) = law(X_{1,t} | Y^{t−1}, X₂^{t−1}). X_{2,t} is a function of
(S₂, Y^{t−1}), and Y_t = X_{1,t}X_{2,t}, so

H(Y_t | Y^{t−1}, S₂) = E[X_{2,t} h(A_t)].

The same argument gives R₂. If p₁ = p₂, the map that swaps the terminals preserves the joint
law, so R₁ = R₂. ∎

*Check.* `derived_channel_crosscheck.py` (A) enumerates all 16 × 16 deterministic 2-step
strategies for a random policy and computes H(Y² | S₂) literally. It matches
Σ_t H(Y_t | Y^{t−1}, X₂^t) to 1e-12 (1.142313961489 for terminal 1 and 0.608133911651 for
terminal 2, unnormalised). Part (B) recomputes the
n = 3 and n = 7 rates from dictionary marginals of the full joint law. This shares no code
with the certifier, and it reproduces 0.619644797931 and 0.623033530197.

### 4. Claim 4

`derived_channel_certify.py` reads a policy with entries num/10⁶. It propagates every joint
path probability as an `mpmath.iv` interval at 100 bits, and groups paths by each terminal's
observation history. For each class it adds the lower end of Q·h(N/D), where Q is the
class's probability that the other terminal sends 1, N/D is A_t, and h is lower-bounded at an
endpoint of the clipped interval (h is concave). Classes where A_t is exactly 0 or 1 contribute
[0, tiny] automatically. The policies came from the following runs:

- n = 3: `derived_channel_opt.py 3 2 200 sym`.
- n = 4: `derived_channel_opt.py 4 2 100 sym`.
- n = 5: `derived_channel_opt.py 5 4 200 sym`.
- n = 6: `derived_channel_opt.py 6 2 30 sym`.
- n = 7: `derived_channel_opt.py 7 3 16 sym`.
- n = 10: `derived_channel_warmstart.py best_n5_sym_s4.npy 5 10 restart 0 3 0.3 w10.npy`,
  then `derived_channel_warmstart.py w10.npy 10 10 iid 1 6 0.5 w10b.npy`.

Each was then rounded with `export_policy.py <npy> n 1000000`. The certifier only needs the
stored JSON files; the optimiser runs are recorded for provenance.

### 5–6. Claims 5–6

`derived_channel_opt.py 2 0 8 asym` returns 0.6169486429 (the inner bound is 0.6169486432).
The n = 3 policy table was printed from `best_n3_sym_s2.npy`. Its first entries in
`policy_n3.json` (denominator 10⁶) are 672341 (t = 1), then 948214, 352048, 703535 (t = 2
after the observations x = 0, (x, y) = (1, 0), (1, 1)); among the nine t = 3 entries are
999999, 1000000, 12 and 0.

### 7. Claim 7

For the joint chain of the last-k input pairs, the script `stationary_markov_opt.py`
computes two bounds under the stationary law:

- L_m = H(Y_t | W_{t−m}, X₂ from t−m+1 to t, Y from t−m+1 to t−1), where W is the full joint
  window. This is ≤ the true directed-information rate: the extra conditioning collapses to
  W_{t−m} by the Markov property.
- U_m, with less conditioning, which is ≥ the rate.

That L_m is achievable needs a stationary-start or Cesàro argument for an irreducible chain.
L_m is linear in the law of W_{t−m}, so the block average converges. I only sketch this,
which is one reason Claim 7 is tagged heuristic.

### 8. Claim 8

Best local optima found:

| n | best |
|---|---|
| 3 | 0.6196448 |
| 4 | 0.6206478 |
| 5 | 0.6221997 |
| 6 | 0.6223244 |
| 7 | 0.6230335 |
| 8 | 0.6223546 (warm start, worse than n = 7, i.e. an optimisation failure) |
| 10 | 0.6231010 |

From run to run, n = 6 gave 0.62171–0.62232. The non-monotonicity in n (R_{km} ≥ R_m always
holds by concatenation) shows the optimiser, not the scheme class, is the bottleneck. Even
so, the distance to 0.63072 (about 0.0076) is larger than the entire gain from n = 1 to n = 10.

## Verification

- `run_all.sh` reruns everything: both HW certificates, the multiplier search, certification
  of all six policies, the independent cross-check, the n = 2 and n = 3 optimisers, and both
  stationary-scheme optimisers. I ran it twice from clean shells
  (`env -i HOME=$HOME PATH=/opt/homebrew/bin:/usr/bin:/bin /bin/sh run_all.sh`). The outputs
  are `code/derived-channel-and-hw-certificate/run_1.log` and `run_2.log`, and the key
  numbers are identical in both. Environment: repo `.venv` python 3.14 (mpmath 1.4.1,
  numpy 2.5.1) for the certificates; Homebrew python 3.14 (numpy 2.4.4, scipy 1.17.1) for the
  optimisers. Runtime is a few minutes per run.
- Consistency checks:
  - The float dual optimum (λ, t₀) = (0.29060299, 0.66353023) gives 0.6462831536849, equal to
    the primal 0.6462831536721 to 1.3e-11. This also confirms the survey's 0.6462832 and the
    reviewer's dual check.
  - The certified enclosure [0.64628315, 0.64628316] contains both.
  - The certified derived-channel rates agree with the float optimiser values to 1e-9; the
    difference is the rounding of policies to 1e-6.
- Not checked: the Hekstra–Willems converse itself (HW 1989 not accessed). Claim 1 bounds the
  catalog's closed-form functional; it transfers to C_sym only through the published
  theorem, as the survey file already notes. I did not attempt a Lean port. The branch and
  bound (13k boxes, transcendental functions) is a candidate for a later certificate in
  `Known/Certificates/`, which this attempt may not edit.

## Dead ends

- **Unstructured block Shannon strategies toward the record (Claim 8).** Exact, certified, and
  optimised with exact gradients, they reach only 0.62310 at n = 10. The obstruction is
  twofold. The optimisation landscape over 3^n-sized policy tables is extremely rugged.
  And the schemes that achieve 0.6306 and above (Schalkwijk 1983, SMB 1995) use unbounded
  recursion: bootstrapping, where the unresolved residual information of one round is
  Slepian–Wolf compressed and re-sent by the scheme itself. A single fixed-length random-coding
  block can only imitate that with enormous n. A structured parametrisation (rounds,
  resolution products, re-sending a compressed residual) would be needed. I did not get to it.
- **Clockless stationary finite-memory strategies (Claim 7).** These have no common clock, so
  the terminals cannot synchronise "rounds". The best found gain over the inner bound is
  about 1.7e-4 (k = 3). This complements the 2026-11-30 Claim 6, which treated output-only memory.
- **Renewal rounds that end at the first Y = 1** (scratch experiment, not kept). The rate was
  0.6200507 at depth 6 against 0.62232 for a fixed n = 6 block. Ending the round at Y = 1
  discards the chance to resolve earlier X₂ = 0 ambiguities later in the round.
- **Tightening the HW certificate below 0.64628316 at the coarser multipliers** fails, which
  is expected (Details 1). A target closer to 0.646283154 would need multipliers to about 10
  digits. That adds nothing.

## Novelty check

Searches (Dec 2026, web search):

- "binary multiplying channel" with "derived channel", "Shannon strategies", "directed
  information", "Markov strategies" and 2020–2026 bounds;
- `"converse establishing the capacity region of the binary multiplying channel"`.

I found no published numerical evaluation of Shannon's n-th derived-channel inner bound for
the BMC. I also found no rigorous (interval) certification of the Hekstra–Willems value
0.64628. The sources the earlier attempts read (Bloemen 1996, the Tandon–Ulukus 2007 abstract,
Kim 2012) quote it only as a decimal; I have not read HW 1989 itself. Sabag–Permuter
(Allerton 2018) evaluate their region with the input distribution of Schalkwijk's 1982 scheme
(abstract), which is a different single-letter construction.

**Flag for a future survey.** A search engine lists a Kluwer 1988 chapter attributed to
J. P. M. Schalkwijk, "The capacity region of the binary multiplying channel — a converse",
doi:10.1007/978-94-009-2794-0_12. I could **not** read it (Springer paywall/redirect). Later
sources available to the earlier attempts, Bloemen 1996 and Kim 2012, still treat C_sym as
open with the gap [0.63072, 0.64628]. So whatever that chapter claims was evidently not
accepted as settling the problem. Someone with access should check it.

## References

- `attempts/binary-multiplier-two-way-channel/2026-11-26-claude-opus-5-5-db-catalog-error-survey.md`:
  closed form of the HW bound (Claim 4 there), float primal and dual 0.6462832. Claims 1–2
  here make that value rigorous.
- `attempts/binary-multiplier-two-way-channel/2026-11-30-claude-opus-5-5-nonbinary-parallel-channel-dead-end.md`:
  non-binary parallel channels. Its Claim 6 (output-only finite-state inputs collapse to
  Shannon's inner bound) is extended here by Claims 3–4 and 7.
- C. E. Shannon, "Two-way communication channels," Proc. 4th Berkeley Symp., vol. 1,
  pp. 611–644, 1961 (inner bound; derived channels and their convergence to the capacity
  region).
- G. Kramer, "Capacity results for the discrete memoryless network," IEEE Trans. Inf. Theory,
  vol. 49, no. 1, pp. 4–21, 2003 (directed-information form of strategy-based rates; context
  only).
- J. P. M. Schalkwijk, IEEE Trans. Inf. Theory 28(1):107–110, 1982; 29(3):445–448, 1983.
- J. P. M. Schalkwijk, H. B. Meeuwissen, A. H. A. Bloemen, Tijdschrift van het NERG 60(3),
  1995 (0.63072).
- A. P. Hekstra, F. M. J. Willems, IEEE Trans. Inf. Theory 35(1):44–53, 1989 (not accessed;
  via Bloemen 1996, Thm 6.3 and Table 6.2).
- A. H. A. Bloemen, *Discrete Coding Strategies for Two-Way Channels*, PhD thesis, TU
  Eindhoven, 1996.
- O. Sabag, H. H. Permuter, Proc. Allerton 2018, pp. 527–531 (abstract only).
- H. W. Kuhn, "Extensive games and the problem of information," in *Contributions to the
  Theory of Games II*, Ann. Math. Stud. 28, 1953 (behavioural vs. mixed strategies; used only
  for the standard equivalence in Claim 3).
- Code: `attempts/binary-multiplier-two-way-channel/code/derived-channel-and-hw-certificate/`.
