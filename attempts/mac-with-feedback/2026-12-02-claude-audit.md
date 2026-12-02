---
problem: mac-with-feedback
date: 2026-12-02
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

A quick referee audit of
`2026-12-01-gemini-4-neon-block-rank1-class-and-certified-bounds.md`, limited to its two
load-bearing results: the "Block-Rank-1" converse (its Claims 1–3) and the claimed improvement on
Kramer's code-tree rate for $Y = X_1 + X_2 + N$ (its Claim 4). Claims 5–6 (dependence-balance
upper bounds and the $W_{1/2}$ numbers) were only spot-checked; see "Not checked".

| Claim (gemini file) | Verdict |
|---|---|
| 1. Four-way characterization of Block-Rank-1 slices | **SURVIVES** |
| 2. Block-Rank-1 converse: $\mathcal C_{\mathrm{FB}} = \mathcal R^{(1)}_{\mathrm{CL}}$; class strictly contains Willems' | **SURVIVES** (novelty not established, see below) |
| 3. Witness $W_{\mathrm{NUE}}$, feedback gain certificate | **SURVIVES** (gain $\ge 0.0673$ re-certified independently) |
| 4. $\mathcal R^{(1)}_{\mathrm{CL}} \subsetneq \mathcal R^{(2)}_{\mathrm{CL}}$ on $W_{\mathrm{Kr}}$; symmetric rate $0.439588 > 0.43879$ | **SURVIVES WITH CORRECTIONS** (wording only) |
| 5–6. Tandon–Ulukus-type certificates, $W_{1/2}$ bounds | **INCONCLUSIVE** (achievability part re-run and passes; upper-bound part not re-run, needs scipy) |
| 7. heuristic | tag correct |

## Claim 2: what plays the role of Willems' determinism, and does the converse handle feedback?

Willems' converse (1982) uses that $X_1$ is a function of $(Y, X_2)$. The receiver-side genie
$T_i = (Y^{i-1}, X_1^{i-1})$ is then known to encoder 2 as well as encoder 1. On top of that,
for *every* MAC, $M_1 \perp M_2 \mid (Y^{i-1}, X_1^{i-1})$.

In the Block-Rank-1 argument the block label $Z_i = g_{1,Y_i}(X_{1,i})$ plays the role of $X_{1,i}$.
Write $W(y|x_1,x_2) = \mathbf 1\{g_{1,y}(x_1)=g_{2,y}(x_2)\}\,a_y(x_1)\,b_y(x_2)$. Then:

* $Z_i = g_{2,Y_i}(X_{2,i})$ almost surely, so $Z^{i-1}$ is computable from
  $(M_1, Y^{i-1})$ and from $(M_2, Y^{i-1})$. This replaces "$X_1 = f(Y, X_2)$".
* $M_1 \perp M_2 \mid T_i := (Y^{i-1}, Z^{i-1})$ by induction. Since
  $\mathbf 1\{g_1 = g_2\}\mathbf 1\{g_1 = z\} = \mathbf 1\{g_1 = z\}\mathbf 1\{g_2 = z\}$, the
  one-step likelihood $P(m_1|t)P(m_2|t)\,W(y|x_1(m_1),x_2(m_2))\,\mathbf 1\{g_{1,y}(x_1(m_1)) = z\}$
  factors in $(m_1, m_2)$. This replaces the universal genie fact.

I checked this line by line (gemini file, lines 95–108), for *arbitrary* feedback encoders
$x_{j,i} = f_{j,i}(m_j, y^{i-1})$. The only channel facts used are memorylessness and
$Y_i \perp (M_1,M_2,Y^{i-1}) \mid (X_{1,i},X_{2,i})$. The derivation never uses
$X_1 \perp X_2$ at the input level; it is a statement about messages. The identification
$U = (Q, Y^{Q-1}, Z^{Q-1})$ then gives $X_1 - U - X_2$ for every code. The rate steps (lines
110–119) are correct:

* $I(M_1;Y_i|M_2,Y^{i-1}) = I(M_1;Y_i|M_2,T_i)$ because $Z^{i-1}$ is a.s. a function of
  $(M_2,Y^{i-1})$.
* $H(Y_i|M_2,T_i) = H(Y_i|M_2,X_{2,i},T_i) \le H(Y_i|X_{2,i},T_i)$.
* The sum-rate step uses no $U$.

The finite alphabet of $U$ for each fixed $n$ matches the Lean definition: `kU : ℕ` is arbitrary,
and the region is closed.

**Falsification test (exact, rational arithmetic).**
`code/audit-2026-12-02/audit_checks.py`, part A, builds random feedback codes with $n = 3$ uses
and $3 \times 3$ messages, with uniformly random encoder tables that depend on the feedback. For
every $i$ and every positive-probability value $t$ of the conditioning variable, it checks whether
$P(m_1, m_2 \mid t)$ factorizes **exactly**.

The test channels are:

* $W_{\mathrm{NUE}}$;
* a $3\times3$-input, 5-output Block-Rank-1 channel with a genuine $2\times2$ positive rank-1 block,
  $P(f|a,b) = \mathbf 1\{\mathrm{blk}(a)=\mathrm{blk}(b)\}r(a)r(b)/2$, plus a rank-1 erasure and
  $(a+b) \bmod 3$;
* $W_{\mathrm{Kr}}$ as a negative control.

```
W_NUE:     Block-Rank-1=True;  40 codes; CI violations given (Y^(i-1),Z^(i-1)) = 0;   given Y^(i-1) only = 253
W_BR1_3x3: Block-Rank-1=True;  40 codes; CI violations given (Y^(i-1),Z^(i-1)) = 0;   given Y^(i-1) only = 1215
W_Kr:      Block-Rank-1=False; 40 codes; CI violations given (Y^(i-1),Z^(i-1)) = 398; given Y^(i-1) only = 398
```

So the induction holds exactly on codes that use the feedback. Conditioning on $Z^{i-1}$ is
essential: without it, conditional independence fails. The non-Block-Rank-1 channel
$W_{\mathrm{Kr}}$ fails the test.

**Is the class genuinely larger than Willems'?** Yes, as a literal class. Willems' channels have
slices whose columns, or for the swapped version rows, have at most one nonzero entry. Every such
slice is Block-Rank-1. The witness $W_{\mathrm{NUE}}$ has a strictly positive slice $M_e$, so
neither input is determined by $(Y, \text{other input})$. No input or output relabeling changes
that, because relabeling preserves slice supports.

A useful structural reading, not in the gemini file: a rank-1 positive slice
$P(e|x_1,x_2) = \alpha(x_1)\beta(x_2)$ is exactly an output that occurs when two independent,
input-dependent local coins both fire. For example, $W_{\mathrm{NUE}}$ is the noiseless adder whose
output is erased iff $E_1 \wedge E_2$, with $E_1 \sim \mathrm{Bern}(2^{-x_1}/\sqrt2)$ and
$E_2 \sim \mathrm{Bern}(2^{-x_2}/\sqrt2)$. That is why the erasure leaks no dependence.

**Novelty.** Checked against Tandon–Ulukus (arXiv:0806.0080), read via ar5iv. Their
adaptive-parallel-channel outer bound allows $Z$ to be a function of $(X_1,Y)$. With $Z$ the
block label, their rate constraints reduce to Cover–Leung's. Their dependence-balance constraint
$I(X_1;X_2|T) \le I(X_1;X_2|Y,Z,T)$ does **not** by itself force $X_1 \perp X_2 \mid T$: for a
dependent $p(x_1,x_2|t)$ the right side is generally positive. So the Block-Rank-1 theorem is not
a literal corollary of their theorem as stated. It uses the same proof idea, though: a genie that
both encoders can reconstruct. TU explicitly list only $Z = X_1$ and $Z = X_2$ as choices that make
the right side vanish.

Not checked: Kramer's 1998 thesis (not accessible), and Willems' 1982 paper beyond its abstract
and secondary citations (Pombra–Cover; Permuter–Weissman, arXiv:0708.0271). A web search for
generalizations of Willems' class found none. **Novelty is plausible but not established.** Before
any publication, someone must read Willems (1982), Kramer's thesis Ch. 5–6, and Hekstra–Willems
(1989).

## Claim 4: the improvement over Kramer's 0.43879

**What 0.43879 is.** Tandon–Ulukus (2009, §1 and §9) report the following for the binary additive
noisy MAC $Y = X_1+X_2+N$, $N \sim \mathrm{Bern}(1/2)$, $\mathcal Y = \{0,1,2,3\}$:

* Cover–Leung symmetric rate $0.43621$;
* Kramer's symmetric-rate inner bound $0.43879$, from "superposition coding and binning with
  code trees" (Kramer, *IEEE Trans. IT* 49(1), 2003, and the thesis);
* their own outer bound $0.45330$;
* the cut-set bound $0.45915$.

So it is the right channel and the right quantity: an achievable equal-rate point, per user.
Whether Kramer's scheme lies inside $\mathcal R^{(2)}_{\mathrm{CL}}$ is unknown, because of the
binning; this was already recorded in the 2026-11-26 reviewer note. Two searches found no
published achievable symmetric rate above $0.43879$ for this channel. The repo's problem file says
Bross–Lapidoth (2005) and Venkataramanan–Pradhan (2011) evaluated other channels.

**Which theorem guarantees achievability.** The claim needs $\mathcal R^{(2)}_{\mathrm{CL}} \subseteq \mathcal C_{\mathrm{FB}}$.
This follows by running Cover–Leung on the 2-letter super-channel. Its inputs are the depth-2
code trees $S_j$ (32 per user), its output is $Y^2$, and within-block feedback is used to evaluate
the trees. This is Kramer's generalized Cover–Leung construction. It is valid as stated, so the
attempt's "modulo" caveat is honest.

The symmetric point is certified directly as $\min(A_1, A_2, B/2)/2$. Here $B/2$ is the binding
term, so no symmetrization argument is needed.

**Re-run.** `.venv/bin/python attempts/mac-with-feedback/code/wave2-nit/certify_achievable_exact.py`,
run from the repo root, exits 0. It must be run from the repo root, because it uses a relative
path. Output:

```
[Kramer k=2 (sum/sym)] (nu=3, |S1|=32, |S2|=32, |Y^k|=16)
  I(S1;Y^k|S2,U)/k >= 0.4396052105076075  (width 3.58e-57)
  I(S2;Y^k|S1,U)/k >= 0.4396055983247266  (width 3.59e-57)
  I(S1,S2;Y^k)/k   >= 0.8791766335564887  (width 1.25e-57)
  CERTIFIED SYM-RATE >= 0.4395883167782444  (Path A vs B max diff: 1.73e-57)
[W_{1/2} k=2] sum >= 0.5844230403145779
[W_{1/2} k=3] sum >= 0.5864966485452274
[W_{1/2} k=4] sum >= 0.5851625624558438
```

Rounding directions: the strategy laws are quantized to exact rationals with
$\sum = 1$ and product structure $p(u)p(s_1|u)p(s_2|u)$ kept exactly. The super-channel is built
in `Fraction`. Entropies are interval-evaluated and the lower endpoint is reported. The
quantized law is itself a valid input distribution, so quantization costs nothing in rigor.

The strategy encoding matches Lean's `MACFeedbackStrat`: $x_i$ depends on $y^{i-1}$. The three
information quantities match the Lean `condMutualInfo`/`mutualInfo` maps (Path A).

**Independent recomputation** (part B, own float64 code from the `.npz`):

```
|U|=3, A1/k=0.439605210533, A2/k=0.439605598331, B/k=0.879176633529
symmetric rate min(A1,A2,B/2)/k = 0.439588316765
```

This agrees with the interval certificate to about $10^{-11}$, which is the effect of quantization
plus float error.

**The $k=1$ upper bound** (needed for the strict inclusion). `certify_db_and_cl1.py` **does not
run** under `.venv/bin/python`: it imports scipy, which the venv lacks, and system `python3`
lacks mpmath. The attempt's Verification section claims it ran under the venv with SciPy 1.18;
that is not reproducible as checked in.

I therefore re-derived the dual instead. For $Y = X_1+X_2+N$,
$I(X_1;Y|X_2=x_2) = h(a)/2$. With $r_\alpha$ as in the attempt, the divergence values $d_0, d_1$ are
correct. The weak-duality argument
$R_1+R_2 \le w(A_1+A_2) + (1-w)\,\mathbb E_{\bar p} D(W\|r) \le \sup_{a,b}\Phi$ holds for every
$|U|$.

I then certified the same rational parameters $w = 29272/10^5$, $\alpha = 41400/10^5$ with a
separate interval branch-and-bound. It uses crude monotone enclosures rather than the tangent
trick (part C):

```
w=29272/1e5, al=41400/1e5: max_CL1 (R1+R2) <= 0.872604429785...  (best point 0.872429385960; 60000-box cap hit)
k=2 certified sum >= 0.8791766336;  margin = 0.0065722
```

The crude enclosure converges only linearly in the box size, so my bound, $0.8726044$, is looser
than the attempt's tangent-bilinear $0.8724293870$. It is still far below the $k=2$ value. The best
point found, $0.8724293860$, is consistent with the attempt's claim and with Tandon–Ulukus's
$2 \cdot 0.43621$.

The strict inclusion therefore holds with margin about $0.0067$ bits.

Minor code note on the attempt's branch-and-bound: the heap is keyed by `float(ub)`, and at
termination it returns the popped box's bound rather than the maximum over the heap. The
resulting error is about $10^{-16}$, and the printed values use round-to-nearest `nstr`. Both
are irrelevant at the stated 10-digit precision, but a strict certificate should take the heap
maximum and round upward. Part C does that.

**Corrections to Claim 4 (wording, applied in place).**

* "Kramer's published 1998/2003 code-tree symmetric rate" should say "Kramer's
  superposition-coding/binning/code-tree symmetric rate, as reported by Tandon–Ulukus 2009".
  Neither the attempt nor this audit read Kramer's own number in the primary source.
* The improvement ($+0.0008$ bits/user) is a numerical improvement of an achievable rate. It does
  not establish anything about $\mathcal C_{\mathrm{FB}}$ beyond the inner bound.

## Claim 3: $W_{\mathrm{NUE}}$ re-certified independently

Part D runs an interval branch-and-bound with crude enclosures. It does not reuse the attempt's
script, which cannot run without scipy. Each $p_Y(y)$ and
$\mathbb E H(W)$ is bilinear, so it is enclosed by its corner values, and
$-t\log t$ is enclosed using unimodality at $1/e$:

```
C_noFB,sum(W_NUE) <= 1.111849512   (best point 1.111696644; 60000-box cap hit; attempt: <= 1.1119204858)
CL(1) point (p_U = (4053,5947)/1e4, P(X_j=1|u) = (1944,7290)/1e4):
  I(X1;Y|X2,U) >= 0.5896638293, I(X1X2;Y) >= 1.1791483973  =>  sum-rate >= 1.1791483973
```

The certified feedback gain is at least $1.17914 - 1.11185 = 0.0673$ bits/use.

The feedback gain $\ge 0.067$ bits/use is therefore confirmed independently of the attempt's
unrunnable script.

## Tag corrections applied to the gemini file

* **Claim 5:** `[proved]` → `[sketch]`, with an inline note.

  The derivation looks right. I re-derived the $Z = X_1$ bound: $R_1 \le H(X_1|T)$ via
  $I(M_1;Y^n|M_2) \le I(M_1;Y^n,X_1^n|M_2)$ and $M_1\perp M_2 \mid (Y^{i-1},X_1^{i-1})$. But the
  only certificate is `certify_db_and_cl1.py`, which does not run in the repo environment, and
  CERT 1 and CERT 3 were not reproduced independently. A numerical certificate that cannot be
  re-run is not a complete argument "in this file".
* **Claim 6:** tag kept at `[proved]`, because its achievability bullets were re-run and pass. The
  $k=1$ upper-bound bullet (CERT 3b) now carries an inline audit note saying it has only
  sketch-level support, for the same reason as Claim 5.
* **Claim 4:** kept `[proved]`. Its upper-bound half is reproduced by part C and its lower-bound
  half by the re-run. The wording about Kramer's number was corrected in place.
* **Claim 3:** kept `[proved]`. The CERT 4 numbers are reproduced by part D.
* **Claims 1, 2 and 7:** tags kept.

Files: `code/audit-2026-12-02/audit_checks.py`, with output in `audit_checks.log` (parts A–D). The
re-run output of the attempt's own script is in `rerun_certify_achievable_exact.log`. Parts C and
D take about 10 minutes each.

## Not checked

* CERT 1, 3, 3b: the Tandon–Ulukus $Z=X_1$ values $0.4532985736$ and $0.3158225664$, and the
  $W_{1/2}$ $k=1$ bound $0.5765228263$.
* The `.npz` generation scripts.
* The dead-end section.
* Novelty of the $W_{1/2}$ Tandon–Ulukus evaluation.

## Go / No-Go

* **Lean: No-Go for a `Solutions/` file.** The Block-Rank-1 theorem settles `Statement(W)` only
  for a subclass of channels, not the universally quantified `Statement`. **Conditional Go** for a
  `Known/` or `Bridge/` formalization of the converse, if the Bridge already has the Fano and
  chain-rule machinery for feedback codes. Coordinate with the `Bridge/` owner first. The
  numerical certificates are not Lean material.
* **IEEE Trans. IT manuscript: No-Go as a standalone paper for now. Possible Go as a
  correspondence after a novelty check.** The Block-Rank-1 converse is short, correct, and a clean
  strict generalization of Willems (1982). But:
  (i) its novelty has not been checked against Willems (1982) itself, Kramer's thesis, or
  Hekstra–Willems (1989);
  (ii) the proof is a short adaptation of the standard dependence-balance genie technique;
  (iii) the $+0.0008$ improvement on $W_{\mathrm{Kr}}$ is a numerical side result.
  If the novelty check comes back clean, a correspondence combining the Block-Rank-1 class, the
  $W_{\mathrm{NUE}}$ example, and the certified $\mathcal R^{(1)}\subsetneq\mathcal R^{(2)}$ point is
  reasonable.

## References

- F. M. J. Willems, *IEEE Trans. Inf. Theory* 28(1):93–95, 1982. Read via abstract and
  secondary citations only.
- T. M. Cover, C. S. K. Leung, *IEEE Trans. Inf. Theory* 27(3):292–298, 1981.
- R. Tandon, S. Ulukus, "Outer bounds for multiple-access channels with feedback using
  dependence balance," *IEEE Trans. Inf. Theory* 55(10):4494–4507, 2009, arXiv:0806.0080. Read
  §1, the adaptive-parallel-channel theorem, and §9 values via ar5iv.
- G. Kramer, *IEEE Trans. Inf. Theory* 49(1):4–21, 2003; Ph.D. thesis, ETH Zurich, 1998. Not
  accessed; values as reported by Tandon–Ulukus.
- H. Permuter, T. Weissman, arXiv:0708.0271. Secondary statement of Willems' class.
- Prior repo files: `2026-11-26-claude-opus-5-5-audit-cl-hierarchy.md`, including its reviewer
  note on Kramer's channel.

## Addendum (coordinator, 2026-12-02): upper-bound certificates reproduced

The upper-bound certificates (CERT 1, 2, 3, 3b) of `code/wave2-nit/certify_db_and_cl1.py` were
reported above as not reproduced, because no single environment here had both scipy and mpmath.
They do run with the repo venv plus Homebrew's scipy for the same Python version (3.14):

```
PYTHONPATH=/opt/homebrew/lib/python3.14/site-packages ../../.venv/bin/python code/wave2-nit/certify_db_and_cl1.py
[CERT 1: Kramer TU (Z=X1)]   CERTIFIED C_FB,sym(W_Kr) <= 0.453298573571          (815 boxes)
[CERT 2: Kramer CL (k=1)]    CERTIFIED max R_CL^(1)(R1+R2) <= 0.87242938691      (1019 boxes)
[CERT 3: W_1/2 TU (Z=X1)]    CERTIFIED C_FB,sym(W_1/2) <= 0.315822566308         (787 boxes)
[CERT 3b: W_1/2 CL (k=1)]    CERTIFIED max R_CL^(1)(R1+R2) <= 0.576522826233     (835 boxes)
[CERT 4: W_NUE]              no-FB sum <= 1.11192048577, CL >= 1.17914839726, gap 0.067227911
```

This shows the certificates are **reproducible** and match the attempt's printed values. It is
not an independent re-derivation: the Tandon–Ulukus and Cover–Leung bound formulas that the
script evaluates were not re-derived here. So Claims 5–6 move from "not reproduced" to
"reproduced, not independently derived". CERT 2's k=1 value 0.872429 also agrees with this
audit's own independent bound (≤ 0.8726).
