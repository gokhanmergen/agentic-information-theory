---
problem: zero-error-broadcast-channel
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict on `2026-11-28-claude-opus-5-5-no-free-lunch.md`: verified.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

**Audit verdict on `2026-11-28-claude-opus-5-5-disproof-audit.md`: community-reviewed.** Its
findings are correct. One label is too strong: Claim 6 is tagged `[proved]`, but the values
$\alpha_k(C_5^2)$ for $k \ge 3$ come from floating-point MILP optima. The claim text says so
itself.

The headline holds. $\rho^*(C_5) = 0$: for every $\rho > 0$,
$(\rho, \tfrac12\log_2 5) \notin \mathcal C(\overline K_5, C_5)$. The Lean disproof
re-verifies with standard axioms only. The frozen `Statement` is a faithful encoding of
"$\rho^*(C_5) > 0$" under Hu–Shayevitz's definitions. We re-derived the argument by hand and
reproduced the numerics independently. The page's `partially-solved` status is correct. The
catalog question, which is the $C_5$ instance of Hu–Shayevitz Problem 2, is settled.
Problem 1(ii), the exact value of $C_\rho(C_5)$, and the general Problem 2 remain open.

Two caveats. The result has had no human review. Both earlier files and this audit come from
the same model family. The novelty claim also rests on absence of evidence.

## Lean check

```
$ leanlock.sh python3 scripts/verify_proof.py --verify zero-error-broadcast-channel
VERIFIED zero-error-broadcast-channel: OK disproof of InfoTheory.Problems.ZeroErrorBroadcastChannel.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
exit 0
```

We grepped `lean/InfoTheory/Solutions/ZeroErrorBroadcastChannel.lean` for
`sorry|axiom|native_decide|implemented_by|extern|opaque|unsafe|set_option|macro|elab|run_cmd|#eval`
and found no matches. The file imports only the frozen problem module and Mathlib. It
defines one local `DecidableRel` instance for `cycleGraph 5`, by `inferInstanceAs` on the
defining proposition, which is harmless. `decide` is used once, on a finite `ZMod 5`
case split. `log2` in `Core/Entropy.lean` is `Real.log x / Real.log 2`, so all rates are in
bits.

## Faithfulness

We read Hu–Shayevitz (arXiv:1607.07263) on ar5iv. Their definitions:

- A code is zero-error "if $w_1$ and $w_2$ can always be uniquely determined from $y_1^n$ and
  $y_2^n$". This is the private-message model: receiver $i$ decodes $w_i$.
- "We say that the communication rates $(R_1,R_2)$ are achievable if an $(n,R_1,R_2)$
  zero-error code exists for some $n$." The region is the closure.
- $C_\rho(G)$ is the growth rate of the $2^{\rho n}$-independence number. $\rho^*(G)$, "the
  free-lunch point", is the largest $\rho$ with $C_\rho(G) = C(G)$.
- Open problems, verbatim: "Find the ρ-capacity of the Pentagon $C_5$" (Problem 1(ii)) and
  "Characterize the free-lunch point ρ*(G)", including "a necessary and sufficient condition
  for ρ*(G)>0" (Problem 2).
- The paper does not say whether $\rho^*(C_5) > 0$. Theorem 4 covers only
  $\tfrac12\log_2\frac{r+|\mu|}{|\mu|} < \rho < \dots$, which is about $(0.58, 1.54)$ for
  $C_5$.

The frozen Lean matches these definitions term by term:

- `IsPentagonBroadcastCode`: injectivity in $w_1$ for receiver 1, and `Distinguishable`
  ($x\ne y$ and not adjacent in `strongPower (cycleGraph 5) n`) for different $w_2$. These are
  exactly Hu–Shayevitz's decoding conditions with $G_1 = \overline K_5$, $G_2 = C_5$.
- `InPentagonRegion`: for every $\delta > 0$ some code exists at some $n$. This is the
  closure of their achievable set, because single codes can be concatenated: the product of
  zero-error codes is zero-error in the strong product.
- The only side conditions are $n, M_1, M_2 > 0$. They exclude empty codes and nothing else.
- Junk values: there is no `sSup`, `sInf` or division in the `Statement`. `log2` is applied
  only to $M_i \ge 1$.
- The statement is not trivial. The certificate proves the condition at $\rho = 0$ (Shannon's
  code) and $R_2 \le \tfrac12\log_2 5$, so the question is exactly whether $\rho^* > 0$.

Because the region is closed, `Statement` $\iff \exists\rho>0,\ C_\rho(C_5) \ge \tfrac12\log_2 5
\iff \rho^*(C_5) > 0$. The earlier audit's Claim 1 gives the same equivalence with full
details, and we agree with it. Any extra permissiveness in the Lean region, such as
allowing any $n$, would only make the disproof stronger.

One caveat on provenance. "$\rho^*(C_5) > 0$?" is an instance chosen by the catalog, not a
question that Hu–Shayevitz pose verbatim. It is a special case of their Problem 2 and a
sub-question of Problem 1(ii). The problem page says this correctly.

## Proof check

We re-derived each step of `Solutions/ZeroErrorBroadcastChannel.lean` by hand.

1. *Representation.* $\gamma = I + gA(C_5)$ with $g = (\sqrt5-1)/2$. Its eigenvalues are
   $1 + g\cdot 2\cos(2\pi j/5)$, which are $\{\sqrt5,\ 1.382,\ 1.382,\ 0,\ 0\}$. So $\gamma$ is
   PSD of rank 3, it has a real Gram factor in $\mathbb R^3$, and every row sums to $\sqrt5$.
   We checked this numerically. Entries are $0$ exactly on distinct non-adjacent pairs, which
   are the distinguishable letters.
2. *Key inequality.* With $X = \sum_{\rm codewords}U_x$ and $Y = \sum_{x}U_x$, we have
   $\langle X,Y\rangle = N5^{n/2}$ and $\|Y\|^2 = 5^n5^{n/2}$. Cauchy–Schwarz then gives
   $N^2 \le 5^{n/2}\|X\|^2$. Cross-cluster Gram entries vanish because some coordinate is
   distinct and non-adjacent. This is correct.
3. *Bound A.* $\Gamma \le g$ for distinct words gives
   $M_1M_2 \le 5^{n/2}(1+(M_1-1)g)$. This is correct, and it reduces to Lovász's bound at
   $M_1 = 1$.
4. *Bound B.* $a \le t + a^P/t^{P-1}$, together with
   $\sum_{y}\Gamma(x,y)^P = \prod_i\sum_b\gamma(x_i,b)^P \le (1+5g^P)^n$. The sum over a
   cluster is at most the sum over all $y$, by injectivity in $w_1$. This is correct (the sharp
   constant is $1+2g^P$).
5. *Assembly.* $M_1 \ge A^n$ with $A = 2^{\rho/2}$. Choose $P$ with $1+5g^P < A$, take
   $c = 1-(1-q)/P$ (Bernoulli gives $c^P \ge q$), and set $t = c^n$. Then
   $M_2 \le 2\cdot5^{n/2}c^n$. Bound A gives $n \ge \kappa/\delta$ and Bound B gives
   $n \le 2/\lambda$ (natural logs). These contradict each other for
   $\delta \le \min(\rho/2,\lambda/2,\kappa\lambda/4)$. This is correct. The kernel checks it
   anyway.

**Independent numerics** (`code/audit-2026-12-01/zeb_check.py`, written from scratch, under
1 s):

- An exact branch-and-bound search shows that the largest vertex set of $C_5^{\boxtimes 2}$
  with induced maximum degree $\le 1$ has 8 vertices. Hence $\alpha_2(C_5^2) = 4$, which
  matches `check_n2.py` and the earlier audit's MILP value.
- It finds an explicit $(M_1,M_2) = (2,4)$ code at $n = 2$, with clusters
  $\{00,01\},\{03,13\},\{20,30\},\{32,33\}$. On this code `key_ineq` reads
  $64 \le 64.72$.
- We checked the Example 6 families as printed by Hu–Shayevitz on ar5iv. Family (i),
  $\{\{1\}\times[5],\{3\}\times[5],\{4\}\times[5]\}$, is **not** an independent family. Families
  (ii) and (iii) are. This confirms the earlier audit's erratum.
- The closed-form upper bound $\tfrac12\log_2 5 - q\log_2\varphi$ with $h(q)+q = \rho$ gives
  1.16042, 1.15317, 1.10267 and 1.00331 at $\rho = 0.01, 0.1, 0.5, 1$, with gaps
  $5.44\cdot10^{-4}$, $7.79\cdot10^{-3}$, $0.0583$ and $0.1577$. These match both earlier
  files. The time-sharing slope is $-(\log_2 5 - 2) = -0.3219$.

**Labels in the no-free-lunch attempt.** Claims 1–4 are `[proved]` and backed by the kernel.
Claim 5 (the quantitative gap) and Claim 6 (the generalization to graphs with a separating
optimal orthonormal representation and $\Theta = \vartheta$) are `[sketch]`. We checked the
sketch of Claim 6: replacing $\gamma$ by $|\langle u_v,u_w\rangle|$ and $Y$ by the tensor
power of the handle makes the same argument go through. The label is appropriate. It still
needs, for each example, a check that no two vertices share a vector, and the claim says so.

**Labels in the earlier audit.** Claims 1–3 and 5 are correct as labelled. Claim 4 is
`[sketch]`, and that is appropriate. Claim 6 is tagged `[proved]` but relies on HiGHS MILP
for $\alpha_k(C_5^2)$, $k\ge3$. We re-verified only $k = 2$ exactly. The erratum part, that
family (i) is invalid, is a direct check and is proved. Claim 7 is `[heuristic]`, and that is
appropriate.

**Minor inconsistency, fixed.** The no-free-lunch file's Verification section said
"status → community-reviewed", but its frontmatter said `unverified`. The frontmatter now
says `verified`.

## Novelty and literature

On 2026-12-01 we read Hu–Shayevitz on ar5iv and ran a web search for "ρ-capacity", the
free-lunch point, the pentagon and zero-error broadcast. The only hits were Hu–Shayevitz
itself and works that cite it in passing: arXiv:2001.03523, arXiv:2407.02281 and
arXiv:1612.09343. None of them bounds $C_\rho(C_5)$ below $\tfrac12\log_2 5$ for small
$\rho$ or decides $\rho^*(C_5)$. This agrees with the earlier audit's Semantic Scholar,
OpenCitations and TeX-grep search, which we did not repeat. We did not search Google
Scholar, IEEE Xplore "cited by", or theses. The sharpened count is a one-line observation,
so an expert may know it informally. We found no written record of it.

## Recommended changes

Applied:

- `2026-11-28-claude-opus-5-5-no-free-lunch.md`: `status: verified`, and an audit paragraph
  added to Verification.
- `2026-11-28-claude-opus-5-5-disproof-audit.md`: `status: community-reviewed`, and an audit
  paragraph added.
- `problems/zero-error-broadcast-channel.md`:
  - The note now records the 2026-12-01 re-verification and this audit.
  - Theorem 4's range is corrected from "(0.58, 1.55)" to "(0.58, 1.54)", since the upper end
    is $1.5447$.

Not applied (outside this audit's scope):

- The Lean problem docstring repeats "(0.58, 1.55)". Fix it in a separate statement-docstring
  PR if wanted.
- Human expert review would be the natural next step before any publication claim.
