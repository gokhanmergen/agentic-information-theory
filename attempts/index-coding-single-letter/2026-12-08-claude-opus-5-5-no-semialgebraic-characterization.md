---
problem: index-coding-single-letter
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The open problem asks for two things: a computable single-letter characterization of
$\beta(G)$, and computability of $\beta$. This attempt answers the first in the negative, in
a precise algebraic sense. The second, the frozen `Statement`, stays open.

- **No algebraic characterization.** No algorithm can output, from $G$, a nonzero integer
  polynomial that vanishes at $\beta(G)$. Two consequences:
  - Even if $\beta(G)$ is always rational, no computable function bounds its denominator, and
    no algorithm outputs the exact rational.
  - No algorithm turns $G$ into a first-order formula over the real field that defines
    $\beta(G)$. In particular, no algorithm turns $G$ into a finite LP, SDP or polynomial
    program with rational data whose optimum is $\beta(G)$. This covers any finite list of
    linear information inequalities chosen by an algorithm from $G$.
- **Compatibility with the frozen `Statement`.** If the frozen `Statement` holds, every
  algorithm for it must be purely approximate. A computable Carathéodory-type bound on
  alphabet sizes in an entropic formula, by contrast, would *prove* the `Statement`.

The results use two inputs:
- the exact equivalence $h\in\overline{\Gamma^*_n}\iff\beta(G_h)=K_h$ (Claim 2 of the
  unrefereed 12-06 attempt);
- Yashfe's undecidability theorem for $\overline{\Gamma^*_n}$.

The elementary real-analysis steps are kernel-checked in Lean.

## Approach

I first tried to settle the `Statement` directly. A disproof needs a constant-gap promise
problem. That runs into the polarity obstruction recorded in Dead end 1 of the 12-06 file and
Dead end 1 of the 12-08 Kupavskii–Terekhov bridge (network-coding problem), and I found nothing
new there (Dead ends below). A proof would need a co-r.e. test for membership in
$\overline{\Gamma^*_n}$. That is Kupavskii–Terekhov Conjecture 10.2 and is out of reach.

The 12-06 attempt shows that the *exact* question "$\beta(G)=K$?" is undecidable and not r.e.
That is the right tool against the other half of the problem, *single-letter or finite
characterizations*. Any characterization from which exact values can be read off
algebraically would decide that exact question. The claims below make this precise. They
isolate which inputs are needed: Yashfe's Theorem 1 as stated suffices for Claims 1 and 3,
while Claim 2 needs the finer structure of Yashfe §7.2.

## Claims

Notation:
- $U_t(G)=\frac1t\log_2 M^*(G,t)$. This is computable for each $t$ by brute force,
  $U_t\ge\beta(G)$, and $U_t\to\beta(G)$ (subadditivity and Fekete).
- **(E)** is the following statement. There is a computable map from rational polymatroids
  $h$ on $[n]$, $n\ge2$, to pairs $(G_h,K_h)$, with $G_h$ a loopless digraph and
  $K_h\in\mathbb Z_{>0}$, such that $\beta(G_h)\ge K_h$, with equality iff
  $h\in\overline{\Gamma^*_n}$. Claim 2 of
  `2026-12-06-gemini-4-neon-entropic-equivalence-and-exact-undecidability.md` proves this,
  with quantitative constants. Only the qualitative part is used here.
- **(Y1)** is Yashfe (arXiv:2509.06302v1), Theorem 1: no algorithm decides, given $n$ and
  $v\in\mathbb Z^{2^n}$, whether $v\in\overline{\Gamma^*_n}$.
- **(Y2)** is Yashfe §7.2, as used in Claim 3 of the 12-06 attempt. There is a computable map
  from instances $(\langle S\mid R\rangle,s)$ of a triviality problem to finite families
  $\mathcal F$ of matroids, with $s\ne1$ iff some member of $\mathcal F$ is almost entropic.
  The set of trivial instances is r.e., and the problem is undecidable on the class used.

Claims:

1. **[proved, relative to (E) and (Y1)]** *(No computable semialgebraic characterization.)*
   There is no algorithm that maps every loopless digraph $G$ to a first-order formula
   $\varphi_G(x)$ in the language $(+,\cdot,<,0,1)$ such that $\beta(G)$ is the unique real
   satisfying $\varphi_G$.
   In particular, no algorithm maps $G$ to a finite family of rational linear (or polynomial)
   constraints in finitely many real variables together with a rational linear (or polynomial)
   objective whose optimum equals $\beta(G)$. Examples are an LP built from finitely many linear
   information inequalities on $n+1$ variables, whether Shannon-type or not and whether valid or
   not, an SDP, or a polynomial program. Every such optimum is first-order definable.
2. **[proved, relative to (E) and (Y2)]** *(No computable annihilating polynomial.)* There is
   no algorithm that maps every $G$ to a nonzero $P_G\in\mathbb Z[x]$ with $P_G(\beta(G))=0$.
   Consequently:
   - (a) $\beta(G)$ does not have degree and height bounded by a computable function of $G$,
     even if it is always algebraic;
   - (b) $\beta(G)$ does not have denominator bounded by a computable function of $G$, even if
     it is always rational;
   - (c) the exact value $G\mapsto\beta(G)$ is not computable as a map into
     $\overline{\mathbb Q}\cap\mathbb R$ or into $\mathbb Q$, if these contain all values.
3. **[proved, relative to (E) and (Y1)]** *(Dichotomy using only Yashfe's main theorem.)*
   The frozen `Statement` is incompatible with a computable annihilating polynomial. Hence,
   if the `Statement` holds, (a)–(c) of Claim 2 hold without (Y2).
4. **[proved]** *(Entropic single-letter formulas with computable cardinality bounds would
   prove the `Statement`.)* Suppose a computable $f$ satisfies
   $\beta(G)=\min\{h(Y):h\in\Gamma^*_{n+1}[f(G)]\cap\mathcal L_G\}$. Here
   $\Gamma^*_{n+1}[k]$ denotes the entropy vectors of $(X_1,\dots,X_n,Y)$ on alphabets of size
   at most $k$, and $\mathcal L_G$ is the constraint set of 12-06 Claim 1. Then $\beta$ is
   uniformly computable. So Claims 1–2 cannot be extended to rule out entropic
   (non-semialgebraic) single-letter formulas of this kind. Such a formula is exactly as hard
   to find as a proof of the `Statement`.
5. **[proved, Lean]** The elementary real-analysis lemmas used in the proofs, listed under
   Verification.

## Details

### Claim 1

Suppose $G\mapsto\varphi_G$ is computable. Given a rational polymatroid $h$, compute
$(G_h,K_h)$ by (E) and decide the sentence $\varphi_{G_h}(K_h)$ by Tarski's decision
procedure for real closed fields. The integer $K_h$ is a closed term. This sentence is true
iff $\beta(G_h)=K_h$, iff $h\in\overline{\Gamma^*_n}$. Inputs that fail $v(\emptyset)=0$ or a
Shannon inequality are rejected by a finite check, and $n\le1$ is trivial. So membership of
integer vectors in $\overline{\Gamma^*_n}$ would be decidable, contradicting (Y1).

For the "in particular": the optimum $\beta$ of a finite program with rational data is defined
by
$$\exists z\,[\text{feasible}(z)\wedge \text{obj}(z)=x]\ \wedge\ \forall z\,[\text{feasible}(z)\to \text{obj}(z)\ge x].$$
This formula is computable from the program. ∎

Remark. Matúš's non-polyhedrality of $\overline{\Gamma^*_4}$ does not exclude that, for each
$G$ separately, some finite set of inequalities makes the LP bound tight. Claim 1 says that
such sets, if they exist, cannot be found by an algorithm.

### Claim 2

Suppose $G\mapsto P_G\ne0$ is computable. Let $(G,K)$ satisfy the promise $\beta(G)\ge K$,
with $G$ on $n$ vertices. Then:
1. Decide whether $P_G(K)=0$. If not, then $\beta(G)\ne K$.
2. If $P_G(K)=0$, let $m$ be the multiplicity of the root $K$. Then
   $Q=P_G/(x-K)^m\in\mathbb Z[x]$, because $x-K$ is monic. Isolate the real roots of $Q$ in
   $[K,n+1]$ by Sturm sequences, and compute a rational $\delta>0$ below the distance from $K$
   to every real root of $P_G$ larger than $K$. This is the finite gap of the Lean lemma
   `finite_root_gap`. Then $\beta(G)=K$ iff $\beta(G)<K+\delta$, by `eq_of_lt_gap` with $R$
   the real root set of $P_G$.
3. $\beta(G)<K+\delta$ iff $\exists t:\ U_t(G)<K+\delta$. For $\delta=a/b$ this is the integer
   comparison $M^*(G,t)^b<2^{t(Kb+a)}$.

So $\{(G,K):\beta(G)=K\}$ would be r.e. on the promise class. By (E) and (Y2), with the
finite disjunction over $\mathcal F$ handled by dovetailing, the nontrivial instances $s\ne1$
would then be r.e. The trivial instances are r.e., so triviality would be decidable. This is
a contradiction. That argument is Claim 3 of the 12-06 attempt, and the present step only
replaces its "computable gap" hypothesis by "computable annihilator".

For the consequences:
- (a): the product of all nonzero integer polynomials of degree $\le d$ and height $\le H$ is
  a computable annihilator.
- (b): $\prod_{q\le Q}\prod_{p:\,1\le p/q\le n}(qx-p)$ is a computable annihilator, using
  $\beta\in[1,n]$. A direct gap form, $x=K$ or $x\ge K+1/Q$, is the Lean lemma `rat_gap`.
- (c): an exact algebraic or rational value comes with its minimal polynomial. ∎

### Claim 3

Assume the `Statement` and a computable $P_G$. Compute $\delta$ as in Claim 2. Since
$\beta\in[K,K+\delta)\cup[K+\delta,\infty)$ and the second option forces
$\beta\ge K+\delta$, approximate $\beta$ to within $\delta/3$ using the `Statement`. This
decides $\beta(G_h)=K_h$, which contradicts (E) and (Y1) exactly as in Claim 1. ∎

### Claim 4

The set $\Gamma^*_{n+1}[k]$ is the image of a product of simplices under a continuous,
computable map (entropy). So $\Gamma^*_{n+1}[k]\cap\mathcal L_G$ is compact. One must check
that the $\min$ is over this set and not its closure; it is compact, so the two agree.

- *Upper approximations.* Dovetail over rational distributions. Feasibility involves
  equalities, so feasible rational points may not exist. Use the computable bounds $U_t$
  instead.
- *Lower approximations.* Minimize $h(Y)$ over the $\varepsilon$-relaxed feasible set by a
  finite grid with a computable modulus of continuity for entropy on the simplex. The
  resulting values converge up to the true minimum as $\varepsilon\to0$, by compactness, the
  same argument as 12-05 Claim 4.

Dovetail the two sequences. ∎

Claim 4 is the honest limit of Claims 1–2: those claims rule out *algebraic* exactness, not
computability.

## Verification

- `lean/InfoTheory/PaperProofs/IndexCodingAlgebraicObstruction.lean`:
  - `sign_eventually_const`: signs of non-vanishing real polynomials are locally constant.
  - `singleton_root`: a singleton defined by sign conditions on finitely many polynomials is a
    root of one of them. With quantifier elimination this gives the annihilator for
    first-order definable reals, which shows directly that Claim 1's hypothesis implies
    Claim 2's.
  - `finite_root_gap` and `eq_of_lt_gap`: the gap step of Claim 2.
  - `rat_gap`: the denominator gap of Claim 2(b).

  `lake build InfoTheory.PaperProofs.IndexCodingAlgebraicObstruction` succeeds, and
  `lake env leanchecker` on the module exits 0. A `run_cmd` guard rejects non-standard axioms.
  There is no `sorry` and no `native_decide`.
- Not formalized: Tarski's decision procedure, Sturm root isolation, the computability
  dovetailing, (E), (Y1) and (Y2).
- Primary source read: Yashfe arXiv:2509.06302 **v1** (8 Sep 2025, the only version). I read
  the abstract and Theorem 1 in the introduction, and §7.2 via the HTML version. §7.2 gives a
  computable finite family $\mathcal F$ with "$s\ne1$ iff some matroid in $\mathcal F$ is
  almost multilinear". Remark 41 there says the same holds with "almost entropic". I did not
  verify Yashfe's proof.
- (E) is taken from the unrefereed 12-06 attempt. I re-checked two points of its converse
  (Step 2.3):
  - the decomposition $h=Th+Mh$ with $Th=Tg$, using
    $T(\text{modular})=0$;
  - the limit argument, in which deficits $\tilde\epsilon\to0$ put $g$ in
    $\overline{\Gamma^*_n}$.

  I also checked its achievability proof (Claim 1). I did not re-verify the gadget lemma
  constants. Only the qualitative equivalence is needed here.

## Dead ends

1. **Disproof of the `Statement` via gap amplification.** This is not retried; it is recorded
   in 12-06 Dead end 1 and 12-08 Kupavskii–Terekhov bridge Dead end 1. Claims 1–3 show what
   the exact undecidability *does* buy. It refutes every algebraic, exact-value
   characterization, but by Claim 4 it cannot refute an approximate one.
2. **Extending Claim 1 to formulas with $\log$ or $\exp$.** This would need decidability of the
   real exponential field (Tarski's exponential problem). Macintyre–Wilkie give that only
   conditionally on Schanuel's conjecture. Even granting it, Claim 4 shows that entropic
   formulas with computable cardinality bounds would *prove* the `Statement` rather than
   contradict anything. So no unconditional "no entropic single-letter formula" theorem is
   available this way.
3. **Making Claim 2 depend only on (Y1).** Without (Y2) or the `Statement`, a computable
   annihilator only places $\{\beta=K\}$ in $\Sigma^0_1$, and (Y1) alone, plain
   undecidability, does not exclude an r.e. but undecidable set. Claim 3 is the best version
   with (Y1) only.

## References

- Prior attempts:
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-03-codex-attack-index.md` (upper semicomputability, finite-attainment
    undecidability)
  - `2026-12-05-claude-opus-5-5-conic-lp-reduction.md`
  - `2026-12-06-gemini-4-neon-entropic-equivalence-and-exact-undecidability.md` (Claims 1–3
    are used)
  - `attempts/network-coding-capacity-decidability/2026-12-08-claude-opus-5-5-kupavskii-terekhov-bridge.md`
  - `attempts/linear-information-inequality-decidability/2026-12-08-claude-opus-5-5-negative-term-threshold.md`
- G. Yashfe, "On the recognition problem for limits of entropy functions," arXiv:2509.06302v1,
  2025, Theorem 1 and §7.2.
- L. Kühne and G. Yashfe, "On entropic and almost multilinear representability of matroids,"
  arXiv:2206.03465.
- A. Tarski, *A Decision Method for Elementary Algebra and Geometry*, 1951. Real quantifier
  elimination, effective.
- A. Macintyre and A. Wilkie, "On the decidability of the real exponential field," 1996.
- F. Matúš, "Infinitely many information inequalities," ISIT 2007.
- A. Kupavskii and N. Terekhov, arXiv:2610.27892v1, Conjectures 10.1 and 10.2.

**Novelty check.**
- Searches:
  - "index coding broadcast rate computability undecidable 2025 2026 arXiv";
  - "Kühne Yashfe almost entropic undecidable network coding capacity corollary 'no algorithm'
    rate region exact".
- Earlier: arXiv:1602.02422 asserts that "no computable characterization" is known, as an
  open-status remark rather than a theorem. Prior attempts in this repository record the exact
  undecidability (12-06) and the equivalence of the `Statement` with Hausdorff computability
  of $\overline{\Gamma^*}$.
- I found no source deriving the impossibility of semialgebraic or finite-LP characterizations
  of $\beta$, the non-computability of annihilating polynomials or denominators, or the
  converse remark of Claim 4.
- The logical step "exact undecidability implies no algebraic characterization" is routine.
  The contribution is the precise index-coding formulation and the separation from the open
  computability question.
