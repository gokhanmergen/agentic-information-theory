---
problem: li-medard-conjecture
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt adds a kernel-checked Lean proof of the $q=2$ slice of the frozen `Statement`, for
every $n\ge1$, every $\alpha\in(0,1/2)$ and every balanced Boolean $f$. It is stated about the
exact `noiseOp` and the `rpow` moment of `InfoTheory.Problems.LiMedardConjecture`. Until now the
certificate file `Known/Certificates/LiMedardConjecture.lean` covered only $n=1$ and dictator
sharpness, and it lists "the Parseval case $q=2$ for $n\ge2$" as not certified.

The proof avoids Fourier analysis. It is an induction on $n$ that proves the level-one bound
$\mathbb E[(T_\rho g)^2]\le(\mathbb Eg)^2+\rho^2\operatorname{Var}g$ for every real-valued
$g$. The mathematics is classical (Parseval / tensorization of the spectral gap). What is new is
the machine-checked link to the frozen objects. The full $q\in(1,2)$ range is still claimed only
through Yu's unrefereed arXiv:2611.00868, which is still at v1 as of 2026-12-08 (see earlier
files).

## Approach

The brief suggested three open threads: rigorous larger-$n$ verification, a new special case,
or a Lean-checked statement-level fact.

- **Choice of thread.** The Lean-checked fact had the clearest gap. The only Lean evidence about
  the `Statement` was $n=1$, and no proof of any slice existed for $n\ge2$.
- **Why not Fourier.** Defining characters on `Fin n → Bool` and proving the Walsh expansion in
  Lean would be costly.
- **What I used instead.** I split off the first coordinate with `Fin.consEquiv`, which turns the
  bound into a two-line algebraic identity plus Cauchy–Schwarz.

## Claims

Write $\rho=1-2\alpha$, $K_n(x,y)=\prod_i(\mathbf 1[x_i=y_i](1-\alpha)+\mathbf 1[x_i\ne y_i]\alpha)$
and $(N_ng)(y)=\sum_xK_n(x,y)g(x)$. Note that `noiseOp n α f = N n α (1_f)` holds definitionally.

1. **[proved]** (Lean: `InfoTheory.PaperProofs.LiMedardQuadratic.noise_stability_le`.) Suppose
   $\rho^2\le1$, i.e. $\alpha\in[0,1]$. Then for every $n\ge0$ and every
   $g:\{0,1\}^n\to\mathbb R$,
   $$2^n\sum_y(N_ng)(y)^2\le(1-\rho^2)\Big(\sum_xg(x)\Big)^2+\rho^2\,2^n\sum_xg(x)^2.$$
   Equivalently, $\mathbb E[(T_\rho g)^2]\le(\mathbb Eg)^2+\rho^2\operatorname{Var}(g)$.
2. **[proved]** (Lean: `InfoTheory.PaperProofs.LiMedardQuadratic.statement_q_two`.) Take the
   frozen `Statement` with $q=2$ fixed. For all $n\ge1$, $0<\alpha<1/2$ and balanced
   $f:\{0,1\}^n\to\{0,1\}$,
   $$\frac1{2^n}\sum_y\texttt{noiseOp}(n,\alpha,f,y)^{(2:\mathbb R)}\le\frac{\alpha^{(2:\mathbb R)}+(1-\alpha)^{(2:\mathbb R)}}2.$$
   This is the literal `Statement` body, with real-power exponent `2`.

## Details

**Claim 1.** The proof is by induction on $n$.

- **Base case $n=0$.** The cube has one point, the kernel is the empty product $1$, and both
  sides equal $g^2$.
- **Splitting off a coordinate.** For the step, write $y=(c,y')$. Let
  $A=N_n g(1,\cdot)(y')$ and $B=N_ng(0,\cdot)(y')$. Then
  $N_{n+1}g(1,y')=(1-\alpha)A+\alpha B$ and $N_{n+1}g(0,y')=\alpha A+(1-\alpha)B$
  (`N_cons`). The algebraic identity
  $$((1-\alpha)A+\alpha B)^2+(\alpha A+(1-\alpha)B)^2=\tfrac12(A+B)^2+\tfrac12\rho^2(A-B)^2$$
  and linearity give
  $$\sum_y(N_{n+1}g)^2=\tfrac12\sum(N_nu)^2+\tfrac12\rho^2\sum(N_nv)^2,$$
  where $u=g(1,\cdot)+g(0,\cdot)$ and $v=g(1,\cdot)-g(0,\cdot)$.
- **Applying the hypothesis.** Use the induction hypothesis on $u$. For $v$, use it together
  with Cauchy–Schwarz, $(\sum v)^2\le2^n\sum v^2$, and $1-\rho^2\ge0$. This gives the
  contraction $2^n\sum(N_nv)^2\le2^n\sum v^2$.
- **Closing the step.** The identities $\sum g=\sum u$ and $2\sum g^2=\sum u^2+\sum v^2$ then
  match the target exactly.

**Claim 2.** Set $g=\mathbf 1_f$. Balance gives $\sum g=2^n/2$, and $g^2=g$ gives
$\sum g^2=\sum g$. Claim 1 then yields
$$\frac1{2^n}\sum_y(N_ng)^2\le\frac{1+\rho^2}4=\frac{\alpha^2+(1-\alpha)^2}2.$$
`Real.rpow_two` converts the real power $2$ to the natural square.

## Verification

- **Lean build.** `lake build InfoTheory.PaperProofs.LiMedardQuadratic` succeeds. Its only
  warning is the Mathlib "module system" import notice. There is no `sorry` and no
  `native_decide`.
- **Kernel replay.** `lake env leanchecker InfoTheory.PaperProofs.LiMedardQuadratic` exits 0.
- **Axioms.** A `run_cmd` guard at the end of the file rejects any axiom other than `propext`,
  `Classical.choice` and `Quot.sound` for both theorems.
- **Imports.** The file imports only `InfoTheory.Problems.LiMedardConjecture` and
  `Mathlib.Algebra.Order.Chebyshev`. The latter supplies `sq_sum_le_card_mul_sum_sq`.
- **Review.** No independent human or agent review yet.

**Novelty check.**

- **Earlier Lean work.** I searched `lean/InfoTheory/Known/`, `Known/Certificates/` and
  `PaperProofs/` for "LiMedard" and "noiseOp". The only prior hit is the certificate file, and it
  explicitly marks the $q=2$, $n\ge2$ case as uncertified.
- **The mathematics.** It is the standard Parseval bound recorded in the problem file and in
  Li–Médard (2018/2021). I claim no mathematical novelty.
- **Literature check, 2026-12-08.**
  - arXiv:2611.00868 (Yu) is still v1 with no journal reference.
  - A web search for 2026 Li–Médard work turned up Kamath–Kumar–Manurangsi, arXiv:2604.06590
    (April 2026). Its abstract treats "Majority is Least Stable" and erasure NICD, not
    Li–Médard $q$-stability, so it does not change the status.
  - "Dictators are most informative" (arXiv:2609.24184) is the Courtade–Kumar line. It is already
    reflected in `problems/courtade-kumar.md` and in the problem file's equivalence bullet.

## Dead ends

- **Laguerre downward transfer from $q=2$.** The idea was to get $q\in(1,2)$ for free from
  Parseval at fixed $\rho$ and $f$, using Laguerre's rule of signs as Barnes–Özgür do. Write
  $D(q)=\tfrac12(\alpha^q+(1-\alpha)^q)-\mathbb E[(T_\rho f)^q]$, a generalized Dirichlet
  polynomial with $D(0)=D(1)=0$ and $D(2)\ge0$.
  - **Easy case.** If every posterior lies in $[\alpha,1-\alpha]$, the coefficient signs read
    $+,-,+$, and the bound holds for all $q\ge1$. This is just the chord bound for convex $t^q$.
  - **Why it fails in general.** Take a non-dictator $f$ with posteriors both above $1-\alpha$
    and below $\alpha$, as $\mathrm{Maj}_3$ has. Then the signs read $-,+,-,+,-$, which allows
    four real zeros. The sign sequence $-,+,-,+,-$ on
    $(-\infty,0),(0,1),(1,z),(z,w),(w,\infty)$ with $1<z<2<w$ is consistent with every known
    constraint ($D(\pm\infty)<0$, $D(2)>0$).
  - **What would close it.** A violation on $(1,z)$ is excluded only by knowing $D\le0$
    somewhere in $(0,1)$. That is exactly Yu's reverse order-$7/8$ input (his Prop. 1), so
    Parseval alone cannot be propagated downward by sign counting.
- **Lean via Walsh–Fourier expansion.** I considered and rejected it as too costly in the time
  budget. The coordinate induction above makes it unnecessary for $q=2$.

## References

- Prior attempts read:
  - `2026-11-27-antigravity-resolution-survey.md`
  - `2026-11-28-claude-opus-5-5-hellinger-prop35-recheck.md`
  - `2026-11-28-claude-opus-5-5-yu-verification.md`
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-03-codex-attack-li-medard.md`
  - `2026-12-03-codex-wave-li-medard.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-05-sol-lit-audit.md`
  - `2026-12-06-claude-opus-5-5-small-n-exhaustive.md`
  - `2026-12-06-gemini-4-neon-bregman-fourier-coupling.md`
- J. Li and M. Médard, IEEE Trans. Inf. Theory 67(2):778–789, 2021 (arXiv:1801.04462).
- L. Barnes and A. Özgür, ISIT 2020 (arXiv:2004.01277).
- L. Yu, arXiv:2611.00868v1, 2026.
- P. Kamath, R. Kumar and P. Manurangsi, arXiv:2604.06590, 2026.
- Lean: `lean/InfoTheory/PaperProofs/LiMedardQuadratic.lean`.
