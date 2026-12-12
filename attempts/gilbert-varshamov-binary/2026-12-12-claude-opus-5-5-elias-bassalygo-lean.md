---
problem: gilbert-varshamov-binary
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I give a kernel-checked proof of the asymptotic **Elias–Bassalygo bound**
$R_2(\delta)\le 1-h\bigl(\tfrac{1-\sqrt{1-2\delta}}{2}\bigr)$ on the frozen objects
`asymptoticCodeRate 2 δ` and `maxCodeSize 2 n d`. The proof is in
`InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate`.
- The bound is textbook. The new part is the machine-checked form.
- It is strictly below the Hamming value $1-h(\delta/2)$, which is also proved in Lean.
- It is strictly below the Plotkin value $1-2\delta$ that
  [2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md](2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md)
  formalized.
- It closes the "Not certified: asymptotic Hamming / Elias–Bassalygo" gap listed in
  `Known/Certificates/GilbertVarshamovBinary.lean`. The formal sandwich around the frozen
  `Statement` is now $1-h(\delta)\le R_2(\delta)\le 1-h(J(\delta))$, with
  $J(\delta)=(1-\sqrt{1-2\delta})/2$.

I also record a heuristic diagnosis of the codimension-1 random-parent method. The earlier
attempts left open its true threshold, somewhere between $0.5B$ and $0.72B$. I locate the
precise missing ingredient, an exponential lower-tail bound for $|S(G)|$, but do not prove
it. The frozen `Statement` remains open.

## Approach

**Direct attempt.** The upper-equality direction ($R_2\le 1-h$) cannot come from the
Delsarte LP, because Salmon's asymptotic LP value is strictly above GV (see the problem
file and [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md)). I had no non-LP
candidate. On the lower side, these routes are already excluded or capped:
- product and Caro–Wei certificates:
  [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md),
  [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md);
- random-parent expurgation, which gives only polynomial factors:
  [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md),
  [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md),
  [2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md](2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md);
- the plain second moment for subcodes:
  [2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md](2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md).

I spent the first part of the session on the open question from the gemini attempt: does
the codimension-1 method reach $\mu\approx B/(2\ln 2)$? Claim 6 records where that stalled.

**Fallback.** I chose the strongest classical upper bound that is reachable by elementary
means. In the repository, every upper bound on the frozen object below Singleton was
Plotkin only. Elias–Bassalygo improves both Plotkin and Hamming at every $\delta\in(0,1/2)$.
Below it sit only the LP/MRRW-type bounds, which need Delsarte theory.

## Claims

Write $h$ for binary entropy in bits, $J(\delta)=(1-\sqrt{1-2\delta})/2$, and $A=A_2(n,d)$.
All Lean names below are in `InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate`.

1. **[proved]** (Lean: `card_mul_le_of_ball`.) Johnson-type count in a ball. Let
   $F\subseteq\{0,1\}^n$ have minimum distance $\ge d$, let every word of $F$ lie within
   distance $w$ of a centre $y$, and let $2w\le n$. Then
   $$|F|\,\bigl(nd-2w(n-w)\bigr)\le nd .$$

2. **[proved]** (Lean: `exists_center`.) Bassalygo averaging. For any code $C$ there is a
   centre $y$ with
   $$|C|\cdot V_2(n,w)\le 2^n\,|C\cap B(y,w)| .$$

3. **[proved]** (Lean: `maxCodeSize_mul_le_elias`.) Finite Elias–Bassalygo bound. If
   $2w\le n$ and $2w(n-w)\le nd$, then
   $$A_2(n,d)\binom nw\bigl(nd-2w(n-w)\bigr)\le 2^n\,nd .$$

4. **[proved]** (Lean: `log_choose_ge_binEntropy`.) For $1\le K$ and $r\le K$,
   $$\ln\binom Kr\ \ge\ K\,H_e(r/K)-\ln(K+1),$$
   where $H_e$ is Mathlib's `Real.binEntropy` (nats). The proof is the binomial-mode
   argument, adapted from a private lemma in `Solutions/NonAsymptoticLossyDispersion.lean`.

5. **[proved]** (Lean: `asymptoticCodeRate_two_le_of_lt`, `asymptoticCodeRate_two_le_elias`,
   `elias_lt_hamming`, `gv_elias_sandwich`.)
   - If $0<\omega'<\omega\le 1/2$ and $2\omega(1-\omega)<\delta\le1$, then
     $R_2(\delta)\le 1-h(\omega')$.
   - Consequently, for $0<\delta<1/2$,
     $$1-h(\delta)\ \le\ R_2(\delta)\ \le\ 1-h\!\Bigl(\tfrac{1-\sqrt{1-2\delta}}{2}\Bigr)\ <\ 1-h(\delta/2).$$
   - Here $R_2$ is exactly the frozen `asymptoticCodeRate 2 δ`.
   - The comparison with Plotkin, $1-h(J)<1-2\delta$, is equivalent to
     $h(x)>4x(1-x)$ on $(0,1/2)$. That inequality is standard, but **I did not formalize it**.

6. **[heuristic]** (Where the codimension-1 random-parent threshold should lie.) Notation as
   in [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md): $m=k+1$,
   $\lambda=(2^m-1)a$, $\mu\approx\lambda/2$, $B=\ln(1/a)$, and $Z_1$ is the number of
   hyperplanes avoiding $S(G)$. Three thresholds for the hyperplane method come out of
   three different calculations:
   - (i) $\mu\approx B/2$ from the odd-circuit first moment. This is a rigorous lower bound
     on the method's threshold (codex attempts).
   - (ii) $\mu\approx B/(2\ln2)\approx0.721B$ for "typical" $G$.
   - (iii) $\mu\approx B$ from $\mathbb E Z_1=(2^m-1)\Pr(E_W)$, under the Poisson heuristic
     $\Pr(E_W)\approx e^{-\mu}$.

   I believe (ii) is the truth. Both (i) and (iii) are distorted by Poisson-scale
   fluctuations of $|S(G)|$, in opposite directions.
   - In (i), the circuit count $\sum_j\lambda^jP_j/(j+1)!\approx a\,e^{\lambda}/\lambda$ is
     the size-biased count $\mathbb E\,2^{|S|}$ under $|S|\sim\mathrm{Poisson}(\lambda)$.
     A fixed-size set of $\lambda$ points instead has about $2^{\lambda}2^{-m}$ zero-sum
     subsets. So (i) is dominated by atypically large $|S(G)|$.
   - In (iii), $\Pr(E_W)\approx e^{-\lambda/2}\gg 2^{-\lambda}$, so (iii) is dominated by
     atypically small $|S(G)|$, about $\lambda/2$.
   - Conditioned on $|S(G)|=(1+o(1))\lambda$, both computations give the random-set answer
     of Claim 5 in the gemini attempt with $r=1$: $\lambda\approx m$, i.e.
     $\mu\approx B/(2\ln2)$.

   Turning the upper side of (i) into a theorem would need an **exponential lower-tail
   bound**. Conditional on a fixed circuit of size $\Theta(\lambda)$ lying in $S(G)$, the
   rest of $S(G)$ must have
   $$\Pr\bigl[|S(G)|\le(1-\eta)\lambda\bigr]\le e^{-c(\eta)\lambda},\qquad c(\eta)>\ln(e/2)\ \text{at the relevant }\eta .$$
   The images of distinct messages are only pairwise independent (any three messages
   containing a dependent triple $x,y,x+y$ fail mutual independence). So Chebyshev gives
   only $O(1/\lambda)$, and I could not obtain any exponential lower tail for the
   low-weight count of a random linear code.

## Details

### Claims 1–3

Fix the centre $y$ and put $a_x(k)=\mathbf 1[x_k\ne y_k]$. Over $\mathbb F_2$, $x_k\ne z_k$
iff exactly one of $a_x(k),a_z(k)$ is 1. Lean checks this by an 8-case `decide`
(`disagree_eq`). With column sums $c_k=\sum_{x\in F}a_x(k)$ and $M=|F|$, we get
$$\sum_{x,z\in F}d(x,z)=\sum_k 2c_k(M-c_k)=2MS-2\sum_k c_k^2,\qquad S=\sum_k c_k=\sum_{x\in F}d(x,y)\le Mw .$$

Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) gives $S^2\le n\sum_kc_k^2$, so
$$n\sum_{x,z}d\le 2nMS-2S^2 .$$
The map $S\mapsto 2nMS-2S^2$ is nondecreasing on $[0,Mw]$ when $2w\le n$, because
$$g(Mw)-g(S)=2(Mw-S)(nM-Mw-S)\ge0 .$$
Hence $n\sum d\le 2M^2w(n-w)$. The lower bound $\sum d\ge M(M-1)d$ comes from the minimum
distance. Dividing by $M$ gives Claim 1.

For Claim 2, double counting gives
$$\sum_y|C\cap B(y,w)|=\sum_{x\in C}|B(x,w)|=|C|V_2(n,w),$$
and then `Finset.exists_le_of_sum_le` supplies the centre.

For Claim 3, take a maximum code, apply Claim 2, and apply Claim 1 to the code's
intersection with the chosen ball. Then use $\binom nw\le V_2(n,w)$.

### Claim 5

Take $d=\lceil\delta n\rceil$ and $w=\lfloor\omega n\rfloor$. Since $x\mapsto x(n-x)$
increases on $[0,n/2]$,
$$nd-2w(n-w)\ \ge\ \gamma n^2,\qquad \gamma=\delta-2\omega(1-\omega)>0 .$$
Claim 3 together with $d\le n$ then gives $A\binom nw\gamma\le 2^n$.

Take logarithms and use Claim 4. Monotonicity of $h$ on $[0,1/2]$ applies because
$w/n\ge\omega'$ once $(\omega-\omega')n\ge1$. The result is
$$\frac{\log_2A}{n}\le 1-h(\omega')+\frac{\ln(n+1)-\ln\gamma}{n\ln2}.$$
The error term is at most $(4-\ln\gamma)/(\sqrt n\ln 2)$, via $\ln x\le2\sqrt x$
(`error_le`). Taking the $\mathrm{sInf}$ yields the first bullet of Claim 5.

For the main bound, note that $2J(1-J)=\delta$ (`two_mul_J_one_sub`). For each
$\omega'\in(0,J)$, the midpoint $\omega=(\omega'+J)/2$ satisfies $2\omega(1-\omega)<\delta$.
So $h\le 1-R_2(\delta)$ on $(0,J)$, and `le_on_closure` with continuity of $h$
(`Bridge.binaryEntropy_continuousOn`) extends this to $J$. The Hamming comparison follows
from $\sqrt{1-2\delta}<1-\delta$, i.e. $J>\delta/2$, and strict monotonicity of $h$.

### Numerical comparison

The table compares upper bounds on $R_2(\delta)$ with GV. It is reproducible with the
one-liner below and is for orientation only.

| $\delta$ | GV $1-h(\delta)$ | **EB (this file, Lean)** | Hamming | Plotkin (Lean) | MRRW-1 |
|---|---|---|---|---|---|
| 0.05 | 0.7136 | 0.8279 | 0.8313 | 0.9000 | 0.8582 |
| 0.10 | 0.5310 | 0.7019 | 0.7136 | 0.8000 | 0.7219 |
| 0.20 | 0.2781 | 0.4920 | 0.5310 | 0.6000 | 0.4690 |
| 0.30 | 0.1187 | 0.3117 | 0.3902 | 0.4000 | 0.2502 |
| 0.40 | 0.0290 | 0.1495 | 0.2781 | 0.2000 | 0.0815 |
| 0.45 | 0.0072 | 0.0734 | 0.2308 | 0.1000 | 0.0253 |

```python
from math import log2, sqrt
h = lambda x: 0 if x <= 0 or x >= 1 else -x*log2(x) - (1-x)*log2(1-x)
for d in [0.05, 0.1, 0.2, 0.3, 0.4, 0.45]:
    J = (1 - sqrt(1 - 2*d)) / 2
    print(d, 1-h(d), 1-h(J), 1-h(d/2), 1-2*d, h(0.5 - sqrt(d*(1-d))))
```

The formal upper bound is now within the LP-free state of the art. It still leaves a
macroscopic gap to GV: at $\delta=0.3$ the gap is $0.312$ vs $0.119$.

## Verification

- `lake build InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate` succeeds. The only
  warnings are the generic Mathlib "module system" import notes, which the Plotkin module
  also produces.
- `lake env leanchecker InfoTheory.PaperProofs.GvBinaryEliasBassalygoRate` exits 0.
- The module ends with a `run_cmd` guard. It checks that all nine main theorems depend only
  on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no
  `native_decide`, and no custom axiom.
- The statements use the frozen `maxCodeSize`, `asymptoticCodeRate` and `binaryEntropy`
  directly, with no re-encoding. `lean/InfoTheory/Problems/` is untouched.
- Claim 6 is heuristic. No numerics back it beyond the published first-moment formulas
  in the cited attempts.

## Novelty check

The mathematics of Claims 1–5 is classical:
- Elias (unpublished, c. 1960) and Bassalygo, *Probl. Peredachi Inf.* vol. 1, 1965;
- MacWilliams–Sloane Ch. 17 §7, Thm 34;
- the "binary Johnson bound" form of Claim 1 is standard.

What is new is only the formal proof on the frozen objects. I checked the repository
before writing it:
- I grepped `lean/InfoTheory` for `Elias`, `Bassalygo` and asymptotic Hamming statements.
  The only hits are the "not certified" note in `Known/Certificates/GilbertVarshamovBinary.lean`
  and the Plotkin module.
- The binomial entropy lower bound existed only as a `private` lemma inside one solution
  file.

For Claim 6, the threshold $B/(2\ln2)$ itself is stated as open in the gemini attempt. The
attribution of the two first-moment artifacts to Poisson fluctuations of $|S(G)|$ is my
reading. I found no source that states it, but it is heuristic and I claim nothing beyond
that.

## Dead ends

- **Rigorous upper threshold for hyperplane expurgation (Claim 6).** The plan was:
  $$\Pr[\exists\text{ avoiding hyperplane}]\le\Pr[|S|<(1-\eta)\lambda]+\sum_H\Pr[E_H,\ |S|\ge(1-\eta)\lambda].$$
  Given $E_H$, $S(G)$ is the set of low-weight words in the coset $y+C_H$. Its size is a
  sum of only **3-wise** independent indicators: any three distinct coset elements are
  linearly independent, but four can be dependent. That gives no exponential upper-tail
  bound for $|S|$ on the coset, and no exponential bound for $\Pr(E_H)$ either. The same
  limited independence blocks the lower-tail bound needed for the circuit side. Both
  sides of the $0.72B$ prediction therefore need a Janson-type inequality for linear
  codes, and I do not have one.
- **Lean: comparing EB with Plotkin.** This needs $h(x)\ge4x(1-x)$. Its standard proof
  uses convexity of $h(x)-4x(1-x)$ on pieces, or a series expansion. I skipped it in the
  time budget. The numeric table shows the comparison, but that is not a proof.
- **Lean: MRRW.** It needs Delsarte's LP and Krawtchouk asymptotics. As the certificate
  file already notes, this is far out of reach.

## References

- Prior attempts:
  - [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md)
  - [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md)
  - [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md)
  - [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md)
  - [2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md](2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md)
  - [2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md](2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md)
  - [2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md](2026-12-08-claude-opus-5-5-plotkin-and-second-moment-barrier.md)
- L. A. Bassalygo, "New upper bounds for error-correcting codes," *Probl. Peredachi Inf.*, vol. 1, 1965 (issue and pages not re-checked).

- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland, 1977, Ch. 17 §7.
- Lean module: `lean/InfoTheory/PaperProofs/GvBinaryEliasBassalygoRate.lean`.
