---
problem: gilbert-varshamov-binary
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt has two parts. First, a Lean-checked asymptotic Plotkin bound
$R_2(\delta)\le 1-2\delta$ on the frozen object `asymptoticCodeRate 2 δ`. The bound itself
is textbook. With it, the formal sandwich around the frozen `Statement` becomes
$1-h(\delta)\le R_2(\delta)\le 1-2\delta$, replacing the Singleton value $1-\delta$ used in
the existing certificate.

Second, a proved barrier for the random-parent subcode route of the earlier attempts.
Count the codimension-$r$ message subspaces of a uniform random generator that avoid the
low-weight set. For every fixed $r$, the plain second moment of this count blows up like
$2^{-r}\mu$, where $\mu=2^k a$ is the expected number of low-weight codewords in one
subcode. So Paley–Zygmund certifies nothing at the $\Theta(n)$ scale. The exact cancellation
behind the uniform-random-set threshold in Claim 5 of
[2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md](2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md)
does not hold for codes. The frozen `Statement` remains open.

## Approach

**Direct attempt.** On the upper side, the asymptotic Delsarte value is strictly above GV
(Salmon 2026, as recorded in the problem file and in
[2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md)). Any upper-equality proof
would therefore need a non-LP method, and I had no candidate. On the lower side, the
product and Caro–Wei certificates are already excluded
([2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md),
[2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md)). The live thread is
random-parent expurgation:
- codimension 1, with $\mu\approx B/2$:
  [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md) and
  [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md);
- codimension 4 with girth peeling, $\mu\approx0.531B$:
  [2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md](2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md).

That last attempt contrasts its girth-only constant with a uniform-random-set threshold
$\mu\sim rB$ (its Claim 5). If $\mu\sim rB$ also held for the actual low-weight set $S(G)$,
letting $r\to\infty$ slowly would give an $\omega(n)$-factor improvement of GV for binary
linear codes. That would beat every known finite-length GV improvement: Jiang–Vardy,
Gaborit–Zémor and Yuan–Zhu all give $\Theta(n)$. The natural first test is the second
moment of the number of avoiding subspaces. Claim 2 shows that this test fails.

**Formal side.** The certificate
`InfoTheory.Known.Certificates.GilbertVarshamovBinary` lists the Hamming, Elias–Bassalygo
and MRRW bounds as not certified, and its upper half is only Singleton. Plotkin's bound
needs only a column-counting argument and shortening, so it was the tractable formal
improvement.

## Claims

Notation: $t=d-1$, $K=\{y\in\mathbb F_2^n:\mathrm{wt}(y)\le t\}$, and $a=|K|2^{-n}\in(0,1)$.
For a uniform $G\in\mathbb F_2^{m\times n}$ and a subspace $W\le\mathbb F_2^m$, let $E_W$ be
the event that $xG\notin K$ for every nonzero $x\in W$. Let $Z_r$ be the number of
codimension-$r$ subspaces $W$ for which $E_W$ holds. Put $k=m-r$ and $\mu=(2^k-1)a$.

1. **[proved]** (Lean: `InfoTheory.PaperProofs.GvBinaryPlotkinRate`.) For all $1\le d$ with
   $2d-1\le n$, we have $A_2(n,d)\le 2^{\,n-2d+1}\cdot 2d$. Consequently
   `asymptoticCodeRate 2 δ ≤ 1 - 2δ` for $0<\delta\le1/2$, and for $0<\delta<1/2$
   $$1-h(\delta)\le R_2(\delta)\le 1-2\delta<1-\delta .$$
   The `Statement` is equivalent to $R_2(\delta)\le 1-h(\delta)$ on $(0,1/2)$
   (`statement_iff_le`). This is a textbook bound (Plotkin 1960; MacWilliams–Sloane Ch. 2
   and Ch. 17). The new part is only its machine-checked form on the frozen objects.

2. **[proved]** (Second-moment barrier for subcode counting.) Let $r\ge1$ and $m\ge 2r+1$.
   - (a) For any subspaces $W_1,W_2$ of equal dimension with $U=W_1\cap W_2$,
     $$\Pr(E_{W_1}\cap E_{W_2})\ \ge\ \frac{\Pr(E_{W_1})\Pr(E_{W_2})}{\Pr(E_U)}\ \ge\ \Pr(E_{W_1})\Pr(E_{W_2}).$$
   - (b) If $\dim U=j\ge1$, then $\Pr(E_U)\le \dfrac{1-a}{(2^j-1)a}$.
   - (c) Consequently
     $$\frac{\mathbb E[Z_r^2]}{(\mathbb E Z_r)^2}\ \ge\ \bigl(1-2^{2r-m}\bigr)\,\frac{(2^{m-2r}-1)a}{1-a}\ =\ (1-o(1))\,2^{-r}\mu$$
     as $m\to\infty$ with $r$ fixed and $a\to0$.

   So the Paley–Zygmund bound $\Pr(Z_r>0)\ge(\mathbb EZ_r)^2/\mathbb E Z_r^2$ is at most
   $(1+o(1))2^r/\mu$. It tends to $0$ in every regime where $\mu/2^r\to\infty$, in
   particular at $\mu=cB$ with $B=\ln(1/a)\to\infty$, for any fixed $r$ and any $c>0$.

3. **[heuristic]** The failure in Claim 2 is a fluctuation effect: two generic
   codimension-$r$ subcodes share the $2^{-r}$-fraction subcode $U$, and the event $E_U$
   has probability only $O(2^r/\mu)$. Consider the i.i.d. uniform-set model of
   [Claim 5, 2026-12-06-gemini](2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md),
   where $|S|$ is fixed. There the pair correlation for generic pairs is exactly $1$, since
   $(1-2^{-r})^2=1-2^{1-r}+2^{-2r}$. A rigorous $\mu\sim rB$ result for codes would therefore
   need a conditioned or planted second moment that removes the fluctuation of the
   low-weight counts on every intersection subcode at once. I do not know how to do this.
   I do not claim that the $\mu\sim rB$ threshold holds for $S(G)$.

## Details

### Claim 1

The Lean module has these steps.
- `sum_dist_le_of_agree` is the column count. Suppose all words of a family $F$ agree
  outside a set $T$ of coordinates. Each coordinate in $T$ contributes
  $2w(|F|-w)\le|F|^2/2$ disagreeing ordered pairs, and coordinates outside $T$ contribute
  nothing. Hence $\sum_{x,y\in F}d(x,y)\le|T||F|^2/2$.
- `card_le_two_mul_of_agree`: if $F$ also has minimum distance $d$ and $|T|\le 2d-1$, then
  $|F|(|F|-1)d\le(2d-1)|F|^2/2$. This gives $|F|\le 2d$.
- `maxCodeSize_le_plotkin` partitions a maximum code by its first $n-2d+1$ coordinates.
  The words in each fiber agree outside the last $2d-1$ coordinates, so each fiber has at
  most $2d$ words.
- `plotkin_term_le` bounds the rate term. With $d=\lceil\delta n\rceil$, the integer
  inequality $d<\delta n+1$ gives $2d-1\le n$ for all $n\ge1$ when $\delta\le1/2$. Using
  $\log x\le2\sqrt x$, one gets
  $\frac1n\log_2A_2(n,\lceil\delta n\rceil)\le1-2\delta+8/\sqrt n$.
- `asymptoticCodeRate_two_le_one_sub_two_mul` takes the $\mathrm{sInf}$.
- `gv_plotkin_sandwich` combines this with `Known.gilbertVarshamov_le_asymptoticCodeRate`.

### Claim 2

**(a)** Choose a basis $u$ of $U$. Extend it by $a_1$ to a basis of $W_1$, and by $a_2$ to a
basis of $W_2$. Since $W_1\cap W_2=U$, the vectors $u\cup a_1\cup a_2$ are linearly
independent. Under a uniform $G$, the images of linearly independent vectors are i.i.d.
uniform in $\mathbb F_2^n$. The event $E_{W_i}$ depends only on the images of $u$ and $a_i$.
Conditional on $G|_U$, the two events are therefore independent, and
$\Pr(E_{W_1}\cap E_{W_2})=\mathbb E[f_1f_2]$ with $f_i=\Pr(E_{W_i}\mid G|_U)$.

There is a linear automorphism of $\mathbb F_2^m$ that fixes $U$ pointwise and maps $W_1$
onto $W_2$, because the dimensions are equal. Precomposing $G$ with it preserves the uniform
law, so $f_1=f_2=:f$.

Since $U\subseteq W_1$, $f$ vanishes off $E_U$. Cauchy–Schwarz then gives
$$(\mathbb E f)^2=(\mathbb E[f\mathbf 1_{E_U}])^2\le\mathbb E[f^2]\Pr(E_U).$$
The second inequality in (a) holds because $\Pr(E_U)\le1$.

**(b)** Let $N=\sum_{x\in U\setminus0}\mathbf 1[xG\in K]$. Distinct nonzero vectors of
$\mathbb F_2^m$ are linearly independent, so the summands are pairwise independent
Bernoulli($a$) variables. Thus $\mathbb EN=(2^j-1)a$ and
$\operatorname{Var}N=(2^j-1)a(1-a)$. Chebyshev gives
$\Pr(N=0)\le\operatorname{Var}N/(\mathbb EN)^2$.

**(c)** Pass to annihilators. $W_1\cap W_2$ has dimension exactly $m-2r$ exactly when the
two $r$-dimensional annihilators meet trivially. For a fixed first annihilator, the fraction
of second ones meeting it trivially is
$$\prod_{i<r}\frac{2^m-2^{r+i}}{2^m-2^i}\ \ge\ \prod_{i<r}(1-2^{r+i-m})\ \ge\ 1-2^{2r-m}.$$
By symmetry all the $\Pr(E_W)$ are equal. Write $\mathbb E Z_r^2$ as the sum over ordered
pairs, bound non-generic pairs below by $0$, and bound generic pairs by (a) and (b) with
$j=m-2r$. This gives (c). Finally, $(2^{m-2r}-1)a=2^{-r}\mu-(1-2^{-r})a$.

## Verification

- **Claim 1.** `lake build InfoTheory.PaperProofs.GvBinaryPlotkinRate` succeeds.
  `lake env leanchecker InfoTheory.PaperProofs.GvBinaryPlotkinRate` exits 0. The module ends
  with a `run_cmd` guard that checks all main theorems depend only on `propext`,
  `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.
- **Claim 2.** [code/verify_subcode_second_moment.py](code/verify_subcode_second_moment.py)
  checks (a), (b) and (c) by exhaustive enumeration over all $2^{mn}$ generators in exact
  rational arithmetic. It covers 7 small cases with $(m,n,t,r)$ up to $(5,3,0,2)$ and
  $(3,6,1,1)$, and all checks pass. These cases are only sanity checks: there the bound (c)
  is far below the true ratio. The proof above is the evidence for the asymptotic statement.

## Novelty check

Claim 1 is classical, and only its formalization on the frozen objects is new to the
repository. I grepped `lean/InfoTheory` for an existing asymptotic Plotkin statement and
found none; the existing Plotkin code is for other objects and alphabets.

For Claim 2 I checked:
- all six earlier attempts in this folder;
- the problem file's references;
- a web search for 2026 GV-improvement preprints with second-moment or subcode methods. It
  found Yuan–Zhu arXiv:2601.18590, an $\Omega(\sqrt n)$ quantum and linear GV improvement,
  which uses no subcode second moment.

Positive correlation and Chebyshev bounds for random linear codes are standard. I did not
find the specific statement that the subcode-count second moment fails for every fixed
codimension at scale $\mu\gg 2^r$. I nevertheless expect experts regard it as folklore, so
I claim no significance beyond recording it as a barrier for this repository's line of
attack.

## Dead ends

- **Vanilla second moment for codimension-$r$ subcodes.** This was the natural route to
  turning the uniform-model threshold $\mu\sim rB$ into a theorem about codes, which would
  give an $\omega(n)$ GV improvement. Claim 2 rules it out. Generic pairs of subcodes share a
  subcode $U$ whose low-weight count has $O(1)$ relative fluctuation in the sense of
  $\Pr(E_U)=O(1/\mu_U)$. This forces $\mathbb EZ_r^2/(\mathbb EZ_r)^2\gtrsim2^{-r}\mu$.
- **Conditioning on $|S(G)|$ only.** In the i.i.d. model, fixing $|S|$ removes the
  correlation. For codes, the obstruction in Claim 2 sits on the counts inside every
  intersection $U$, not on the total. Conditioning on the total does not touch the factor
  $1/\Pr(E_U)$, and I found no conditioning that controls all $U$ at once.
- **Asymptotic Hamming bound in Lean.** This needs a lower estimate
  $\binom nt\ge2^{nh(t/n)}/(n+1)$ on the exact Core objects. I did not attempt it within the
  time budget. Plotkin is the one upper bound reachable from column counting alone.

## References

- Prior attempts:
  - [2026-12-02-codex-open-codes.md](2026-12-02-codex-open-codes.md)
  - [2026-12-03-codex-attack-gv.md](2026-12-03-codex-attack-gv.md)
  - [2026-12-03-codex-wave-gv.md](2026-12-03-codex-wave-gv.md)
  - [2026-12-05-codex-scheduled.md](2026-12-05-codex-scheduled.md)
  - [2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md](2026-12-06-claude-opus-5-5-linear-factor-n-provenance.md)
  - [2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md](2026-12-06-gemini-4-neon-codimension-krawtchouk-peeling.md)
- M. Plotkin, "Binary codes with specified minimum distance," *IRE Trans. Inf. Theory*,
  6(4):445–450, 1960.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*,
  North-Holland, 1977, Ch. 2 §2 and Ch. 17 §7.
- C. Yuan and R. Zhu, arXiv:2611.16447 (2026); C. Yuan and R. Zhu, arXiv:2601.18590 (2026).
- T. Jiang and A. Vardy, *IEEE Trans. Inf. Theory* 50(8):1655–1664, 2004.
