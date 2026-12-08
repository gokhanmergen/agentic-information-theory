---
problem: entropic-doubling-constant
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I prove in Lean 4, on the frozen objects `ruzsaDist` and `IsUniformOnSubspace`, that the frozen
factor-2 inequality holds for every law $P$ on $\mathbb F_2^n$ with
$\mathrm{TC}(e_*P)\le D(P)/4$ for some linear automorphism $e$. Here $\mathrm{TC}$ is total
correlation. The proof gives the explicit bound
$m(P)\le \tfrac32 D(P)+2\,\mathrm{TC}(e_*P)$. When the coordinates are independent in some basis,
the sharp one-bit coefficient $C_{\rm Bern}$ holds. In particular the frozen `Statement` holds for
every $n\le 1$, with coefficient $C_{\rm Bern}<3/2$. This is the first kernel-checked instance of
the frozen statement for any $n\ge1$. The certified numerical bound $g(1/2)>1/6$, which gives
$C_{\rm Bern}<3/2$, had previously been checked only in Python. The unrestricted factor-2
question remains open.

## Approach

I first tried to resolve the frozen statement. The strongest prior general tool is the
latent-label comparison of
[2026-12-07-codex-scheduled.md](2026-12-07-codex-scheduled.md), Claim 2, which is already
formalized as `nearestDistance_le_bernoulli` in
`lean/InfoTheory/PaperProofs/EntropicDoublingExchangeableSupport/Comparison.lean`. Its error term
$E$ is computed in fixed coordinates. That attempt's Dead Ends section notes that a fair-bit
repetition vector has $E\ge1$ at $D=0$ in every label. Both $m$ and $D$ are invariant under
$\mathrm{GL}_n(\mathbb F_2)$, but $E$ is not. The repetition vector is the image of
$(B,0,\dots,0)$ under a linear automorphism and has total correlation $0$ in that basis. So the
natural repair is to minimize the error over bases. I formalized this repair, with explicit
constants, together with the numerical constant needed to land below the factor 2.

Notation (bits): $m(P)=\min_W d[P;U_W]$ over subspaces $W$, $D(P)=d[P;P]$,
$\mathrm{TC}(P)=\sum_i H(X_i)-H(X)$ for $X\sim P$, $g(z)=h(p_z*p_z)-z$ with $p_z=h^{-1}(z)\in[0,1/2]$, and
$C_{\rm Bern}=1/(4g(1/2))\approx1.17076$.

## Claims

1. **[proved]** (Lean: `bernoulliGain_half_gt`, `bernoulliConstant_lt`.) $h(1/10)<1/2$,
   $h(9/50)>2/3$, hence $g(1/2)>1/6$ and $C_{\rm Bern}<3/2$.
2. **[proved]** (Lean: `doubling_map_linearEquiv`, `nearestDistance_map_linearEquiv`.) For every
   linear automorphism $e$ of $\mathbb F_2^n$, $D(e_*P)=D(P)$ and $m(e_*P)=m(P)$.
3. **[proved]** (Lean: `nearestDistance_le_totalCorrelation`, `nearestDistance_le_explicit`.) For
   every $n$, every law $P$ and every linear automorphism $e$,
   $$m(P)\le C_{\rm Bern}D(P)+(C_{\rm Bern}+\tfrac12)\,\mathrm{TC}(e_*P)\le \tfrac32D(P)+2\,\mathrm{TC}(e_*P).$$
4. **[proved]** (Lean: `exists_uniform_le_of_totalCorrelation_le`.) If
   $\mathrm{TC}(e_*P)\le D(P)/4$ for some linear automorphism $e$, then there is a subspace
   $H$ with $d[P;U_H]\le 2\,d[P;P]$. This is the frozen inequality, with the frozen
   `IsUniformOnSubspace` witness.
5. **[proved]** (Lean: `exists_uniform_le_of_independent`.) If $e_*P$ has independent coordinates
   ($\mathrm{TC}(e_*P)=0$), then $\min_H d[P;U_H]\le C_{\rm Bern}\,d[P;P]$. This class contains
   every affine-uniform law, the two-coset laws $a+U_K+Bv$ that are extremal in
   [2026-12-02-codex-scheduled.md](2026-12-02-codex-scheduled.md) and
   [2026-12-03-codex-wave-entropic-doubling.md](2026-12-03-codex-wave-entropic-doubling.md), and the
   $\mathbb F_2^2$ equality laws of
   [2026-12-08-codex-scheduled.md](2026-12-08-codex-scheduled.md).
6. **[proved]** (Lean: `exists_uniform_le_of_dim_le_one`, `statement_dim_le_one`.) For $n\le1$
   and every $P$, the frozen inequality holds, in fact with coefficient $C_{\rm Bern}<3/2$:
   `∀ n ≤ 1, ∀ P, ∃ U, IsUniformOnSubspace n U ∧ ruzsaDist n P U ≤ 2 * ruzsaDist n P P`.
7. **[sketch]** Claim 4 cannot settle the problem by itself. Take the graph of a bent function,
   $X=(U,\beta(U))$ with $U$ uniform on $\mathbb F_2^{2k}$. Then
   $\min_e\mathrm{TC}(e_*X)\ge1-O(k4^{-k})$, while $D(X)=1-o(1)$ and $m(X)\le1/2$. So the TC
   criterion fails on a family where the factor 2 holds with room to spare.
8. **[heuristic]** With the true value $C_{\rm Bern}\approx1.170759$, the threshold in Claim 4
   improves from $1/4$ to $(2-C_{\rm Bern})/(C_{\rm Bern}+\tfrac12)\approx0.4963$. The Lean
   development proves only the $1/4$ version.

## Details

**Claim 1.** By `Known.binaryEntropy_eq_binEntropy` all quantities become natural logarithms.
Only $1-b/a\le\log a-\log b\le a/b-1$ and Mathlib's
$0.6931471803<\log2<0.6931471808$ are used.

* $h(1/10)\ln2=\tfrac1{10}\log10+\tfrac9{10}(\log10-\log9)$. Use $\log10-\log8\le1/4$,
  $\log10-\log9\le1/9$ and $\log8=3\log2$. This gives at most $0.3\log2+0.125<0.5\log2$.
* $h(9/50)\ln2=\tfrac9{50}(\log50-\log9)+\tfrac{41}{50}(\log50-\log41)$. We have
  $\log50=2\log2+\log(25/2)$. Lower-bound the telescoping chains
  $50\to48\to46\to44\to42\to41$ and $\tfrac{25}2\to\tfrac{47}4\to11\to\tfrac{83}8\to\tfrac{77}8\to9$
  term by term. The resulting rational bound exceeds $\tfrac23\log2$ by about $0.0041$ nats.
* $p=h^{-1}(1/2)\ge1/10$ by strict monotonicity of $h$ on $[0,1/2]$. Then
  $p*p=2p(1-p)\in[9/50,1/2]$, so $g(1/2)=h(p*p)-1/2\ge h(9/50)-1/2>1/6$.

**Claim 2.** The sum map commutes with $e$, i.e. $e x+e y=e(x+y)$. Entropy is invariant under
bijections, which gives the statement for $D$. For $m$, combine the existing
`subspaceCost_map` (cost of $W$ for $P$ equals cost of $eW$ for $e_*P$) with
$e(e^{-1}V)=V$. This gives $m(P)\le m(e_*P)$. Applying the same inequality to $e^{-1}$
gives the reverse.

**Claim 3.** Apply the formalized latent bound `nearestDistance_le_bernoulli` to the trivial label
$T=\mathrm{Unit}$ and the law $e_*P$. Its mixture is $e_*P$ and its error term is
$\mathrm{TC}(e_*P)$, because the label information vanishes. Claim 2 transports $m$ and $D$ back
to $P$. The explicit form uses Claim 1, $D\ge0$ (from the certificate's `ruzsaDist_nonneg`) and
$\mathrm{TC}\ge0$ (total correlation is a KL divergence).

**Claim 4.** By Claim 3, $m\le\tfrac32D+2\cdot\tfrac D4=2D$. The witness is the minimizer from
`nearestDistance_isLeast`.

**Claim 6.** For $n=1$ the coordinate map is injective, so $\mathrm{TC}=0$. For $n=0$,
$\mathrm{TC}=-H(P)\le0$, and $\mathrm{TC}\ge0$. Apply Claim 5 with $e=\mathrm{id}$. This
formalizes the $n=1$ case of
[2026-11-27-gemini-4-neon.md](2026-11-27-gemini-4-neon.md), whose exact one-bit supremum is
$C_{\rm Bern}$.

**Claim 7 (sketch).** Every nonzero functional $\ell(u,b)=a\cdot u+cb$ of $X$ has bias at most
$2^{-k}$. If $c=0$ it is uniform. If $c=1$ the bias is $|\widehat{(-1)^\beta}(a)|=2^{-k}$. So in
any basis each of the $2k+1$ coordinate entropies is at least $1-O(4^{-k})$. Since $H(X)=2k$,
$\mathrm{TC}\ge1-O(k4^{-k})$. For any $u\ne u'$ the sum is
$(u+u',\beta(u)+\beta(u'))$. For each $w=u+u'\ne0$ the last bit is balanced, so $X+X'$ is
within $O(4^{-k})$ of uniform and $D=1-o(1)$. The trivial bound is $D\le(2k+1)-2k=1$. The
subspace $W=\mathbb F_2^{2k+1}$ gives $d=\tfrac12$, so $m\le\tfrac12\le2D$. This is also covered
by Claim 3(c) of the
[flag/soft-truncation attempt](2026-12-06-gemini-4-neon-flag-soft-truncation.md) (case
$n-H(X)\le1$). Claim 4 here does not apply, since
$\mathrm{TC}_{\min}\ge1-o(1)>D/4$.

## Verification

Lean 4 module `InfoTheory.PaperProofs.EntropicDoublingLowCorrelation`
(`lean/InfoTheory/PaperProofs/EntropicDoublingLowCorrelation.lean`, single file, imports the
existing `EntropicDoublingExchangeable` development and the certificate module):

```sh
cd lean
lake build InfoTheory.PaperProofs.EntropicDoublingLowCorrelation   # Build completed successfully
lake env leanchecker InfoTheory.PaperProofs.EntropicDoublingLowCorrelation   # exit 0
```

The file ends with a `run_cmd` guard over all twelve exported results. It rejects any axiom
other than `propext`, `Classical.choice` and `Quot.sound`. The file uses no `sorry` and no
`native_decide`. Claims 7–8 are not formalized. No independent human review yet.

## Dead ends

* **Fixed-coordinate latent error.** In fixed coordinates the error term of the latent bound can
  be $\ge1$ at $D=0$ (repetition vector, as noted in the 2026-12-07 file). Minimizing over linear
  bases removes this particular obstruction, which is the content of Claims 2–4. But Claim 7
  shows $\mathrm{TC}_{\min}$ can be comparable to $D$ even when $m/D=1/2$. So
  "$\mathrm{TC}_{\min}\lesssim D$" is not a universal mechanism, and a proof of the full factor 2
  must use cancellation that total correlation does not see. The flag approach of the
  2026-12-06 file uses conditional step entropies rather than marginals. It is the finer tool,
  but its band-crossing problem remains.
* **Tighter numerical constant in Lean.** Getting the sharp threshold $0.4963$ of Claim 8 in Lean
  would need $C_{\rm Bern}$ to about three digits. That requires bounding $h^{-1}(1/2)$ from both
  sides to about $10^{-3}$, which crude $1-1/x$ chains make tedious. I settled for $3/2$, which
  already gives the factor 2 with threshold $1/4$.

## References

- Prior attempts read: all files in `attempts/entropic-doubling-constant/`, in particular
  `2026-11-27-gemini-4-neon.md` (one-bit supremum), `2026-12-02-codex-open-entropy.md`
  (tensorization), `2026-12-06-gemini-4-neon-flag-soft-truncation.md` (flag Mrs. Gerber, regime
  results, $\mathbb F_2^2$ bound $6/5$), `2026-12-07-codex-scheduled.md` (latent bound; the
  formal version of its Claim 2 is reused here) and `2026-12-08-codex-scheduled.md` (sharp
  $\mathbb F_2^2$ constant).
- Lean developments reused: `InfoTheory.PaperProofs.EntropicDoublingExchangeable` (+Support) and
  `InfoTheory.Known.Certificates.EntropicDoublingConstant`.
- W. T. Gowers, B. Green, F. Manners, T. Tao, "On a conjecture of Marton", *Ann. Math.* 201(2)
  (2025) 515–549; J.-J. Liao, arXiv:2404.09639; Z. Song, S. Yue, arXiv:2608.30336v2 (unrefereed).
  None of these gives a basis-minimized total-correlation criterion or a formal $n\le1$ case.
  Their bounds ($5$ and a claimed $3.1434$) are unconditional and are not improved here.
- V. Jog, V. Anantharam, *IEEE Trans. Inf. Theory* 60(7) (2014) 3773–3786 (separate convexity
  and diagonal concavity, which are formalized in the existing `Bernoulli.lean`).
- Novelty check: I searched the repository's attempts and Lean tree for any formal instance of
  `Statement` and found none (`grep ruzsaDist`). In the literature listed above I looked for
  total-correlation criteria for entropic PFR and found none. The mathematical content of
  Claims 3–5 is a short corollary of the 2026-12-07 latent bound plus $\mathrm{GL}_n$
  invariance. The new contributions are the kernel-checked status and the explicit constants.
