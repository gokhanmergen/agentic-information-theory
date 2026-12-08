---
problem: dmc-zero-rate-error-exponent
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt does not resolve the conjecture. By the 2026-12-06 gemini reduction, the frozen
statement is equivalent to binary Gilbert–Varshamov tightness. What it adds is a kernel-checked
Lean proof about the **exact Core object** `InfoTheory.expurgatedExponent` that appears in
`InfoTheory.Problems.DmcZeroRateErrorExponent.Statement`, for every binary-input DMC
`W : DMC Bool β`:

- `E_ex(W, R)` has the closed form $\sup_{\rho\ge1}\{-\rho\log_2\frac{1+z^{1/\rho}}2-\rho R\}$,
  where $z$ is the Bhattacharyya coefficient.
- For every $n$, $E_{\rm ex}(W^{\otimes n}, nR) = n\,E_{\rm ex}(W,R)$, so block expurgation gains
  nothing.

The weighted Hamming-kernel PSD inequality and the codebook energy bound are proved along the
way. **The mathematics is classical** (Jelinek 1968; Claim 2 of `2026-12-02-codex-cat-reliability.md`).
The new part is the formal certificate on the frozen object. It checks a modeling choice that the
problem file's audit note asserts without proof: the single-letter $E_{\rm ex}$ in the Lean
statement equals the multi-letter bound used in SGB's 1967 conjecture.

## Approach

The direct attack (priority 1) is blocked. Claim 3(c) of
`2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md` reduces the frozen statement to
$\delta_-(R)=\delta_{\rm GV}(R)$ for all $R\in(0,1)$. That is the binary GV-tightness problem
(`gilbert-varshamov-binary`), and I have no new idea for it. I briefly tried to prove the
`[conjectural]` global concavity of $A_W(\rho)$ from that file. It did not close; see Dead Ends.
So I spent the budget on the formal layer. Every earlier attempt uses the closed form
$e_z(R)$ for `expurgatedExponent` and the PSD energy bound
$M+2\sum_{i<j}z^{d_{ij}}\ge M^2((1+z)/2)^n$, but neither had been checked against the Core
definitions. The Core certificate
`Known/Certificates/DmcZeroRateErrorExponent.lean` lists only finiteness facts and $E_r\le E$ for
these objects.

## Claims

Let $W:\{0,1\}\to\mathcal Y$ be any binary-input DMC (zeros allowed) and let
$z=\sum_y\sqrt{W(y|1)W(y|0)}\in[0,1]$.

1. **[proved]** (Lean: `hamming_kernel_psd`.) For every $n$, every real $\mu$ on $\{0,1\}^n$ and
   every $0\le t\le1$:
   $$\sum_{x,x'}\mu(x)\mu(x')\,t^{d_H(x,x')}\ \ge\ \Big(\frac{1+t}2\Big)^n\Big(\sum_x\mu(x)\Big)^2 .$$
   Equality holds for uniform $\mu$ (Lean: `qform_uniform`).
2. **[proved]** (Lean: `codebook_energy`.) For every indexed codebook $c:[M]\to\{0,1\}^n$,
   repetitions allowed, $\sum_{i,j}t^{d_H(c_i,c_j)}\ge M^2((1+t)/2)^n$.
3. **[proved]** (Lean: `expurgatedExponent_binary_eq`.)
   `expurgatedExponent W R = sSup {−ρ log₂((1 + z^{1/ρ})/2) − ρR : ρ ≥ 1}` for every real $R$.
   The uniform input is optimal for every $\rho$. In particular, the $E_{\rm ex}$ term of the
   frozen statement depends on $W$ only through $z$.
4. **[proved]** (Lean: `expurgatedExponent_power`.) For every $n\in\mathbb N$ and $R\in\mathbb R$,
   `expurgatedExponent (W.power n) (n * R) = n * expurgatedExponent W R`. The $n$-letter
   expurgated exponent per letter therefore equals the single-letter one, so the frozen statement
   with single-letter $E_{\rm ex}$ is the same conjecture as the multi-letter SGB/Dalai–Polyanskiy
   form for binary inputs.
5. **[numerical-evidence]** I searched for violations of global concavity of
   $A_W(\rho)=\max_q E_0(\rho,q;W)$ (gemini Claim 5, `[conjectural]`) over 1500 random
   $2\times k$ channels, $k\le5$, including near-zero entries, at $\rho\in(0,30]$. The largest
   slope increase was $1.1\times10^{-13}$, at degenerate identical-row channels. This is
   consistent with the conjecture and adds an independent search to the evidence.

## Details

**Lean module.** `lean/InfoTheory/PaperProofs/DmcBinaryExpurgationSingleLetter.lean`, namespace
`InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter`, 27 theorems. It imports only
`InfoTheory.Core`. It ends with a `run_cmd` guard that allows only `propext`,
`Classical.choice` and `Quot.sound`. It contains no `sorry` and no `native_decide`.

*Claim 1.* The proof is by induction on $n$. Split $x=(b,u)$ with `Fin.consEquiv`, and put
$f=\mu(1,\cdot)$, $g=\mu(0,\cdot)$, with $Q$ the $n$-letter quadratic form. Then
$$Q_{n+1}(\mu)=Q(f)+Q(g)+t\,(Q(f,g)+Q(g,f))=\tfrac{1+t}2\,Q(f+g)+\tfrac{1-t}2\,Q(f-g).$$
The induction hypothesis applies to both $f+g$ and $f-g$, since it is stated for arbitrary real
weights. The second term is $\ge0$ because $t\le1$. Uniform optimality follows by factorizing
$\sum_{x,x'}\prod_i\frac14\,t^{[x_i\ne x_i']}$ with `Fintype.prod_sum` twice.

*Claim 2.* Apply Claim 1 to the fibre-count weights $\mu(x)=\#\{i:c_i=x\}$.

*Claims 3–4.* For words $x,x'$, the Bhattacharyya sum of `W.power n` factorizes as
$\prod_i\sum_y\sqrt{W(y|x_i)W(y|x'_i)}=z^{d_H(x,x')}$ (`power_pair_bhatt`, via `Real.sqrt_prod`
and `Fintype.prod_sum`). Raising this to the power $1/\rho$ gives $(z^{1/\rho})^{d_H}$. With
$t=z^{1/\rho}\in[0,1]$, Claim 1 bounds every $n$-letter objective below by
$((1+t)/2)^n$, and the uniform law attains this bound. In one letter the same fact is
$q^2+(1-q)^2+2tq(1-q)-\frac{1+t}2=\frac{1-t}2(2q-1)^2$.

The bookkeeping lemma `sSup_eq_of_dominated` covers both suprema. Suppose $A\subseteq S$ is
nonempty and every element of $S$ is dominated by an element of $A$. Then $\operatorname{sSup}S=\operatorname{sSup}A$ in
`ℝ`. This includes the unbounded case, where Mathlib's `sSup` returns 0 for both. The factor $n$
comes out by `Real.sSup_smul_of_nonneg`. No positivity of $W$ or of $R$ is needed, so the
identities hold for every binary-input `DMC`, including the Z-channel and the BEC.

**Build.** From `lean/`, run `lake build InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter`.
It reports "Axiom guard passed for 27 theorems" and "Build completed successfully".
`lake env leanchecker InfoTheory.PaperProofs.DmcBinaryExpurgationSingleLetter` exits with 0.

**Claim 5.** Run `code/check_binary_A_concavity.py` (seed 1); the output is in
`code/check_binary_A_concavity.log`. $A_W$ is computed by bounded scalar minimization of
$Z(\rho,q)$ over $q$, plus the value at $q=1/2$. Concavity is tested by the sign of successive
slope differences on a 100-point grid. This is floating-point evidence on a finite grid, not a
proof.

## Verification

- Claims 1–4 are kernel-checked. Lean's checker validates the proof steps; it does not validate
  the modeling. The theorems are stated directly on `InfoTheory.expurgatedExponent`,
  `InfoTheory.DMC.power` and `ProbDist`, exactly as `Problems/DmcZeroRateErrorExponent.lean`
  uses them.
- **Novelty check.** I consulted Jelinek, "Evaluation of expurgated bound exponents" (IEEE T-IT,
  1968), as cited in the problem audit note, and Claim 2 of `2026-12-02-codex-cat-reliability.md`.
  I checked the Core certificate file. I grepped `lean/InfoTheory/{Known,Bridge,PaperProofs}`
  for `expurgatedExponent` and found only the finiteness lemmas in the certificate, so there was
  no prior formal statement. I also ran a web search for 2025–2026 work on low-rate reliability
  of binary-input channels. It turned up only Moeini–Dalai–Guillén i Fàbregas (arXiv:2603.01736)
  on universality, already recorded in the problem file, and the classical Barg–McGregor and
  Dalai–Polyanskiy papers. **None of Claims 1–4 is new mathematics.**

## Dead ends

- **Global concavity of $A_W$ via perspectives.** Csiszár's identity gives
  $A_W(\rho)=\rho\,C_{1/(1+\rho)}(W)=\max_P h_P(\rho)$ with
  $h_P(\rho)=\min_Q\sum_xP_x\,\rho D_{1/(1+\rho)}(W_x\|Q)$ (Csiszár α-mutual information). Each
  $\rho D_{1/(1+\rho)}(W_x\|Q)=(1+\rho)f(1/(1+\rho))$ is the perspective of the concave
  $f(\lambda)=-\log\sum_yW_x^\lambda Q^{1-\lambda}$, so each $h_P$ is concave in $\rho$ `[sketch]`.
  The maximum over $P$ destroys this, as the gemini $3\times3$ counterexample shows. Equivalently,
  concavity of $A_W$ on $[0,\infty)$ is equivalent to concavity of
  $\psi(\alpha)=-\log\max_Q\min_x\sum_yW_x^\alpha Q^{1-\alpha}$ on $(0,1]$, since
  $(t\psi(1/t))''=\psi''(1/t)/t^3$. For binary inputs this is
  $\psi(\alpha)=-\min_\lambda\alpha\log\sum_y(\lambda W_0^\alpha+(1-\lambda)W_1^\alpha)^{1/\alpha}$.
  I tried the homogeneous reparametrization $\lambda=\mu^\alpha/(\mu^\alpha+\nu^\alpha)$. It
  separates off a $-\log(\mu^\alpha+\nu^\alpha)$ term, which is concave rather than convex in
  $\alpha$, so a minimum-of-jointly-convex argument fails. This is the same obstruction as the
  gemini file's Dead End 1, in other coordinates.
- **Direct resolution.** No new idea toward $\delta_-(R)=\delta_{\rm GV}(R)$.

## References

- Prior attempts in this directory: `2026-12-02-codex-cat-reliability.md` (Claim 2: block
  expurgation on paper), `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-solve-wave2.md`,
  `2026-12-03-codex-attack-dmc-zero-rate.md`, `2026-12-03-codex-scheduled.md` (energy bound in
  Claim 2), `2026-12-06-claude-opus-5-5-check-energy-sandwich.md`,
  `2026-12-06-gemini-4-neon-supporting-line-liminf-equivalence.md` (reduction to GV; Claim 5
  conjecture).
- F. Jelinek, "Evaluation of expurgated bound exponents," *IEEE Trans. Inf. Theory*, vol. 14,
  no. 3, pp. 501–505, 1968.
- I. Csiszár, "Generalized cutoff rates and Rényi's information measures," *IEEE Trans. Inf.
  Theory*, vol. 41, no. 1, pp. 26–34, 1995.
- C. E. Shannon, R. G. Gallager, E. R. Berlekamp, "Lower bounds to error probability for coding
  on discrete memoryless channels I & II," *Inf. Control*, 1967.
- M. Dalai and Y. Polyanskiy, "Bounds on the reliability of typewriter channels," *IEEE Trans.
  Inf. Theory*, vol. 64, no. 9, 2018 (arXiv:1702.07703).
- S. A. Moeini, M. Dalai, A. Guillén i Fàbregas, "The expurgated error exponent is not universally
  achievable," arXiv:2603.01736, 2026.
