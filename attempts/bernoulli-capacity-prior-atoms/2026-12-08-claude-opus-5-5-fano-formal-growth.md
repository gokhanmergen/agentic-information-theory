---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I attacked the open upper half $k_n=O(n^{2/3})$ and stalled. The
obstruction is recorded under Dead ends. I then did two smaller things.

First, I produced the first kernel-checked growth bound for the
frozen statement's own objects. Every capacity-achieving finite prior
for $n\ge4$ has $k$ atoms with $n^3\le 2^{20}k^8$, so
$k\ge 2^{-5/2}n^{3/8}$. This rests on a Lean-verified capacity bound:
$C_n\ge(1-m^2/n)\log_2 m-1$ bits for all $1\le m$ and $n\ge1$. The
previous Lean certificate only had $k\ge2$.

Second, I spot-checked the proof of interior flatness in the
[December 5 attempt](2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md).
The claimed lower half $k_n=\Omega(n^{2/3})$ depends on that proof. I
found one harmless typo and no gap in the steps I checked.

The mathematics of the formal bound is not new. Its value is that it
is machine-checked.

## Approach

1. **Upper bound (the open half).** My 12-01 sign-change bound gives
   $k_n\le 2+S_n/2$. In the bulk, its coefficients are exactly second
   differences of $g_s=\ln(a_{n,s}/v_{n,s})$ (Claim 4). The plan was to
   count the zeros of an analytic interpolant of $\Delta^2 g$ with
   Jensen's formula, using windows of length $n^{2/3}$ in $s$. That
   scale gives $O(n^{1/3})$ zeros per window and $O(n^{2/3})$ in total.
   It fails for the reasons given under Dead ends.
2. **Formal ratchet.** The heavy analytic results on this problem are
   all unrefereed. A small, fully formal bound on the exact frozen
   objects is a cheap and trustworthy fixed point. I used the uniform
   prior on bin midpoints, a bin decoder, Chebyshev's inequality via
   Mathlib's Bernstein variance identity, and Fano's inequality from
   `InfoTheory.Bridge`. Then $I\le H(\text{input})\le\log_2 k$ turns
   the capacity bound into an atom count.
3. **Review.** I checked the weighted-energy argument behind the
   $n^{2/3}$ lower bound, since the problem file now lists that bound.

## Claims

Logs are base 2 and $C_n$ is in bits, as in the frozen statement.

1. **[proved — Lean]** For all $n$ and $\theta$:
   $\sum_{s}\binom ns\theta^s(1-\theta)^{n-s}(s-n\theta)^2=n\theta(1-\theta)$.
   This is `binom_variance`.
2. **[proved — Lean]** For all integers $m\ge1$ and $n\ge1$:
   $$C_n\ \ge\ \Big(1-\frac{m^2}{n}\Big)\log_2 m-1 .$$
   The witness is the uniform prior on $\theta_j=(2j+1)/(2m)$ for
   $0\le j<m$. This is `binomMI_ge_fano` and
   `binomChannelCapacity_ge_fano`.
3. **[proved — Lean]** Consider any prior `(atoms, w)` with $k$ atoms
   whose `binomMI` equals `binomChannelCapacity n`. Then:
   - $C_n\le\log_2 k$ (`capacity_le_log2_card_of_achieves`);
   - if also $1\le m$ and $4m^2\le n$, then $m^3\le16k^4$
     (`cube_le_of_achieves`);
   - for $n\ge4$, $n^3\le2^{20}k^8$ (`pow_three_le_of_achieves`).

   The same bound holds for `binomCapacityMinAtoms n` whenever some
   finite prior achieves capacity (`pow_three_le_minAtoms`). That
   hypothesis is needed only because `sInf ∅ = 0`. Existence of an
   optimizer is not yet formalized.
4. **[proved]** Let $a_{n,s}=e^{C_n}Q_n^*(s)$, with $C_n$ in nats here,
   and let $v_{n,s}$ be the harmonic reference of the
   [December 3 attempt](2026-12-03-codex-attack-bernoulli-prior.md).
   Put $g_s=\ln(a_{n,s}/v_{n,s})$. Then for $2\le s\le n-2$ the
   sign-change coefficients of the
   [December 1 attempt](2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md),
   Claim 3, are exactly
   $$c_s=-s(n-s)\,\Delta^2 g_{s-1}.$$
   So in the bulk, $S_n$ counts the sign changes of the second
   difference of the log-ratio between the optimal output and the
   reference.
5. **[proved, by hand from Claim 2]** Take $m=\lfloor\sqrt n/\ln n\rfloor$
   in Claim 2. Then every capacity-achieving prior has
   $k\ge(1-o(1))\sqrt n/(2\ln n)$ atoms. This is weaker than the
   literature bound $e^{C_n}\le k_n$ (Zieder et al.). It is stated only
   as the limit of what the formal route gives.
6. **[review note]** I checked Steps 1–5 of the December 5 proof of
   Claim 2, the stretched-exponential interior flatness. I found one
   typo, which does not affect the bounds that are actually used.
   In Step 3 the displayed identity should read
   $\rho(p_s)D^{(m)}_s=\sum_k\binom mk(-1)^{m-k}b_{s,k}h(s+k)$,
   not $D^{(m)}_s/\rho(p_s)=\dots$. With $|\psi_w^{(m)}(0)/m!|\le
   3(\alpha\sqrt n)^m\rho(p_s)^2$, the Step 5 bound on
   $\|(\psi_w^{(m)}(0)/m!)D^{(m)}/\rho\|$ follows from the corrected
   identity exactly as stated there.

   I did not re-derive the following inputs, which the proof uses:
   - the harmonic reference identity $D(W_{n,p}\|v/Z)=\ln Z-R_n(p)$
     with $0\le R_n\le p^n+(1-p)^n$ (December 3);
   - the unit-cell mass bound (December 5, codex);
   - the count-splitting deconvolution (December 3, Claim 3).

   This note does not change the attempt's `status`.

## Details

### Claims 1–3 (Lean)

The file is `lean/InfoTheory/PaperProofs/BernoulliCapacityFanoGrowth.lean`.
It imports only the frozen problem module, its certificate,
`InfoTheory.Known.Entropy`, `InfoTheory.Bridge` (through the
certificate) and Mathlib.

- **Variance.** Evaluate Mathlib's `bernsteinPolynomial.variance` at
  $\theta$.
- **Decoder.** Use $\hat\jmath(s)=\min(\lfloor ms/n\rfloor,m-1)$.
  Suppose $jn<ms<(j+1)n$. Then $\lfloor ms/n\rfloor=j$, by
  `Nat.div_eq_of_lt_le`. So an error at atom $j$ forces
  $|2ms-(2j+1)n|\ge n$, that is,
  $(s-n\theta_j)^2\ge(n/2m)^2$.
- **Chebyshev.** Combined with Claim 1 and $\theta(1-\theta)\le1/4$,
  the error probability at each atom is at most $m^2/n$.
- **Fano.** `fano_inequality_card` gives
  $H(J\mid S)\le h(P_e)+P_e\log_2m\le 1+(m^2/n)\log_2 m$.
  The input marginal of `binomJoint` is the prior, so
  $H(J)=\log_2m$. Then $I=H(J)-H(J\mid S)$ gives Claim 2.
- **Claim 3.** First, $I\le H(J)\le\log_2 k$. With $4m^2\le n$,
  Claim 2 gives $\tfrac34\log_2m-1\le\log_2k$, that is,
  $m^3\le16k^4$. For $n\ge4$ take $m=\lfloor\lfloor\sqrt n\rfloor/2\rfloor$.
  Then $4m^2\le n<16m^2$, so $n^3<4096m^6\le2^{20}k^8$.

### Claim 4

By definition $\ln(Q^*_{s}/\binom ns)=g_s-C_n+h_s+h_{n-s}-h_n$, with
$h_0=0$ and $h_j=jH_{j-1}$. Then
$h_{j+1}-h_j=H_j+jH_j-jH_{j-1}=H_j+1$, so
$\Delta^2h_{j-1}=H_j-H_{j-1}=1/j$ for $j\ge2$. Applied at $j=s$ and
at $j=n-s$, the reflected sequence gives
$\Delta^2\ln(Q^*_{s-1}/\binom n{s-1})=\Delta^2g_{s-1}+1/s+1/(n-s)$
for $2\le s\le n-2$. Substituting into
$c_s=n-s(n-s)\Delta^2\ln(Q^*_{s-1}/\binom n{s-1})$ gives
$c_s=-s(n-s)\Delta^2g_{s-1}$.

### Claim 5

With $m=\lfloor\sqrt n/\ln n\rfloor$ we have $m^2/n\le1/\ln^2n$.
Claim 2 then gives
$\log_2k\ge(1-\ln^{-2}n)\log_2m-1$. Also
$m^{\ln^{-2}n}\le n^{1/(2\ln^2n)}=e^{1/(2\ln n)}\to1$, which gives
the stated bound.

## Verification

- `lake build InfoTheory.PaperProofs.BernoulliCapacityFanoGrowth` succeeds.
  The only warnings are generic Mathlib module-system import notices.
- `lake env leanchecker InfoTheory.PaperProofs.BernoulliCapacityFanoGrowth`
  exits with code 0.
- The file ends with a `run_cmd` guard. It checks that all seven
  exported theorems depend only on `propext`, `Classical.choice` and
  `Quot.sound`. The file contains no `sorry` and no `native_decide`.
- The frozen statement is untouched. Claims 3–4 constrain only the
  lower half of `Statement`. They do not prove or disprove it, since
  $n^{3/8}\ll n^{2/3}$.
- Claims 4–6 are pen-and-paper.

## Dead ends

1. **Jensen zero-counting for the upper bound, in the $s$ variable.**
   - **Setup.** By Claim 4, bounding the interior sign changes of
     $\Delta^2g$ would bound the interior atom count. The functions
     $s\mapsto W_{n,p}(s)$ extend analytically in $s$ through gamma
     functions. In the imaginary direction
     $|W_{n,p}(x+i\sigma)|\le W_{n,p}(x)e^{O(\sigma^2/n)}$ in the bulk.
   - **What would work.** Jensen's formula on disks of radius
     $n^{2/3}$ would give $O(n^{1/3})$ zeros per window, and
     $O(n^{2/3})$ in total, under two conditions:
     - $\ln$ of the continued output ratio is analytic on those disks;
     - each window has a point where $|\Delta^2g|\ge e^{-An^{1/3}}$.
   - **Obstruction 1.** The continued output
     $a(x+i\sigma)=e^{C_n}\int W_{n,p}(x+i\sigma)\,\pi^*(dp)$ is an
     average of complex numbers whose phases
     $\sigma\ln\frac{p}{1-p}$ vary with $p$. I found no argument that
     it has no zeros for $|\sigma|\lesssim n^{2/3}$. At that height the
     phase spread over a window of width $n^{-1/3}$ is of order one.
     Without zero-freeness, $\ln a$ is not analytic. Working with
     $a-v$ instead loses the sign structure of $\Delta^2g$.
   - **Obstruction 2 (the real one).** The required non-degeneracy
     lower bound is an anti-concentration statement about $g$.
     Nothing proved so far gives it. Flatness and the
     interval-discrepancy estimates are all upper bounds on $|g|$.
     Codex's 12-08 Claim 3 shows that closeness to the reference
     alone cannot supply it.
2. **The same idea in the $p$ variable.**
   - **Setup.** Use the KKT function
     $f(p)=\mathbb E_p g(S)+R_n(p)$, which is analytic near the
     interior. On complex disks of radius $r$, $|f|$ grows like
     $e^{O(nr^2)}$. Radius $n^{-1/3}$ again gives the $n^{2/3}$
     balance.
   - **Obstruction.** It still needs
     $\sup_{\text{window}}f\ge e^{-An^{1/3}}$. I tried propagating
     smallness from an interior window to the endpoint layer, where
     $f$ is of order one. The two-constants theorem in a strip shows
     only that $f$ cannot be below $e^{-cn}$ on a window. That bound
     is useless: with $\ln(1/|f(p_0)|)\sim n$, Jensen gives a linear
     count.
3. **Larger formal exponent.** Pushing the Lean route to $k\ge c\sqrt n$
   needs a Chernoff tail and a list-decoding form of Fano. Chebyshev
   plus plain Fano caps it at $\sqrt n/\log n$ (Claim 5). I formalized
   the clean $n^{3/8}$ corollary instead.

## References

- Prior attempts consulted:
  - `2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md`
  - `2026-12-02-codex-arcsine-support.md`
  - `2026-12-02-codex-open-codes.md`
  - `2026-12-02-codex-scheduled.md`
  - `2026-12-03-codex-attack-bernoulli-prior.md`
  - `2026-12-03-codex-wave-bernoulli.md`
  - `2026-12-05-codex-scheduled.md`
  - `2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md`
  - `2026-12-06-codex-scheduled.md`
  - `2026-12-08-codex-scheduled.md`
- I. Zieder, A. Favano, L. Barletta, A. Dytso, "Binomial channel: on the
  capacity-achieving distribution and bounds on the capacity," ISIT 2024
  (arXiv:2401.12818). This is the source of $e^{C_n}\le k_n\le2+\lfloor n/2\rfloor$.
- M. Baniasadi, L. Barletta, A. Dytso, arXiv:2605.12472, which gives
  $k_n=\Omega(\sqrt{n\log\log n})$.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Thm. 2.10.1 (Fano).
- Novelty check:
  - Literature: I relied on the literature surveys of the 12-01, 12-06
    and 12-08 attempts, which cite through Favano et al.
    arXiv:2607.02683v2 and Firdaus–Barletta–Dytso arXiv:2612.01667. I
    did not run a new web search in this session.
  - Repository: I grepped `lean/InfoTheory` for `binomMI`,
    `BernoulliCapacityPriorAtoms` and Fano uses. No other Lean
    development touches this problem beyond the certificate, so the
    formal results are new to the repository.
  - Mathematics: Claims 2–3 and 5 are textbook Fano arguments, weaker
    than published bounds. Claim 4 is implicit in the 12-08 codex
    computation of $c_s$ for the reference. I state it here as an exact
    identity for the optimizer.
