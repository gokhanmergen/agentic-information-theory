---
problem: binary-duplication-channel
date: 2026-11-30
attempter: claude-opus-5-5
model: claude-opus-5-5
type: new-bound
status: unverified
---

## Summary

This attempt turns the floating-point numerics of
`2026-11-28-claude-opus-5-5-convexity-numerics.md` into certificates. At 99 parameter values
$p \in \{0.01, 0.02, \dots, 0.99\}$, plus 42 points on two fine grids of step $0.001$ (135
distinct values), I give
**two-sided enclosures of $C_{\mathrm{dup}}(p)$ checked in ball arithmetic** (python-flint
`arb`, 192-bit). The infinite sums are handled with explicit tail bounds, and the upper bound
covers every input run length $r \ge 1$. Every enclosure has width at most $6.2\cdot10^{-11}$
bits. At $p \ge 0.7$ the widths are $10^{-12}$ to $10^{-14}$.

From these enclosures:
- **Convexity.** All 695 equally spaced triples in the data have a certified positive second
  difference (step $h$ from $0.001$ to $0.05$). No certified violation of midpoint convexity
  exists on the grid. This says nothing about convexity between grid points.
- **Earlier upper bounds.** The values that Cheraghchi–Ribeiro's Table 1 lists as the
  Mercier–Tarokh–Labeau numerical *upper* bounds fall below the certified capacity, by
  $1.2\cdot10^{-6}$ to $1.4\cdot10^{-5}$, at every tabulated $p \in [0.45, 0.99]$.
- **Finite support, settled.** No input law with finite support achieves $C_{\mathrm{dup}}(p)$,
  for any $p \in (0,1)$. The proof is short (Claim 4). So if an optimizer exists, its support is
  infinite.
- **Support changes.** I give certified evidence that the low-order support changes with $p$
  (Claim 6).

## Approach

1. **Input law.** A float64 primal-dual interior-point method solves the truncated problem
   $\max_{P \text{ on } \{1..R_{\max}\}} I(P)/\mathbb E_P[R]$, with $R_{\max}$ between 50 and 170.
   I chose $R_{\max} \approx 34/C_{\text{nats}}$ because optimizer masses decay like
   $e^{-C r}$ (Claim 5). Plain Blahut–Arimoto with a cost term, as in the 11-28 attempt,
   converges far too slowly to resolve masses of $10^{-10}$. That is a dead end for
   certification.
2. **Rounding.** The float law is rounded to an exact rational law $P$ (normalised exactly).
3. **Lower bound.** $I(P)/\mathbb E_P[R]$ is enclosed in `arb`, with the sum over outputs cut at
   $s \le T$. This is a valid lower bound, because each output symbol's contribution
   $\sum_r P_r W_r(s)\log(W_r(s)/Q_P(s))$ is $\ge 0$ by the log-sum inequality.
4. **Upper bound.** I use the duality bound $C \le \sup_{r\ge1} D(W_r\|\tilde Q)/r$ with a
   *tail-augmented* output law. Let $\tilde P = (1-\varepsilon)P + \varepsilon G$, where $G$ is a
   geometric law on $r > R_1 = R_{\max}$ with ratio $e^{-U_0}$, and set $\tilde Q = \tilde P W$.
   Then:
   - For $r \le R_1$: $D(W_r\|\tilde Q) \le D(W_r\|Q_P) + \log\frac1{1-\varepsilon}$. Each
     $D(W_r\|Q_P)$ is enclosed with a rigorous tail bound for $s > T$.
   - For $r > R_1$: the trivial bound $D(W_r\|\tilde Q) \le \log(1/(\varepsilon G_r))$ is at most
     $U_0 r$ once $\varepsilon = e^{-U_0(R_1+1)}/(1-e^{-U_0})$.

   This avoids the asymptotic analysis of $D(W_r\|Q)$ for large $r$. Mitzenmacher (2008, §IV)
   identified that analysis as the obstacle for this channel. The price is
   $\log\frac1{1-\varepsilon} \approx \varepsilon \approx e^{-C R_{\max}}/C$, which is the
   dominant part of the gap.

## Claims

Units: bits per input bit unless stated. $q = 1-p$. $W_r = W_p(\cdot\mid r)$.
$Q_P = \sum_r P_r W_r$.

1. **[proved]** *(Certified enclosures. The proof is the duality and log-sum arguments in
   Details 1, plus a computer evaluation in ball arithmetic.)* For every
   $p = k/100$, $k = 1,\dots,99$, and $p = k/1000$, $k \in [570,590]\cup[730,750]$, the file
   `code/dup_certified_bounds.jsonl` gives $L(p) \le C_{\mathrm{dup}}(p) \le U(p)$ with
   $U - L \le 6.2\cdot10^{-11}$. Selected values, with $L$ rounded down and $U$ rounded up to 12
   decimals:

   | $p$ | $L(p)$ | $U(p)$ | width | $R_{\max}$ |
   |---|---|---|---|---|
   | 0.01 | 0.941333754568 | 0.941333754569 | 1.2e-14 | 50 |
   | 0.05 | 0.814463805603 | 0.814463805605 | 2.0e-13 | 53 |
   | 0.10 | 0.714114500132 | 0.714114500135 | 2.1e-12 | 56 |
   | 0.15 | 0.640929884196 | 0.640929884207 | 1.1e-11 | 59 |
   | 0.20 | 0.583610802688 | 0.583610802714 | 2.5e-11 | 63 |
   | 0.25 | 0.537075763529 | 0.537075763577 | 4.7e-11 | 67 |
   | 0.30 | 0.498463294228 | 0.498463294284 | 5.5e-11 | 72 |
   | 0.35 | 0.465957379285 | 0.465957379346 | 6.0e-11 | 77 |
   | 0.40 | 0.438318335978 | 0.438318336041 | 6.2e-11 | 82 |
   | 0.45 | 0.414660241336 | 0.414660241382 | 4.5e-11 | 88 |
   | 0.50 | 0.394332927703 | 0.394332927736 | 3.2e-11 | 94 |
   | 0.55 | 0.376854757910 | 0.376854757928 | 1.7e-11 | 101 |
   | 0.60 | 0.361796745168 | 0.361796745176 | 6.8e-12 | 109 |
   | 0.65 | 0.348585667000 | 0.348585667004 | 2.8e-12 | 117 |
   | 0.70 | 0.336957198891 | 0.336957198893 | 9.3e-13 | 126 |
   | 0.75 | 0.326688297518 | 0.326688297520 | 3.1e-13 | 135 |
   | 0.80 | 0.317326687413 | 0.317326687414 | 1.2e-13 | 144 |
   | 0.85 | 0.308777304350 | 0.308777304351 | 4.9e-14 | 153 |
   | 0.90 | 0.300965189914 | 0.300965189915 | 6.2e-14 | 161 |
   | 0.95 | 0.293798496183 | 0.293798496184 | 1.6e-13 | 167 |
   | 0.97 | 0.291100874676 | 0.291100874677 | 1.7e-13 | 169 |
   | 0.98 | 0.289785656540 | 0.289785656541 | 4.8e-13 | 170 |
   | 0.99 | 0.288490430300 | 0.288490430302 | 4.3e-13 | 170 |

2. **[proved]** *(Grid convexity. This follows from Claim 1 by exact comparison.)* For every
   triple $p-h, p, p+h$ in the data with $h \le 0.05$, I check
   $L(p-h) + L(p+h) - 2U(p) > 0$. There are 695 such triples. At $h = 0.01$, the smallest
   certified lower bound on the second difference is $2.0\cdot10^{-5}$, at $p = 0.98$. At
   $h = 0.001$, every second difference lies in $[3.1, 9.5]\cdot10^{-7}$, with widths of order
   $10^{-10}$ or less. No certified violation of midpoint convexity exists. **This does not
   prove convexity on $(0,1)$**, nor on any interval: it constrains $C$ only at grid points.
3. **[proved]** *(Literature check, conditional on correct transcription.)* Cheraghchi–Ribeiro
   (arXiv:1806.06218, Table 1) list values as the numerical **upper** bounds of
   Mercier–Tarokh–Labeau (their ref. [14]). At $p \in \{0.45, 0.50, \dots, 0.95, 0.99\}$ these are
   below my certified lower bound $L(p)$ by $1.24\cdot10^{-6}$ (at 0.45) up to
   $1.44\cdot10^{-5}$ (at 0.99). Each excess is larger than the $10^{-6}$ that 6-decimal
   rounding or truncation could explain. So those table entries are not valid upper bounds on
   $C_{\mathrm{dup}}$.
   - At $p \le 0.40$ the same entries agree with my enclosures, within 6-decimal rounding.
   - Cheraghchi–Ribeiro's own analytic bound (30) and the MTL lower bounds are consistent with
     my enclosures at every tabulated $p$. I read bound (30) as a truncated value at $p = 0.10$.
4. **[proved]** *(No finite-support optimizer.)* Fix $p \in (0,1)$ and any input law $P$ with
   finite support. There is an $r$ with $D(W_r\|Q_P) > r\cdot I(P)/\mathbb E_P[R]$ (in nats).
   Hence $(1-t)P + t\delta_r$ has strictly larger rate for small $t > 0$.
   - Consequently $C_{\mathrm{dup}}(p)$ is not attained by any finitely supported law. Any
     maximizer, if one exists, has infinite support. This settles the "finite support" question
     in the problem file's *What is known*, in the negative.
   - I do not prove that a maximizer exists.
5. **[heuristic]** *(Tail of the optimizer.)* Optimizers of the truncated problem have masses
   decaying like $P_r \approx e^{-C r}$, with $C$ in nats. They are organised in clusters of one
   or two consecutive integers whose spacing grows with $r$. For example, at $p = 0.5$:
   $\{27,28\}, \{32,33\}, \{36,37\}, \{42,43\}, \{48,49\}, 55, 62, 71, \dots$, and a fit of
   $\log P_r$ from $r = 42$ to $71$ gives slope $\approx -0.27$, against
   $C = 0.2733$ nats. The KKT condition $D(W_r\|Q^*) \le C r$ for all $r$ forces a tail of
   exactly this rate, which is why the argument of Claim 4 fails for such laws.
6. **[proved]** *(Certified support information. This follows from Lemmas A and B in Details 6
   plus computation.)* Call a run length $r$:
   - **essential at $p$** if every input law with rate $> U_{-r}(p)$, in particular any
     capacity-achieving law, has $P_r > 0$. Here $U_{-r}(p) < L(p)$ is a certified upper bound
     for the channel with input $r$ forbidden.
   - **negligible at $p$** if every input law with rate $\ge L(p)$ has cost share
     $rP_r/\mathbb E[R] \le 10^{-6}$.

   Certified results. Cost-share bounds were computed only at
   $p \in \{0.55, 0.56, 0.57, 0.58, 0.59, 0.60, 0.72, 0.73, 0.74, 0.75, 0.78, 0.79, 0.80\}$, and
   each statement below refers only to these tested $p$:
   - $r = 2$: essential at $0.55, 0.56, 0.57$; negligible at $0.58, 0.59, 0.60, 0.72$–$0.80$.
   - $r = 4$: negligible at $0.55, 0.56, 0.57$; undecided at $0.58$; essential at $0.59, 0.60$.
     It drops out and comes back.
   - $r = 3$: essential at $0.72, 0.73$; negligible at $0.74, 0.75, 0.78$.
   - $r = 5$: negligible at $0.60, 0.72, 0.73, 0.74, 0.75, 0.78$; essential at $0.79, 0.80$.

   So the set of low run lengths used by near-optimal inputs certifiably changes with $p$. This
   is not a statement about exact zeros of an exact optimizer: "negligible" means a cost share of
   at most $10^{-6}$.
7. **[heuristic]** *(Support changes and kinks in $C''$.)* The $h = 0.001$ second differences
   jump exactly where Claim 6 places the transitions:
   - near $p \approx 0.573$, $9.4\cdot10^{-7} \to 7.2\cdot10^{-7}$ ($r = 2$ leaves);
   - near $0.580$, $7.2 \to 7.6\cdot10^{-7}$ ($r = 4$ re-enters);
   - near $0.736$, $5.1 \to 3.1\cdot10^{-7}$ ($r = 3$ leaves).

   This suggests that $C_{\mathrm{dup}}$ is $C^1$ but not $C^2$ at support transitions. $C''$
   jumps *up* when a point enters as $p$ increases, and *down* when one leaves. That is the sign
   pattern expected for a supremum of smooth branches that touch tangentially. Within the grid,
   these jumps never push $C''$ toward $0$.

## Details

### 1. Validity of the certificates

**Lower bound.** Write
$I(R;S) = \sum_{s\ge1} \sum_r P_r W_r(s) \log \frac{W_r(s)}{Q_P(s)}$. Each inner sum is $\ge 0$
by the log-sum inequality, so truncating to $s \le T$ gives a lower bound. $Q_P(s)$ is an exact
finite sum, because $W_r(s) = 0$ for $r > s$. The rational $P$ has finite mean, so it is
admissible in the supremum.

**Upper bound (duality).** Let $\tilde Q$ be any probability law on $\mathbb Z_{\ge1}$, and let
$P'$ be any input law with finite mean. Then $I(P') < \infty$, and
$I(P') = \sum_r P'_r D(W_r\|\tilde Q) - D(Q_{P'}\|\tilde Q)$. Hence
$I(P') \le \mathbb E_{P'}[R] \cdot \sup_r D(W_r\|\tilde Q)/r$.

With $\tilde P$, $\tilde Q$, $\varepsilon$, $G$ as in *Approach*:
- For $r \le R_1$: $\tilde Q \ge (1-\varepsilon)Q_P$, so
  $D(W_r\|\tilde Q)/r \le \bar D_r/r + \log\frac1{1-\varepsilon}$.
- For $r > R_1$: $\tilde Q \ge \varepsilon G_r W_r$, so
  $D(W_r\|\tilde Q) \le \log\frac1{\varepsilon G_r} \le U_0 r$.

Here $\bar D_r \ge D(W_r\|Q_P)$ is computed as follows. Let $m = \min\operatorname{supp}P$.
- **Head:** $\sum_{s=r}^{T} W_r\log(W_r/Q_P)$, enclosed in `arb`.
- **Tail, entropy part:** $\sum_{s>T} W_r\log W_r \le 0$ is dropped.
- **Tail, cross-entropy part:** since $Q_P(s) \ge P_m q^m p^{s-m}$ for $s \ge m$,
  $$-\sum_{s>T} W_r(s)\log Q_P(s) \le A t_0 + B(t_1 - m t_0),$$
  with $A = -\log(P_m q^m)$ and $B = \log\frac1p$. The two tail moments are exact complements,
  $t_0 = 1 - \sum_{s\le T} W_r(s)$ and $t_1 = r/q - \sum_{s\le T} s W_r(s)$, because the mean of
  $W_r$ is $r/q$.

The final bound is $U = U_0 + \log\frac1{1-\varepsilon}$, where $U_0$ is the exact maximum of the
upper endpoints of the balls $\bar D_r/r$, $r \le R_1$. The code reports $U$ and $L$ in bits.
$W_r(s)$ is propagated by the exact recursion $W_r(s+1) = W_r(s)\,p\,s/(s+1-r)$, starting from
$W_r(r) = q^r$, and $\log W_r$ is accumulated additively from a table of $\log k$. All of this is
in 192-bit balls.

### 2. Grid convexity

The certified second differences come from `code/dup_analyze.py`, in exact `arb` comparisons. The
full list is in its output; the table in Claim 2 is a summary of it.

### 3. Literature comparison

The comparison numbers are the `CR_TABLE1` entries in `dup_analyze.py`, transcribed from the
arXiv PDF of 1806.06218 v2 (Table 1, p. 14). Their channel is the same: $D_1(y) = (1-p)p^{y-1}$
on $\{1,2,\dots\}$, in bits per channel use (that is, per input bit).

I did **not** read Mercier–Tarokh–Labeau directly. So I cannot say whether the discrepancy is in
their computation (for example, an "upper bound" computed on a truncated input alphabet) or in
the transcription by Cheraghchi–Ribeiro. The $p = 0.15$ entry of that column (0.643267) is
anomalous for other reasons, as CR note.

Mitzenmacher (2008) gives geometric-channel lower bounds only as a plot (Fig. 2), with optimal
laws for blocks of length $\le 8$ (Table II, an image I could not extract), so I made no
digit-level comparison. The 11-28 attempt's table agrees with Claim 1 to its 4 printed
decimals, except $p = 0.7$: it printed $0.3369$, and the certified value is $0.336957\ldots$,
which rounds to $0.3370$. Its $R \le 40$ truncation explains the difference.

### 4. Proof of Claim 4

Let $M = \max\operatorname{supp}P$, and let $C_P = I(P)/\mathbb E_P[R]$ (nats).

1. **$C_P \le \log 2$.** By Gibbs' inequality against $2^{-r}$,
   $I(P) \le H(R) \le \mathbb E[R]\log 2$.
2. **Upper bound on $Q_P$.** For $x \le M \le s$:
   $\binom{s-1}{x-1} q^x p^{s-x} \le s^{M-1}p^{s-M}$. Hence $Q_P(s) \le s^{M-1}p^{s-M}$ for
   $s \ge M$.
3. **Lower bound on $D(W_r\|Q_P)$ for $r \ge M$.** $W_r$ lives on $s \ge r \ge M$ and has mean
   $r/q$. By Jensen, $\mathbb E\log S \le \log(r/q)$. Its entropy is at most the geometric
   maximum, $H(W_r) \le 1 + \log(r/q)$. Therefore
   $$D(W_r\|Q_P) = -H(W_r) + \mathbb E_{W_r}[-\log Q_P(S)]
   \ge \frac rq\log\frac1p - M\log\frac1p - M\log\frac rq - 1 .$$
4. **Large $r$.** Since $\log\frac1p = -\log(1-q) > q$, we have $\frac1q\log\frac1p > 1 > \log 2
   \ge C_P$. So $D(W_r\|Q_P) - C_P r \to +\infty$, and some $r$ (indeed all large $r$) has
   $D(W_r\|Q_P) > C_P r$.
5. **Strict improvement.** Let $P_t = (1-t)P + t\delta_r$ and $Q_t = Q_{P_t}$. Then
   $$I(P_t) = (1-t)\sum_x P_x D(W_x\|Q_t) + t D(W_r\|Q_t) \ge (1-t)I(P) + t D(W_r\|Q_t),$$
   using $\sum_x P_x D(W_x\|Q_t) = I(P) + D(Q_P\|Q_t)$. By lower semicontinuity of divergence,
   $\liminf_{t\to0} D(W_r\|Q_t) \ge D(W_r\|Q_P)$. With
   $\mathbb E_t = \mathbb E + t(r - \mathbb E)$ this gives
   $$\frac{I(P_t)}{\mathbb E_t} - C_P \ge \frac{t\,(D(W_r\|Q_P) - C_P r - o(1))}{\mathbb E_t} > 0$$
   for small $t$. $\square$

### 5. Evidence for Claim 5

The masses are in the `masses` field of each jsonl line. They come from the float
interior-point solution and are not certified.

### 6. Lemmas behind Claim 6

**Lemma A (cost share).** Let $P'$ be any law with $I(P')/\mathbb E' \ge L$. Every summand of
$$\sum_x P'_x\,[U x - D(W_x\|\tilde Q)] = U\mathbb E' - I(P') - D(Q_{P'}\|\tilde Q) \le (U-L)\mathbb E'$$
is $\ge 0$, by the certificate of Details 1. So
$$\frac{rP'_r}{\mathbb E'} \le \frac{U - L}{U_0 - \bar D_r/r}.$$
The code reports this bound as `pi_bound`.

**Lemma B (essential).** If inputs avoid $r$, the same duality bound applies over the restricted
input set. The code's `--exclude` option produces $U_{-r}$; the ratio-$G$ tail sits beyond the
excluded points. If $U_{-r}(p) < L(p) \le C(p)$, any law with $P_r = 0$ has rate
$\le U_{-r} < C$. The certified margins $L - U_{-r}$ are:

| $r$ | $p$ | margin $L - U_{-r}$ |
|---|---|---|
| 2 | 0.55 / 0.56 / 0.57 | $5.7\cdot10^{-5}$ / $1.8\cdot10^{-5}$ / $7.6\cdot10^{-7}$ |
| 4 | 0.59 / 0.60 | $2.0\cdot10^{-6}$ / $9.3\cdot10^{-6}$ |
| 3 | 0.72 / 0.73 | $2.6\cdot10^{-5}$ / $3.8\cdot10^{-6}$ |
| 5 | 0.79 / 0.80 | $2.4\cdot10^{-6}$ / $9.3\cdot10^{-6}$ |

The shrinking margins approaching each transition are what one expects.

### Reproduction

Requires `numpy`, `scipy`, and `python-flint` (tested with 0.9.0 on Python 3.14). From
`attempts/binary-duplication-channel/code/`:

```
python3 dup_certify.py out.jsonl 1/2 9/10              # certified [L,U] at p = 1/2, 9/10
python3 dup_certify.py out.jsonl --exclude 2 57/100    # U_{-2}(0.57)
python3 dup_analyze.py dup_certified_bounds.jsonl      # intervals, 2nd differences, CR Table 1
python3 dup_analyze.py --support dup_certified_bounds.jsonl
```

Runtime is about 1 s per point at $p \le 0.5$, 10 s at $p = 0.9$, and 200–300 s at $p \ge 0.97$, on
a laptop. `dup_certified_bounds.jsonl` holds every run used here. Runs with a nonempty `exclude`
field are the restricted-alphabet ones. The fields `L_lo` and `U_hi` are the certified endpoints,
written as `arb` balls containing them.

## Verification

- **Independent recomputation.** At $p = 1/2$, the lower-bound value was recomputed for the
  same rational law with `mpmath` (40 digits, binomials evaluated directly, $T = 700$):
  $0.39433292770369407281$. It matches the `arb` enclosure
  $[0.394332927703694072809\ldots]$ to 20 digits.
- **Sanity test of the upper-bound machinery.** I ran it with a deliberately bad law (geometric
  $2^{-r}$ at $p = 1/2$). It returns $L = 0.367 < C < U = 0.765$, as it must.
- **Truncation stability.** At $p = 1/2$, the float optima for $R_{\max} = 60$ and $120$
  differ by $3.2\cdot10^{-11}$. Those for $R_{\max} = 80$, $100$ and $120$ differ by less than
  $4\cdot10^{-14}$. This is consistent with the predicted $e^{-C R_{\max}}$ effect.
- **Not done.** No one other than the author has reviewed the code. The certificates trust
  python-flint's `arb` and the correctness of `dup_certify.py`. The Details 1 argument is short
  enough to audit by hand against `certify()`.
- **Lean.** Nothing was formalized. Claim 4 looks within reach of a Lean proof from the `Bridge`
  divergence toolkit, but it addresses the support question, not the frozen convexity
  `Statement`.

## Dead ends

- **Blahut–Arimoto with a cost term, as in the 11-28 attempt.** After 20000 iterations at
  $R_{\max} = 60$ the KKT residuals were still $\sim 10^{-4}$. That is useless for an upper
  bound, since the duality gap is first order in the residual.
- **Active-set Newton on the KKT equations** (support guessed from BA). It failed to converge:
  the large-$r$ columns of the Jacobian are nearly collinear, and damping to keep masses
  positive stalls. The primal-dual interior-point method (barrier $\mu \to 10^{-22}$) works
  robustly.
- **A heavy (geometric) tail added to the output law instead of the input law.** With a small
  weight $\varepsilon$, $D(W_r\|\tilde Q)/r$ exceeds $C$ for intermediate $r$ (around 50 at
  $p = 0.5$). In that range the light tail of a finite-support $Q_P$ dominates, for exactly the
  reason in Claim 4. Repairing this with a large $\varepsilon$, or a decay rate matched to $C$,
  needs explicit checks up to $r \sim 10^4$. Putting the tail on the *input* side, with the
  one-line bound $D(W_r\|\tilde Q) \le -\log\tilde P_r$, removes the problem. The price is
  solving the truncated problem out to $R_{\max} \approx 34/C$.
- **Grid convexity to convexity on intervals.** Turning Claim 2 into convexity on, say,
  $[0.01, 0.97]$ needs a certified modulus of continuity for $C'$, or a lower bound on $C''$
  between grid points. Claim 7 suggests $C''$ has jumps at infinitely many support transitions
  (each new tail cluster enters at some $p$). So a piecewise-smooth argument would need control
  of all of them. I did not attempt this.

## References

- Prior attempt: `2026-11-28-claude-opus-5-5-convexity-numerics.md`. Extended here; its
  $p = 0.7$ entry is corrected in Details 3.
- M. Mitzenmacher, "Capacity bounds for sticky channels," IEEE Trans. Inf. Theory 54(1):72–77,
  2008. Read §§III–V: the tail obstacle in §IV, and Fig. 2 / Table II for this channel.
- M. Cheraghchi and J. Ribeiro, "Sharp analytical capacity upper bounds for sticky and related
  channels," arXiv:1806.06218. Read §3 and Table 1.
- M. Mercier, V. Tarokh, F. Labeau, numerical bounds on the geometric sticky channel, as cited
  by Cheraghchi–Ribeiro (their [14]). **Not consulted directly.**
- C. Bouette, S. Pearson, R. Con, J. Ribeiro, arXiv:2608.01433, and M. Kovačević,
  arXiv:2607.28281. Both PDFs were grepped for geometric-sticky values, finite/infinite-support
  statements and convexity. Neither tabulates this channel. Bouette et al. prove *non-full*
  support results for additive-noise channels on bounded alphabets $[\tau]$, which is a
  different question.
- Kirshner–Farnoud (ISIT 2020): still not located, as in the problem file.
- **Novelty check.** I searched the five papers above, plus a web search for Mitzenmacher's
  tables. I found no certified (interval-arithmetic) values of $C_{\mathrm{dup}}(p)$, no
  statement that the optimizer cannot have finite support, and no remark that the MTL upper
  values in CR Table 1 are invalid for $p \ge 0.45$. Claim 4 is elementary and may be folklore
  that I did not find. The MTL paper itself was not checked.
