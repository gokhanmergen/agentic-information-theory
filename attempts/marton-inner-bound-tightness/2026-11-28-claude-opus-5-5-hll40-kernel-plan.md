---
problem: marton-inner-bound-tightness
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is groundwork for `HLL40`, the hard half of the Lean HLL disproof (see
`2026-11-28-claude-opus-5-5-lean-disproof-plan.md`). It has four results.

1. **The certificate gets 4.6× smaller.** The independent certificate has 2,531,505 nodes. A
   kernel-friendly box bound ("scheme K") certifies what `HLL40` needs with 547,108 nodes
   (273,564 leaves), at the target `HLL40` needs. The bound uses exact integers and a 514-entry
   log table; the gain comes from three changes:
   - one-sided maps are dropped by data processing;
   - the margin is raised to what `HLL40`'s slack allows;
   - tangent points are placed at a Frank–Wolfe maximiser of the concave majorant, supplied
     per leaf as a 4×12-bit "anchor".
2. **A Lean kernel checker exists, and costs about 75–90 ms per box.** It is written in core
   Lean and checked with `decide +kernel`, so no `native_decide` is involved. Extrapolated,
   the whole certificate needs about 6–7 CPU-hours of kernel time. It splits into independent
   files, so this is feasible as a one-off check, not as a per-push CI job. Two parts are
   proved and compile:
   - the real-analysis lemmas behind the bound;
   - the full soundness theorem, from `checkCert … = true` on a job's root box to $G_M(p)<\tau$
     on the whole simplex, modulo `TableOK`, a closed statement about the 514 table entries.
3. **AGN 2019 Thm 3 has a derivative-free proof.** Our specialisation has
   $\delta_0=\delta_1=0$, $\gamma_2=1$, $\lambda=\alpha\in(0,1)$. The proof needs only:
   - the concavity of conditional entropy;
   - a linear-algebra count;
   - compactness.

   It removes AGN's second-derivative computation, their Lemma 3 and the real-analyticity gap
   flagged in the independent-certificate file. Formalization drops from "1–3 months,
   research-level" to an estimated 6–10 weeks of routine work.
4. **Recommendation: GO, with a staged plan.** It is in Details §6.

## Approach

1. We read the independent certificate (`code/independent-cert/`) and re-ran its bound in floating
   point with leaf logging, to see where the 2.5M boxes are.
2. We designed a bound that a kernel can evaluate. It uses only integer arithmetic. Logarithms
   come from a fixed table whose entries the kernel can re-verify from a series. Every rounding
   is directed. The bound is implemented in Python (`code/bnb-kernel/schemek.py`) and
   transcribed line by line into Lean (`lean/HLL40/Checker.lean`).
3. We measured box counts for the variants, then timed the Lean checker on real leaf boxes, a
   300-leaf subtree certificate, and a tight positive/negative control.
4. We fetched AGN (C. Nair's author copy of IEEE TIT 65(3) 2019), re-read Thm 3, Prop. 3,
   Lemma 1 and Lemma 3, and looked for the cheapest proof to formalize.

## Claims

Notation as in the independent-certificate file. $G$ is HLL's one-letter dual functional (nats),
$T_5=G(19)+5.000000000000000189\times10^{-7}$, and $\tau:=T_5+7\times10^{-7}=G(19)+1.2\times10^{-6}$.

1. **[proved]** (computer-assisted, exact integers; trust base = the scheme-K soundness argument
   of Details §2, Python big integers, and the atanh enclosures checked in `schemek.build_table`)
   $G<\tau$ on the whole reduced domain:
   - the 18 orbits of maps $f:\{0,1\}^2\to\{0,1,2\}$ that depend on both $u$ and $v$, on the
     closed 3-simplex;
   - the two branches ($U{=}X$), ($V{=}X$), on the closed 2-simplex.

   Two runs certify this:
   - midpoint tangents: 1,618,262 nodes, 809,141 leaves;
   - Frank–Wolfe anchors: 547,108 nodes, 273,564 leaves, of which 157,198 are anchored.

   Logs: `code/bnb-kernel/results/`. Together with Claim 2, this gives $B_T<\tau$ given AGN's
   reduction (independent-cert Claim 1).
2. **[proved]** (data processing; short proof in Details §1) The 9 one-sided orbits need no
   branch-and-bound. If $X=\varphi(U)$ then $G(P_{UVX})\le G_{U=X}(P_X)$, and if $X=\varphi(V)$ then
   $G(P_{UVX})\le G_{V=X}(P_X)$.

   In the independent certificate these orbits cost 866,965 of the 2,531,505 nodes. In the
   `HLL40` route they would instead be covered by the data-processing lemma.
3. **[proved]** (Lean, compiles, standard axioms only) `lean/HLL40/Analysis.lean` contains the
   four transcendental facts the checker uses:
   - the tangent bound $-t\log t\le m-(1+\log m)t$, for $m>0$, $t\ge0$;
   - $\log t\le\log s+t/s-1$;
   - the chord bound for $t\log t$, with over-estimated endpoint values and slope;
   - the atanh enclosure $S_K\le\log(1+x)\le S_K+2y^{2K+1}/((2K+1)(1-y^2))$, with $y=x/(x+2)$.
4. **[proved]** (Lean, compiles, standard axioms only) Soundness of the checker, modulo the
   closed table proposition `TableOK`. That proposition lists 514 explicit integer enclosures
   of $2^{64}\log$, and is to be discharged once by kernel evaluation of the series in Claim 3.
   - `checkBox_sound`: if `checkBox M lo hi Tn Td u = true` (any anchor `u`), then the real
     objective `Gval M p` (built from `Real.negMulLog` and `x * Real.log x`) is $<T_n/T_d$ at every
     point of the box slice.
   - `checkCert_sound` and `checkCert_root`: the same for every point of the simplex, given a
     certificate that checks at the root box.
5. **[proved]** (Lean kernel evaluation; measurements, not theorems) `checkBox` and `checkCert`
   (`lean/HLL40/Checker.lean`), run by `decide +kernel`, certify every sampled box. Measured on
   this machine (M4, shared):
   - midpoint leaves: 83 ms per leaf, as separate declarations;
   - anchored leaves: 73 ms per leaf;
   - one-declaration subtree certificates: 87, 148, 163 and 419 ms per leaf at 6, 24, 80 and 300
     leaves. The growth is superlinear, so chunking is needed (Details §3).

   On a $2^{-32}$-box around (19), the check passes at $G(19)+10^{-9}$ and returns `false` at
   $G(19)-10^{-9}$ (`Controls.lean`). So the kernel checker is tight to about $1.5\times10^{-10}$
   and it does discriminate.
6. **[proved]** (paper proof in Details §4; it simplifies AGN's proof of their Prop. 3) Fix
   $\lambda\in(0,1)$, $\gamma_2>0$, $\delta_0,\delta_1\ge0$ and $d\in\mathbb R^{\mathcal X}$. Suppose $p$ maximises AGN's
   $S$ over all laws on fixed finite alphabets $\mathcal U\times\mathcal V\times\mathcal X$, and $(\omega_1,\omega_2)\ne0$ solves AGN (17)
   on the supports. Then $S$ is constant along both multiplicative perturbations on their
   common range. At an endpoint of that range we get a maximiser with strictly smaller
   $|\mathrm{supp}\,U|+|\mathrm{supp}\,V|$.

   With AGN Lemma 1, this gives AGN Thm 3's cardinality bound. The proof uses neither
   derivatives, nor AGN's Lemma 3, nor analyticity.
7. **[heuristic]** (estimate) The full `HLL40` formalization costs 4–6 months of focused
   work, with the main risk now in engineering, not mathematics. The breakdown is in
   Details §6. The kernel run itself needs about 6–7 CPU-hours of compute.

## Details

### 1. What the independent certificate certifies, box by box

**What one box certifies.** A box is $\{lo\le p\le hi\}\cap\{p\ge0,\sum p=1\}$, with integer endpoints over $2^{160}$.
On it, `bnb_rigorous.box_upper` majorises $G=\sum_jw_jh(c_j\cdot p)+\sum_kw_kg(d_k\cdot p)+\ell\cdot p$, where
$h=-t\ln t$ and $g=t\ln t$, by an affine function:
- each concave term is replaced by its tangent at the midpoint of the exact range of $c_j\cdot p$;
- each convex term is replaced by its chord over the range;
- Arb rounds every coefficient upward;
- the affine function is maximised exactly by the greedy LP.

There are 10 $h$-terms and 12 $g$-terms per map, and 3+3 per branch.

**Where the boxes go** (float re-run, identical node counts):
- *Map 0120 (HLL's orbit), 459,967 nodes.*
  - $T-G(\text{centre})$ over its 229,984 leaves: 4K at $10^{-7}$, 38K at $10^{-6}$, 55K at $10^{-5}$,
    98K at $10^{-4}$, 29K at $10^{-3}$ and 5K at $10^{-2}$.
  - So the bulk sits in the shell 10–1000× above the margin, not at the maximiser. This is why
    the count grows only logarithmically with the margin.
  - 43K leaves touch a face, mostly $p_{00}=0$; $p_{00}=0.0135$ at (19).
- *Map 0211, 393,769 nodes.* Its maximum is about $9.9\times10^{-5}$ below $T$, yet 85K of its 197K
  leaves touch the boundary, and 67K have $p_{11}\to0$.
- *Maps 0011 and 0202, about 400K nodes each.* These are one-sided. Their near-maximal set is a
  ridge of product laws ($V\perp U$), and the ridge reaches the boundary.

The tangent error of $h$ on $[0,w]$ is about $w/e$: linear in the width, not quadratic. That is
what makes boundary-adjacent boxes expensive.

**What the slack buys.** `HLL40` allows $\tau$ up to about $G(19)+1.3\times10^{-6}$, from slack
$8.3\times10^{-7}/\lambda$ above $T_5$. We keep $10^{-7}$ for Lemma B and for numerics. At $1.2\times10^{-6}$ map 0120
needs 418,265 nodes, against 459,967 at $5\times10^{-7}$: only 9% fewer.

**Data processing for one-sided maps** (Claim 2). Let $X=\varphi(U)$. Then:
- $Y$–$U$–$X$ trivially and $U$–$X$–$Y$, so $I(U;Y)=I(X;Y)$;
- $V$–$U$–$Z$, so $I(V;Z)\le I(U;V)$.

Hence $G\le-\alpha H(Y)-\bar\alpha H(Z)+I(X;Y)+a\cdot p_X=G_{U=X}(p_X)$. The case $X=\varphi(V)$ is
symmetric. The constant maps are covered by both. ∎

### 2. Scheme K (the kernel-friendly box bound)

All quantities are integers with fixed scales:
- coefficients over $10^{12}$, which is exact for HLL's decimals;
- box coordinates over $2^{64}$;
- logs over $2^{64}$;
- constants over $10^{12}2^{148}$;
- affine coefficients over $10^{24}2^{64}$.

For each term:
- **$t$-ranges.** For every $k$, $\max_K C\cdot p\le C_k2^{64}+\sum_i[(C_i-C_k)^+hi_i-(C_k-C_i)^+lo_i]$, by LP duality. We
  evaluate one candidate, the greedy breakpoint along a precomputed coefficient order. It is
  exact for the right $k$ and sound for every $k$.
- **Concave $h$.** We use $-t\log t\le m-(1+L)t$, where $m=(256+i)(65536+j)/2^{24+e}$ is a grid point and
  $L\le\log m$ comes from the table. *Any* $m>0$ is sound. Without an anchor, $m$ is the grid point at
  or below the midpoint of the range. With an anchor $u\in[0,2^{12}]^4$, it is the grid point at or
  below $C\cdot a$, where $a=lo+\lfloor(hi-lo)u/2^{12}\rfloor$.
- **Convex $g$.** On $[t_1,t_2]$ we use the chord with $A\ge t_1\log t_1$ and $B\ge t_2\log t_2$. These come from
  $t\log t\le t(\log s+t/s-1)$ at the grid point $s\le t$, rounded up. The slope $\sigma\ge(B-A)/(t_2-t_1)$ is rounded
  up to $2^{-64}$. We clamp $t_1\ge0$. If the grid search fails, the fallback is
  $t\log t\le\max(0,t(t-1))$.
- **Final step.** The affine majorant is maximised by the 4-candidate LP formula, and the check
  is one integer inequality.

**Log table.** It has 514 entries:
- `LA[i]` $\ni2^{64}\log(1+i/256)$, $i<256$;
- `LB[j]` $\ni2^{64}\log(1+j/65536)$, $j\le256$;
- $\log2$.

Each enclosure is at most 3 units of $2^{-64}$ wide. They come from 24/6/44 terms of the atanh
series, exactly the bound of Claim 3. The grid has relative spacing $2^{-16}$, so a tangent
misplacement costs about $w\cdot2^{-18}$ per term.

**Anchors.** For a box that fails without an anchor, the generator runs 25 Frank–Wolfe steps,
in floating point and untrusted, on the concave majorant: $h$-terms exact, $g$-terms by
chords. It quantises the maximiser to 12 bits per coordinate. Tangents at the majorant's
maximiser make the bound equal to the majorant's maximum, so the only remaining error comes
from the chords.

| variant (exact unless noted) | nodes | leaves |
|---|---:|---:|
| independent cert, all 27 orbits + 2 branches, $T_5$ | 2,531,505 | 1,265,767 |
| … minus the 9 one-sided orbits (Claim 2) | 1,664,540 | 832,280 |
| scheme K, midpoint tangents, $\tau$ | 1,618,262 | 809,141 |
| float: 3 tangent re-linearisations at the LP vertex, maps 0120 / 0211 | 291,917 / 290,489 | |
| float: second-order Taylor bounds + exact box QP, maps 0120 / 0211 | 411,703 / 380,887 | |
| **scheme K, Frank–Wolfe anchors, $\tau$** | **547,108** | **273,564** |

Per job with anchors: 0120 159,195; 0211 110,559; 0212 105,333; the other 15 maps between 945
and 22,333 each; the branches 57 and 75.

**Certificate size.**
- Tree shape: 547,108 symbols (split / leaf / anchored leaf), 63 KB gzipped.
- Anchors: 157,198 × 4 × 12 bits, 0.77 MB gzipped.
- Splits are recomputed by the checker (longest side of the bounds-consistent hull), so no box
  coordinates are stored.

### 3. The Lean checker

Files are in `attempts/marton-inner-bound-tightness/lean/HLL40/`. They are built with
`sh attempts/marton-inner-bound-tightness/lean/build40.sh <Modules>`, outside the lake package,
on Lean 4.36.0 and Mathlib v4.36.0.

**Computational part (core Lean only).**
- `Basic.lean` holds the types `Tbl`, `Term` and `Model`, and the scale constants.
- `Tables.lean` holds the 514-entry log table, as two complete binary trees indexed by bits:
  8–9 kernel case splits per lookup.
- `Checker.lean` holds:
  - `lpAcc`, `lpCand`, `breakIdx`, `lpMaxO`, `lpMinO` and `lpMax`;
  - `gridFloor`, `logLo`, `logHi` and `xlogxUp`;
  - `hPoint`, `hStep`, `gStep`, `boxBound` and `checkBox`, with the anchor optional;
  - `tighten`, `longest` and the certificate checker `checkCert` (inductive `Cert`, splits
    recomputed in the kernel);
  - `bnb`, a fuelled in-kernel branch and bound (see Dead ends).
- `Models.lean` holds the integer data of all 20 jobs and $\tau$.

Each function is a line-by-line transcription of `code/bnb-kernel/schemek.py`. Python and Lean
agree on every sampled box. Each Lean theorem checks a box the Python generator certified, and
the control below checks one it rejects.

**Controls** (`Controls.lean`). On a $2^{-32}$-box around HLL's optimiser (19) on map 0120, scheme K
exceeds $G(19)$ by $1.5\times10^{-10}$. Kernel evaluation proves both of:
- `checkBox … (G(19)+1e-9) = true`;
- `checkBox … (G(19)-1e-9) = false`.

So the kernel checker is tight and it does discriminate. It is not vacuously `true`.

**Kernel timings** (user CPU of the `lean` process minus the import baseline; shared M4):

| test | what is checked | kernel time |
|---|---|---:|
| `Timing20` | 20 midpoint leaves of map 0120, one theorem each | 83 ms / leaf |
| `TimingA20` | 20 anchored leaves of map 0120, one theorem each | 73 ms / leaf |
| `TimingS5` | 6-leaf subtree, one `checkCert` theorem | 87 ms / leaf |
| `TimingS15` | 24-leaf subtree | 148 ms / leaf |
| `TimingS40` | 80-leaf subtree | 163 ms / leaf |
| `TimingCert` | 300-leaf subtree (RSS 2.5 GB, swapping) | 419 ms / leaf |
| first version, 4-candidate LP | 20 midpoint leaves | 135 ms / leaf |

The single-candidate LP gave the 1.6× speed-up in the last row. Within one declaration the cost
per leaf grows with the subtree. We did not isolate the cause. Two probable causes are the
growing kernel caches and the fact that child boxes are lazy expressions of their ancestors. So the certificate must be split into small declarations, of about 1–8
leaves each, rooted at literal boxes.

**Soundness.** `checkBox_sound` (Soundness.lean) and `checkCert_sound`/`checkCert_root` (CertSound.lean) compile; `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both.

### 4. AGN 2019 Theorem 3, and a derivative-free proof of the part we need

**Statement (AGN, IEEE TIT 65(3):1361–1371, 2019, §I-B, Thm 3).** Let $(U,V)\to X\to(Y,Z)$.
Fix $\delta_1,\delta_0,\gamma_2\ge0$, $\lambda\in[0,1]$ and $d\in\mathbb R^{\mathcal X}$. Consider
$$\max_{p(x)}\Big\{-(\delta_1+\lambda(\delta_0+\gamma_2))I(X;Y)-(1-\lambda)(\delta_0+\gamma_2)I(X;Z)+\max_{p(u,v|x)}[(\delta_1+\gamma_2)I(U;Y)+\gamma_2I(V;Z)-\gamma_2I(U;V)]-\textstyle\sum_xd_xp(x)\Big\}.$$
This maximum is attained by some $(U,V)$ with $|\mathcal U|+|\mathcal V|\le|\mathcal X|+1$, and $X$ may be taken to be a function of $(U,V)$.

AGN's proof has three parts:
- **Prop. 3.** A cardinality-minimal maximiser admits no nonzero $(\omega_1,\omega_2)$ with
  $\sum_up(u)\omega_1(u)=0$, $\sum_vp(v)\omega_2(v)=0$ and $\sum_{uv}p(u,v,x)(\omega_1(u)-\omega_2(v))=0$ for all $x$. This is (17).
  AGN prove it with second derivatives, Lemma 3, and a Case 2 argument.
- **Lemma 1.** Linear algebra: if $|\mathcal U|+|\mathcal V|>|\mathcal X|+1$, a nonzero solution exists.
- **Remark 4.** Determinism: the functional representation lemma.

**Our instance.** $G$ is $S$ with:
- $\delta_0=\delta_1=0$, $\gamma_2=1$, $\lambda=\alpha_0\in(0,1)$;
- $d_x=-a_x+\alpha H(T_Y(\cdot|x))+\bar\alpha H(T_Z(\cdot|x))$.

This identification is independent-cert Claim 1(a).

**Derivative-free proof of Prop. 3 for $\lambda\in(0,1)$, $\gamma_2>0$** (Claim 6). Write $D=H(Y)-H(Z)$ and work with
$\delta_0=\delta_1=0$, $\gamma_2=1$. The general case adds only terms that are convex along the perturbations.
AGN's (13) and (15) read:
$$S=(1-\lambda)D-H(Y|U)+H(V|U)-H(V|Z)+\lambda H(Y|X)+(1-\lambda)H(Z|X)-d\cdot p_X,$$
$$S=-\lambda D-H(U|Y)+H(U|V)-H(Z|V)+\lambda H(Y|X)+(1-\lambda)H(Z|X)-d\cdot p_X.$$
Restrict $\omega_1,\omega_2$ to the supports of $U$ and $V$. Consider the two perturbations:
- $p^{(1)}_\varepsilon=p\,(1+\varepsilon\omega_1(u))$, which keeps $p(v,x|u)$;
- $p^{(2)}_\varepsilon=p\,(1+\varepsilon\omega_2(v))$, which keeps $p(u,x|v)$.

Each is a law on the same alphabets for $\varepsilon$ in a closed interval $R_i\ni0$, and $0$ is interior to it. By (17), both induce the
same $p_\varepsilon(x)$, which is affine in $\varepsilon$, so $D(\varepsilon)$ is one common function.

Along $p^{(1)}$:
- $H(Y|U)$, $H(V|U)$, $H(Y|X)$, $H(Z|X)$ and $d\cdot p_X$ are affine in $\varepsilon$, since each is a $p_\varepsilon(u)$- or
  $p_\varepsilon(x)$-average of fixed numbers;
- $-H(V|Z)$ is convex, because conditional entropy is concave in the joint law and $p_\varepsilon(v,z)$ is
  affine.

So $S^{(1)}=(1-\lambda)D+\varphi_1$ with $\varphi_1$ convex, and likewise $S^{(2)}=-\lambda D+\varphi_2$ with $\varphi_2$ convex. Hence
$$\psi:=\lambda S^{(1)}+(1-\lambda)S^{(2)}=\lambda\varphi_1+(1-\lambda)\varphi_2$$
is convex on $I=R_1\cap R_2$, because the $D$ terms cancel.

Since $p$ is a maximiser, $S^{(i)}(\varepsilon)\le S(p)$ on $R_i$. So $\psi\le\psi(0)$ on $I$, with $0$ interior to $I$. A convex function
on an interval with an interior maximum is constant. So
$$\lambda(S(p)-S^{(1)})+(1-\lambda)(S(p)-S^{(2)})\equiv0,$$
with both brackets $\ge0$ and $\lambda,1-\lambda>0$, which forces $S^{(1)}=S^{(2)}=S(p)$ on all of $I$, endpoints included.

$I$ is bounded, because some $\omega_i\ne0$ has entries of both signs. At $\varepsilon_+=\max I$, one perturbation
reaches the end of its own range, so some $p(u)(1+\varepsilon_+\omega_1(u))$ or $p(v)(1+\varepsilon_+\omega_2(v))$ vanishes. Supports never
grow, so $|\mathrm{supp}\,U|+|\mathrm{supp}\,V|$ drops strictly, while $S$ stays at its maximum. ∎

*What this removes.* AGN's second-derivative computations and their Appendix Lemma 3 are not
needed. Neither is the analyticity point flagged in the independent-certificate file: whether
$g\equiv0$ on the common range implies $g\equiv0$ on each full range. We only ever move to the endpoint of
the *common* range.

*Novelty check.* We compared against AGN's own proof (§II), Remark 5 and HLL's use of the theorem.
We did not search the later literature, so we do not claim this simplification is new.

**How it closes the cardinality reduction, without any a-priori bound on alphabets.** Fix finite
$\mathcal U,\mathcal V$. Then:
1. $S$ is continuous on the compact simplex, so it attains its maximum $M_{\mathcal U\mathcal V}$.
2. Among the maximisers, take one minimising $|\mathrm{supp}\,U|+|\mathrm{supp}\,V|$ (`Nat.find`).
3. If that sum exceeds $|\mathcal X|+1$, Lemma 1 on the supports and Claim 6 give a contradiction.
4. Relabelling the supports gives a law on $\mathrm{Fin}\,a\times\mathrm{Fin}\,b\times\mathcal X$ with $a+b\le|\mathcal X|+1=4$ and the same value.

So no Gohari–Anantharam bound is needed.

**Determinism** at fixed small alphabets uses the same endpoint trick. For a cell $(u,v)$ whose
$p(\cdot|u,v)$ has two support points $x_1,x_2$, perturb along $e_{x_1}-e_{x_2}$:
- $G$ is convex along this line, because $I(U;Y)$ and $I(V;Z)$ are convex in the channel at fixed
  input, and $-H(Y)$, $-H(Z)$ are convex;
- so one endpoint does at least as well, and there the support shrinks.

Induct on total support. This is independent-cert Claim 1(b) made constructive.

**Lean statement against the repository objects.** Let `hllG (P : ProbDist (U × V × Fin 3)) : ℝ` be
$G$ in nats, defined from the same Core/Bridge entropies as `hllMarton` (`HLL/MartonGlue.lean`) on
the base channel `hllBase` (`HLL/Channel.lean`), with $\alpha$, $a$ the rationals of `model.py`. The
statements are:

```lean
-- L40c-i (AGN, specialised; derivative-free proof)
theorem agn_reduction (τ : ℝ)
    (h : ∀ a b : ℕ, a + b ≤ 4 → ∀ P : ProbDist (Fin a × Fin b × Fin 3), hllG P ≤ τ) :
    ∀ (U V : Type) [Fintype U] [Fintype V] (P : ProbDist (U × V × Fin 3)), hllG P ≤ τ
-- determinism + case analysis + symmetry + data processing
theorem small_reduction (τ : ℝ)
    (hmap : ∀ f ∈ mapReps, ∀ q : ProbDist (Fin 2 × Fin 2), Gmap f q ≤ τ)
    (hbr : ∀ q : ProbDist (Fin 3), Gbranch .u q ≤ τ ∧ Gbranch .v q ≤ τ) :
    ∀ a b, a + b ≤ 4 → ∀ P : ProbDist (Fin a × Fin b × Fin 3), hllG P ≤ τ
-- link to the checker
theorem Gmap_eq_Gval (f) (q) : Gmap f q = Gval (mapModel f) [q (0,0), q (0,1), q (1,0), q (1,1)]
```

L40b, the dual bound, then consumes `∀ U V P, hllG P ≤ τ` by conditioning on $W=w$. The hypotheses of
`small_reduction` are discharged by `checkCert_sound` applied to the 20 job certificates.

### 5. Kernel cost of the full certificate

These are extrapolations from Details §3, labelled as estimates.

**Per leaf.** Take 75–90 ms of kernel time, measured on independent declarations and on
6-leaf chunks.

**Totals.**
- Anchored certificate (273,564 leaves): about 5.7–6.8 CPU-hours.
- Midpoint certificate (809,141 leaves): about 19 CPU-hours.
- The independent certificate's 1.27M boxes, at the same cost: about 30 CPU-hours.

**Packaging.** The certificate is chunked into declarations of 1–8 leaves:
- each chunk is rooted at a literal box, so no lazy box expressions build up;
- a coverage skeleton carries literal boxes at its nodes, and the checker verifies
  `tighten(split(parent)) = child` by literal comparison.

This gives about 40–60K chunk theorems. The Lean source would be about 10–30 MB:
- chunk boxes at 8 × 20 digits each;
- anchors at 4 × 4 digits;
- the tree shape.

It would be split into about 300–600 files, each checked in roughly 1–2 minutes by an
independent `lean` process. On 8 parallel processes the wall time is about 45–60 minutes.
That suits a one-off verification job, not every CI run. Memory per process stays below
1 GB, given the measured 2.5 GB for a 300-leaf declaration.

**Further 2–4× seem available, untested:**
- fixed-arity records instead of `List`s;
- a `Nat`-only LP for the $t$-ranges, since all coefficients are $\ge0$;
- precomputing per-term constants;
- better split rules.

Each was spotted while profiling but not implemented.

### 6. Plan, estimates and recommendation

| stage | content | estimate | risk |
|---|---|---|---|
| A | Finish the checker side: `TableOK` by kernel evaluation of 514 series enclosures; `Model.WF` for the 20 models; literal-box chunking and skeleton checker plus their soundness | 2–3 weeks | low |
| B | Generate and check the full anchored certificate; `#print axioms`; leanchecker | 1 week (≈ 6 CPU-h) | low–medium (engineering) |
| C | L40c-i: `agn_reduction` via the derivative-free proof (Details §4). Needs: $S$ on ProbDist and its continuity; multiplicative perturbations and the 6 affine identities; concavity of $H(A\mid B)$ along affine paths (from `Bridge.condEntropy_concave`, `ContinuityAndShearer.lean`); Lemma 1 (rank–nullity); max over fixed alphabets and minimal support; relabelling supports into `Fin` | 4–6 weeks | medium |
| D | `small_reduction`: determinism (endpoint trick plus convexity of $I(U;Y)$ in the channel), the $(2,2)$/$(1,3)$/$(3,1)$ case analysis, the data-processing lemma for one-sided maps (Claim 2), the $U$/$V$ relabelling symmetry, and `Gmap_eq_Gval` | 3–4 weeks | medium |
| E | L40a, L40b, L40d, L40e from the earlier plan (mixture bound, dual bound, Lemma B, numerics at $p^*$) | 5–8 weeks | low–medium |

**Total for `HLL40`: about 4–6 months**, the same as the original estimate. The risk profile has
changed:
- the two items marked "research-level / feasibility unproven" are now concrete engineering;
- the AGN step has a short convexity proof;
- the kernel route is measured end-to-end, both on real leaves and on real certificate
  subtrees, with tight controls.

**Recommendation: GO**, in this order: A, then B, then C and D in parallel, then E.

- A and B settle the only remaining feasibility question, the full kernel run, within about
  a month of work and a few CPU-hours.
- If B's chunked run turns out more than 3× slower than extrapolated, the 2–4× checker
  optimisations of §5 are the fallback.

**No-go triggers:**
- the chunked kernel cost per leaf exceeds about 0.5 s, which would mean a total above 40
  CPU-hours;
- memory per chunk declaration exceeds about 4 GB.

Neither is indicated by the measurements.

**Alternative routes considered:**
- **`native_decide` or `Lean.ofReduceBool`.** This would take seconds of compute, but it is
  excluded by the repository's axiom rule.
- **A different, more robust counterexample.** A channel with a larger Marton gap than HLL's
  $1.9\times10^{-6}$ would let a coarser box bound and fewer boxes suffice. This is new research;
  nothing is known.
- **Checking HLL's own certificate.** HLL store no boxes, only digests, and they use a
  $\delta$-cutoff plus face recursion, which adds boundary lemmas. Our closed-simplex scheme
  needs neither.
- **An outer bound without auxiliaries.** Rejected: the gap is too small, and any usable bound
  must essentially compute $B_T$.

## Verification

**Python.**
- `python -I code/bnb-kernel/test_schemek.py 60` reports 0 failures. It compares scheme-K bounds
  with $G$ evaluated in 60-digit `decimal` arithmetic, at random points of random boxes (30%
  touching the boundary), for 4 maps and both branches. The minimum of bound − $G$ is
  $6\times10^{-11}$.
- The table enclosures are checked against `decimal` logarithms.
- At margin 0, scheme K reproduces the independent certificate's node counts on maps 0121 and
  0122 exactly (4,019 and 4,535). The Arb version (`bnb_rigorous.py`) uses the same split rule
  and an equivalent bound.
- Full runs: `python -I code/bnb-kernel/bnb.py --job <job> [--fw] --out …`, one job at a time,
  single-threaded, about 5 min in total per variant. Logs and the summary are in
  `code/bnb-kernel/results/`.

**Lean.**
- Every module in `lean/HLL40/` compiles with Lean 4.36.0 and Mathlib v4.36.0, except as stated
  in Claim 4.
- `decide +kernel` is the only evaluation mechanism. There is no `native_decide` and no
  `Lean.ofReduceBool`, and `#print axioms` on the control theorems gives the standard three.
- The Lean checker and the Python generator are transcriptions of each other. Their agreement
  is tested only on the sampled boxes and subtrees (20 + 20 + 6 + 24 + 80 + 300 leaves, plus the
  two controls), not proved.

**Reproduce.** Run `sh attempts/marton-inner-bound-tightness/lean/build40.sh <Modules>`, with the
modules in dependency order:
1. `Basic Tables Checker Models` (the checker);
2. `Analysis Soundness CertSound` (the proofs, with `#print axioms`);
3. `Controls` (the axioms of the `decide +kernel` controls are `[propext]`);
4. `Boxes ABoxes CertSub CertScale Timing1 Timing20 TimingA20 TimingS5 TimingS15 TimingS40
   TimingCert` (the timings).

The data files are generated by `code/bnb-kernel/emit_lean.py`
(`tables`, `models`, `boxes`, `aboxes`, `cert`, `certs`).

**Not checked.**
- No second party has reviewed these files.
- The derivative-free AGN argument (Claim 6) is a paper proof, checked only by its author.
- `TableOK` itself is not yet discharged in Lean.
- The extrapolations in §5 assume the chunked run behaves like the measured small declarations.

## Dead ends

- **Second-order Taylor bounds with an exact box-constrained QP.** We used per-term bounds
  $h(t)\le h(m)+h'(m)(t-m)-(t-m)^2/(2t_2)$ and $g(t)\le g(m)+g'(m)(t-m)+(t-m)^2/(2t_1)$, together with the exact
  concave QP over the box slice, falling back to first order when the quadratic is not concave.
  This saved only 1.6% on 0120 and 2.8% on 0211 (float experiment, `so_diag.py`, kept in the
  scratchpad only).
  - *Obstruction.* The leaves are not where curvature helps. They sit in a shell 10–1000× above
    the margin and on faces where some $t\to0$.
  - Near a face, the convex terms' $1/t_1$ curvature bound blows up and the QP is often not
    concave, so the fallback fires.
  - Near the maximiser the gain is real but few boxes live there.
- **Spending the extra slack.** Moving from $5\times10^{-7}$ to $1.2\times10^{-6}$ saves only 9% on 0120. The box
  count is logarithmic in the margin. The slack is still useful as headroom for rounding in the
  table and anchors.
- **In-kernel branch and bound without certificate data** (`bnb` in `Checker.lean`). This lets
  the kernel decide leaf-or-split by itself. It works, but it evaluates every internal node
  too. On a 4,019-node job the kernel's term cache grew past 3 GB and the run started swapping
  (killed after 14 min). Certificates with a recorded tree, plus per-declaration chunks of a few
  hundred leaves, avoid both problems.

## References

- V. Anantharam, A. Gohari, C. Nair, "On the evaluation of Marton's inner bound for two-receiver
  broadcast channels", IEEE Trans. Inf. Theory 65(3):1361–1371, 2019. Author copy:
  chandra.ie.cuhk.edu.hk/pub/papers/BC/Marton-update.pdf, fetched 2026-11-28. Read: §I-B
  (Thm 3), §II (Prop. 3, Remark 5, Lemma 1), Appendix A (Lemma 3).
- M. Huang, Y. Liu, Y. Liu, arXiv:2608.19869v1 (2026), eqs. (14)–(25), (40).
- Prior attempts in this folder:
  - `2026-11-27-claude-opus-5-5-independent-certificate.md`, the certificate analysed here;
  - `2026-11-27-claude-opus-5-5-lifting-verification.md`, for L40a, L40b and L40d;
  - `2026-11-28-claude-opus-5-5-lean-disproof-plan.md`, the `HLL40` statement and the L40 tree.
- Mathlib: `Real.hasSum_log_one_add`, `Real.convexOn_mul_log`, `Real.log_le_sub_one_of_pos`.
