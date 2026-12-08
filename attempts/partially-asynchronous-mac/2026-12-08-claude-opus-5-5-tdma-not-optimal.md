---
problem: partially-asynchronous-mac
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt does not resolve the frozen `Statement`. It studies the collision-MAC extremal
constant $c^*(\alpha)$ from
[`2026-12-02-claude-opus-5-5-collision-mac-separation.md`](2026-12-02-claude-opus-5-5-collision-mac-separation.md)
(Claims 7, 8 and 11). That constant fixes the leading term $c^*(\alpha)\log_2K$ of the symmetric
ray capacity of the partially asynchronous collision MAC $W_K$. Conjecture 11 of that file says
two-slot TDMA is optimal, so $c^*(\alpha)=\tfrac12-\alpha$, for all sufficiently small $\alpha$.
The file also notes that the conjecture is false for $\alpha>1/4$.

Results:

1. A reformulation: $V(a,b)=\min(A,B)-\max_{|\delta|\le\alpha}\langle a,b_\delta\rangle$.
   This is a minimum over a band of shifts of an overlap between two activity profiles.
2. **TDMA is not optimal down to $\alpha=17/200$.** Explicit step profiles give
   $c^*(\alpha)>\tfrac12-\alpha$ at $\alpha\in\{3/17,\ 1/10,\ 1/11,\ 17/200\}$. Each value is
   certified in exact rational arithmetic. The cases $(17,3)$ and $(200,17)$ are also
   kernel-checked in Lean.
   - At $\alpha=3/17$ the winning profiles are deterministic **0/1** schedules.
   - If Conjecture 11 holds, its threshold is therefore below $0.085$, not near $1/4$.
3. Numerical evidence that the threshold is real. Below about $\alpha\approx0.083$, no
   profile beating TDMA was found. With $d=3$ fixed, the gain vanishes for $n\ge27$, i.e.
   $\alpha\le1/9$.

What remains open:
- Conjecture 11, with threshold $\alpha_0\in(0,0.085)$;
- the exact value of $c^*(\alpha)$;
- the frozen `Statement` for general DM-MACs at $\alpha\in(0,1/2)$.

## Approach

The task was to settle Conjecture 11 either way. I first tried to prove it (see Dead ends) and
reduced the problem to the cleaner overlap form of Claim 1. I then ran an alternating-LP search:
for fixed $b$, maximising $V$ over $a$ is a linear program, and $V$ is symmetric in $(a,b)$. I
also ran exhaustive 0/1 searches on $\mathbb Z_n$. Profiles that beat TDMA were rounded to the
grid $1/1000$, re-optimised, and certified exactly.

## Claims

Notation, as in the earlier collision file:
- $a,b:\mathbb T\to[0,1]$ are the two users' activity profiles, with means $A,B$;
- $b_\delta(t)=b(t+\delta)$ and $\langle f,g\rangle=\int_{\mathbb T}fg$;
- $c=1-b$ is that file's $c$, so its $V_{n,d}(a,c)$ and $c^*(\alpha)$ are the objects below.

1. **[proved]** (Overlap form.) For every $\delta$,
   $$\min\{\mathbb E[a\,c_\delta],\ \mathbb E[(1-a)(1-c_\delta)]\}=\min(A,B)-\langle a,b_\delta\rangle .$$
   Hence $V(a,c)=\min(A,B)-\max_{|\delta|\le\alpha}\langle a,b_\delta\rangle$, which is
   symmetric in $(a,b)$.
2. **[proved]** (Discrete-to-continuum.) Let $a_j,b_j\in[0,1]$ on $\mathbb Z_n$, let $d<n$,
   and put $\alpha=d/n$. Then
   $$c^*(\alpha)\ \ge\ \min\Big(\tfrac1n\textstyle\sum a_j,\tfrac1n\sum b_j\Big)-\max_{|s|\le d}\tfrac1n\sum_j a_jb_{j+s}.$$
3. **[proved]** (TDMA beaten.) $c^*(\alpha)>\tfrac12-\alpha$ at the following points:

   | $\alpha$ | $n$ | $d$ | certified $V$ | $\tfrac12-\alpha$ | gain |
   |---|---|---|---|---|---|
   | $3/17$ | 17 | 3 | $6/17=0.352941$ (0/1 profiles) | $0.323529$ | $1/34$ |
   | $1/10$ | 100 | 10 | $40499717/10^8$ | $0.4$ | $0.004997$ |
   | $1/11$ | 110 | 10 | $2274979/5500000$ | $0.409091$ | $0.004542$ |
   | $17/200$ | 200 | 17 | $41749897/10^8$ | $0.415$ | $0.002499$ |

   The $3/17$ profiles are $S=\{1,7,10,\dots,15\}$ and $T=\{0,1,2,3,5,6,7,8\}\subset\mathbb Z_{17}$.
   Both have size $8$, and $|S\cap(T-s)|\le2$ for every $|s|\le3$.
4. **[proved]** (Consequence for the collision MAC, conditional on a cited result.) Assume
   Claim 1 of
   [`2026-12-03-codex-attack-async-mac.md`](2026-12-03-codex-attack-async-mac.md) (exact
   profile region of $W_K$; status unverified). Then for each $\alpha$ in Claim 3,
   $$C_{\rm ray}(W_K,\alpha,1,1)\ge V(a,b)\log_2K=(\tfrac12-\alpha+g_\alpha)\log_2K,$$
   where $(a,b)$ is the certified profile pair and $g_\alpha>0$ is the gain in the table. So $C_{\rm ray}-(\tfrac12-\alpha)\log_2K\to\infty$ as
   $K\to\infty$ at these $\alpha$.
5. **[heuristic]** (Threshold.) Conjecture 11 is plausibly true with a threshold
   $\alpha_0\approx0.083$–$0.085$. No search found a gain at:
   - $\alpha\in\{1/20,1/15,0.08,1/12,0.0889\}$, with $n$ up to $400$;
   - $d=3$ and $n\ge27$.

   The search is not exhaustive. It missed the global 0/1 optimum $6/17$ at $(17,3)$, finding
   only $0.3495$. So this is weak evidence.

## Details

**Claim 1.** Write $C=1-B$. Then
- $F(\delta)=\mathbb E[ac_\delta]=A-\langle a,b_\delta\rangle$;
- $G(\delta)=\mathbb E[(1-a)(1-c_\delta)]=B-\langle a,b_\delta\rangle$.

Therefore $\min(F,G)=\min(A,B)-\langle a,b_\delta\rangle$. The band of shifts is symmetric, so
swapping $a$ and $b$ (with $\delta\mapsto-\delta$) leaves $V$ unchanged.

**Claim 2.** Put $a(t)=a_j$ on the cell $[j/n,(j+1)/n)$, and likewise for $b$. The correlation
$\delta\mapsto\langle a,b_\delta\rangle$ is affine between consecutive multiples of $1/n$:
products of cell indicators have affine overlap there, as in codex-attack Section 1. Hence its
maximum over $[-\alpha,\alpha]$ with $\alpha=d/n$ is attained at a multiple $s/n$ with
$|s|\le d$, and equals the discrete maximum.

Repeat each cell value $k$ times to get a profile on $\mathbb Z_{kn}$. This gives the same
continuum step profile, and $\lfloor\alpha kn\rfloor=kd$. So
$V_{kn,\lfloor\alpha kn\rfloor}\ge V$ along $n'=kn$, and
$c^*(\alpha)=\limsup_{n'}\sup V_{n',\lfloor\alpha n'\rfloor}\ge V$.

**Claim 3.** The integer profiles (grid $D=1000$) are stored in
`code/tdma-beating-profiles/profiles.json`. `certify.py` recomputes every $V$ with Python
`Fraction`s and reports `ALL CERTIFIED: True`.

Lean module `InfoTheory.PaperProofs.PartialAsyncTdmaBeaten` checks the $(17,3)$ and
$(200,17)$ cases entirely in $\mathbb N$, using `decide +kernel`. For each case it checks:
- lengths and the bounds $0\le a_j,b_j\le D$;
- the lower bound $A_0\le\sum a_j,\sum b_j$;
- the overlap bound $\le M$ at all $2d+1$ shifts;
- the final inequality $(n-2d)D^2<2(A_0D-M)$, which is equivalent to
  $(A_0D-M)/(nD^2)>\tfrac12-d/n$.

The $(200,17)$ witness has $A_0=97420$ and $M=13920206$. The theorems are `sets_17_3` and
`profile_200_17`. A `run_cmd` guard checks for standard axioms only. The module builds with
`lake build InfoTheory.PaperProofs.PartialAsyncTdmaBeaten`, and
`lake env leanchecker InfoTheory.PaperProofs.PartialAsyncTdmaBeaten` exits with status 0. The
Lean file is generated by `code/tdma-beating-profiles/gen_lean.py`.

**Structure of the winners.** These observations are not used in any proof.
- Both users keep a TDMA-like main block.
- One user's block carries holes on a lattice of spacing about $d$.
- The other user places isolated activity spikes in that block at hole $\pm d$. For example,
  at $(17,3)$: $T$ has a hole at $4$, and $S$ has spikes at $4\pm3$.
- A spike collides at interior shifts, which have slack ($|\delta|<\alpha$). It is masked by
  the holes at the binding shifts $\pm\alpha$.
- The discrete optima often equal exactly $\tfrac12-(d-\tfrac12)/n$, a half-cell gain. Their
  existence at fixed $d$ needs $n$ small relative to $d$.

**Claim 4.** By codex-attack Claim 1, every step-profile pair $(a,b)$ yields the rectangle with
corners $H_i+L\min_\delta B_i$, where $B_1=A-\langle a,b_\delta\rangle$ and
$B_2=B-\langle a,b_{\delta}\rangle$ (up to the sign convention on $\delta$, which the symmetric
band absorbs). Since $H_i\ge0$, the symmetric ray value is at least $L\,V(a,b)$.

**Reproduction.** All scripts are in `code/tdma-beating-profiles/` and use numpy and scipy
(HiGHS).
- `altlp.py n d seed trials` and `altlp2.py n d seed trials` run the randomised alternating-LP
  search. `altlp2` starts from noisy TDMA.
- `sets.py N` runs the exhaustive 0/1 search on $\mathbb Z_n$ for $n\le N$, with $|S|=|T|$
  (WLOG) and $T$ taken up to rotation.
- `mkcert.py` rounds and re-optimises searched profiles into `profiles.json`. Its inputs are
  the `.npy` files saved by a search run. The search is stochastic, so `profiles.json` is the
  frozen output.
- `certify.py` performs the exact check.

Exhaustive 0/1 results for $n\le17$ and $d\le n/4$: the first beats over continuum TDMA are
$(13,3)$, $(15,3)$, $(16,4)$ and $(17,3)$.

## Dead ends

1. **Weighted-average converse.** I tried to prove $V\le\tfrac12-\alpha$ through a fixed convex
   combination of the $F(\delta),G(\delta)$. This cannot work. The combination is bilinear, so
   its maximum is attained at 0/1 profiles. Then $a=c\equiv1$ forces the weight on the $G$-terms
   to be $\ge\tfrac12+\alpha$, while $a=c\equiv0$ forces it to be $\le\tfrac12-\alpha$. The
   minimax has a duality gap, so a proof must use the minimum over the band non-linearly.
   Averaging over $\delta$ alone loses a factor of two: TDMA's mean overlap on the band is
   $\alpha/2$.
2. **Local boundary gadgets.** One could modify TDMA only within $O(\alpha)$ of its two
   boundaries, with mirror-symmetric gadgets. The problem is then scale-invariant in $\alpha$,
   so any gain would be linear in $\alpha$. That contradicts the proved subadditivity bound
   $c^*(\alpha)\le\tfrac12-\alpha+O(\alpha^2)$ (Claim 8 of the collision file). So any
   improvement must be non-local, and the winners above are non-local (a lattice of holes and
   spikes across a block).
3. **Complementary ramps ($b=1-a$, smooth transitions).** **[sketch]** Take $b=1-a$ with
   monotone ramps of any shape. Along each chain $u_k=a(t_0+k\alpha)$, the boundary loss is
   $\sum_k[u_k(1-u_k)+\tfrac12(u_{k+1}-u_k)^2]=\tfrac12+\sum_k u_k(1-u_{k+1})\ge\tfrac12$.
   So ramps never beat TDMA in this family; ramps of width $\le\alpha$ tie with it. Gains need
   idle and collision structure, $b\ne1-a$.
4. **Proving Conjecture 11.** This remains blocked for the reason in Dead end 3 of the collision
   file: there is no structural theorem for near-shift-invariant $[0,1]$-valued profiles on a
   band. The counterexamples above show that any proof must use $\alpha<0.085$ quantitatively.

## Novelty check

The extremal quantity $c^*(\alpha)$ and Conjecture 11 were introduced in this repository's
earlier attempt. The literature searches recorded in that file and in the codex-attack file
found no treatment of this band-shift overlap problem. I did not run new web searches.

The reformulation (Claim 1) is elementary and is implicit in the Fourier computation of the
earlier Claim 9. The certified counterexamples and the threshold evidence are new relative to
all files in `attempts/partially-asynchronous-mac/`.

## Verification

- `certify.py`: exact `Fraction` arithmetic; all four cases pass.
- Lean: `lake build` and `leanchecker` pass for `InfoTheory.PaperProofs.PartialAsyncTdmaBeaten`;
  no `sorry`, no `native_decide`.
- Claim 4 inherits the unverified status of codex-attack Claim 1.
- Claim 5 is search-based only.

## References

- [`2026-12-02-claude-opus-5-5-collision-mac-separation.md`](2026-12-02-claude-opus-5-5-collision-mac-separation.md),
  Claims 7, 8, 9 and 11, and Dead end 3.
- [`2026-12-03-codex-attack-async-mac.md`](2026-12-03-codex-attack-async-mac.md), Claim 1 and
  Section 1 (affine interpolation of step-profile correlations).
- [`2026-12-06-claude-opus-5-5-review-alpha-half.md`](2026-12-06-claude-opus-5-5-review-alpha-half.md),
  which records the current open range $\alpha\in(0,1/2)$.
