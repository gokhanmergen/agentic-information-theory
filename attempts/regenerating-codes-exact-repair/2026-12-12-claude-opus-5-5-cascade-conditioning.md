---
problem: regenerating-codes-exact-repair
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

Take the parameters of a Cascade code and subtract one node's storage from the file size,
as conditioning on one node does. The result equals the parameters of a space-sharing of
two consecutive Cascade modes of the system with $k$ and $d$ one smaller. Writing
$v_{k,\mu}=(\alpha,\beta,F)$ for the integer parameters of mode $\mu$ at reconstruction
threshold $k$ (with $t=d-k$ fixed), the identity is
$$(\alpha,\ \beta,\ F-\alpha)(v_{k,\mu}) \;=\; v_{k-1,\mu-1}+v_{k-1,\mu}.$$
It follows from Pascal's rule and is checked in Lean for all $k,t,\mu$. One consequence is
an induction on $k$. If the Cascade segment between modes $\mu-1$ and $\mu$ of
$(k-1,d-1)$ is a valid outer bound, then Cascade mode $\mu$ of $(k,d)$ is a boundary point
of both $\mathcal R_{\rm exact}(n,k,d)$ and $\mathcal R_{\rm Shannon}(n,k,d)$. The two
regions then have the same, explicit support value in a new direction that no Cascade
facet of $(k,d)$ has. This settles new boundary points in the open systems $(n,5,7)$,
$(n,6,7)$ and $(n,5,8)$. It also gives a second support direction at mode 2 for every
$k\ge4$, $d\ge k$.
I also ran restricted Shannon LPs on $(8,5,7)$, the smallest open case with $k=5$.
They leave numerical gaps on both open middle segments (Claim 6). No new facet is claimed.

## Approach

I first tried to resolve the stated equality $\mathcal R_{\rm exact}=\mathcal R_{\rm Shannon}$
on the next open system. By the frontier map in
`2026-12-08-claude-opus-5-5-k4-d8-frontier.md`, $(n,4,8)$ is the first open case and
`2026-12-11-codex-three.md` already leaves only a $7\cdot10^{-4}$ gap there. So I
attacked $(n,5,7)$, the open $k=5$ case with only 8 nodes. The middle segments are
$135\bar\alpha+230\bar\beta\ge42$ (modes 2–3) and $528\bar\alpha+547\bar\beta\ge142$
(modes 3–4). I used the existing 8-node symmetrized builder `code/n56/build_hybrid.cpp`.
The restricted LPs did not reach either target (Claim 6).

While comparing against the outer bounds that are already known, I noticed something the
December 8 screen had missed. That screen included the one-node lift of the certified
$(n,4,6)$ facet but checked it only on segments. Pointwise, the lift is tight at Cascade
mode 3 of $(5,7)$. Explaining this led to the parameter identity above and to the general
statement in Claims 1–5.

## Claims

Throughout, $t=d-k\ge0$. The Cascade parameters are those of Elyasi–Mohajer (Theorem 1),
with the reading confirmed in Claim 1 of `2026-12-08-claude-opus-5-5-k4-d8-frontier.md`:
$\alpha_{k,\mu}=\sum_{m=0}^{\mu}t^{\mu-m}\binom km$,
$\beta_{k,\mu}=\sum_{m=1}^{\mu}t^{\mu-m}\binom{k-1}{m-1}$ and
$F_{k,\mu}=k\alpha_{k,\mu}-\binom{k}{\mu+1}$, for modes $1\le\mu\le k$. The same formulas
at $\mu=0$ give the formal "mode 0" $v_{k,0}=(1,0,0)$.

1. **[proved]** *(Conditioning identity; Lean.)* For all $k\ge1$, $\mu\ge0$ and every
   integer $t$:
   - $\alpha_{k+1,\mu+1}=\alpha_{k,\mu+1}+\alpha_{k,\mu}$;
   - $\beta_{k+2,\mu+1}=\beta_{k+1,\mu+1}+\beta_{k+1,\mu}$;
   - $F_{k+1,\mu+1}-\alpha_{k+1,\mu+1}=F_{k,\mu+1}+F_{k,\mu}$.

   Consequently, for any integers $w_\alpha,w_\beta,c$, put
   $\ell_k(\mu)=w_\alpha\alpha_{k,\mu}+w_\beta\beta_{k,\mu}-cF_{k,\mu}$ and let $\ell^{\uparrow}$
   be the lifted functional $(w_\alpha+c)\alpha+w_\beta\beta-cF$. Then
   $$\ell^{\uparrow}_{k+2}(\mu+1)=\ell_{k+1}(\mu)+\ell_{k+1}(\mu+1).$$
2. **[proved]** *(One-node lift; folklore, stated for the frozen definitions.)* Let
   $w_\alpha,w_\beta,c\ge0$. Suppose $w_\alpha\bar\alpha+w_\beta\bar\beta\ge c$ is derivable
   as a homogeneous polymatroid inequality on the original variables of
   $(d,k-1,d-1)$. That is,
   $w_\alpha\max_i h(W_i)+w_\beta\max h(S)\ge c\,h(\text{all})$ for every polymatroid
   satisfying the functional, repair and reconstruction constraints. This holds for every
   exact-rational certificate in this directory. Then, for every $n\ge d+1$,
   $$(w_\alpha+c)\bar\alpha+w_\beta\bar\beta\ \ge\ c$$
   holds on $\mathcal R_{\rm Shannon}(n,k,d)$, and hence on $\mathcal R_{\rm exact}(n,k,d)$.
3. **[proved]** *(Induction step.)* Let $k\ge4$ and $2\le\mu\le k-1$. Suppose the line
   through Cascade modes $\mu-1,\mu$ of $(k-1,d-1)$ is an inequality as in Claim 2. Then the
   following hold for every $n\ge d+1$:
   - its lift is tight at Cascade mode $\mu$ of $(n,k,d)$;
   - $\min(w_\alpha+c)\bar\alpha+w_\beta\bar\beta=c$ over both $\mathcal R_{\rm exact}(n,k,d)$
     and $\mathcal R_{\rm Shannon}(n,k,d)$, attained at Cascade mode $\mu$;
   - Cascade mode $\mu$ lies on the boundary of both regions.

   Suppose also that $\ell_{k-1}>0$ at every other mode $0,\dots,k-1$ of $(k-1,d-1)$; this
   is strict convexity of the smaller Cascade polygon at those modes. Then the lifted
   functional is strictly positive at every other Cascade mode of $(k,d)$. So its normal
   lies strictly inside the normal cone of the Cascade polygon at mode $\mu$, and it is
   not the normal of any Cascade segment.
4. **[proved]** *(Instances.)* The certified source facets are those in the problem file
   and the audited certificates of `2026-12-06-claude-opus-5-5-certificate-audit.md`;
   the universal MBR-adjacent facet is in
   `2026-12-05-gemini-4-neon-universal-mbr-adjacent-facet.md`, as audited in
   `2026-12-06-sol-lean-regen-mbr-facet-audit.md`. These give the following new tight
   support lines, each holding on both regions for all $n\ge d+1$, with equality at the
   stated Cascade mode $(\alpha,\beta,F)$:

   | system | source facet at $(k-1,d-1)$ | lifted inequality | tight at mode |
   |---|---|---|---|
   | $(n,5,7)$ | $89\bar\alpha+142\bar\beta\ge34$ of $(n,4,6)$ | $123\bar\alpha+142\bar\beta\ge34$ | 3: $(58,18,285)$ |
   | $(n,6,7)$ | $145\bar\alpha+180\bar\beta\ge46$ of $(n,5,6)$ | $191\bar\alpha+180\bar\beta\ge46$ | 3: $(42,16,237)$ |
   | $(n,6,7)$ | $181\bar\alpha+129\bar\beta\ge49$ of $(n,5,6)$ | $230\bar\alpha+129\bar\beta\ge49$ | 4: $(57,26,336)$ |
   | $(n,5,8)$ | $150\bar\alpha+313\bar\beta\ge57$ of $(n,4,7)$ | $207\bar\alpha+313\bar\beta\ge57$ | 3: $(112,27,555)$ |
   | all $k\ge4$, $t\ge0$ | universal MBR-adjacent facet of $(k-1,d-1)$ | its lift | 2 (already a boundary point via the $(k,d)$ MBR-adjacent facet; only the extra support direction is new) |

   In $(n,6,7)$, every Cascade mode $1,\dots,6$ is now a proven boundary point of
   $\mathcal R_{\rm exact}$ and of $\mathcal R_{\rm Shannon}$:
   - modes 1–2 lie on the MBR-adjacent facet;
   - modes 3–4 lie on the new lifted lines;
   - modes 5–6 lie on the cut-set lift of `2026-12-02-codex-open-network.md`.

   The same holds for every mode of $(n,5,7)$ and $(n,5,8)$:
   - modes 1–2 lie on the MBR-adjacent facet;
   - mode 3 lies on the new lifted line;
   - modes 4–5 lie on the cut-set segment.

   What remains open in these three systems is only whether the regions bulge below the
   open chords between consecutive modes. For $(n,6,7)$ these are the chords 2–3, 3–4 and
   4–5; for $(n,5,7)$ and $(n,5,8)$ they are 2–3 and 3–4.
5. **[proved for $4\le k\le16$, $0\le t\le16$; conjectural beyond]** *(Strictness.)* In
   that range, each lift in Claim 3 touches the Cascade polygon of $(k,d)$ at mode $\mu$
   only, except the lift of the last (cut-set) segment, which touches modes $k-1,k$.
   Equivalently, the Cascade polygon of $(k-1,d-1)$ is strictly convex at every mode
   there. This is an exact integer check of 1,768 (lift, system) pairs.
6. **[numerical]** *(Restricted LPs at $(8,5,7)$.)* These are the original-variable Shannon LPs, symmetrized under
   $S_8$ and built by `code/n56/build_hybrid.cpp` with arguments `8 5 E1 E2 E3 E4 E5 PREFIX U`.
   The table gives the minimum of each middle functional (targets 42 and 142).

   | caps $(E_1,\dots,E_5)$, $U$ | orbits | submod. rows | mono rows | $135\bar\alpha+230\bar\beta$ | $528\bar\alpha+547\bar\beta$ |
   |---|---:|---:|---:|---:|---:|
   | (6,6,6,–,–), 10 | 3,808 | 132,266 | 32,935 | 41.83760684 | 141.86432161 |
   | (7,7,7,–,–), 11 | 6,535 | 278,707 | 62,734 | 41.83760684 | 141.86432161 |
   | (6,6,6,6,–), 10 | 12,917 | 544,228 | 124,748 | 41.98137641 | 141.97169811 |
   | (6,6,6,6,6), 10 | 20,996 | 929,516 | 208,532 | 41.98211925 | 141.97294152 |

   The MBR-adjacent facet $20\bar\alpha+85\bar\beta\ge9$ is reached exactly already at the
   first setting, which sanity-checks the run. With at most three active repair targets the
   two values do not move when the edge caps increase. The mid34 value is
   $28231/199$, attained at $(40/199,13/199)$; this is exactly the vertex of the lift
   $123\bar\alpha+142\bar\beta\ge34$ and the cut-set $4\bar\alpha+3\bar\beta\ge1$. The mid23
   value is $14685/351$, attained at $(73/351,21/351)$. Allowing four active targets cuts
   both gaps by a factor of 5–9. A fifth active target at the same caps barely helps
   (gaps 0.0179 and 0.0271). These LP values are floating-point and are not certified.
   I extracted no exact dual. The setting (7,7,7,7) with $U=11$ (33,134 orbits, 1.8M rows)
   was stopped after about 10 CPU-minutes.

## Details

**Claim 1.** Pascal's rule $\binom{k+1}{m+1}=\binom km+\binom k{m+1}$ is applied termwise
after splitting off $m=0$. This gives the $\alpha$ recursion. Next,
$\beta_{k+1,\mu+1}=\sum_{j=0}^{\mu}t^{\mu-j}\binom kj=\alpha_{k,\mu}$, so the $\beta$
recursion is the $\alpha$ recursion one level down; the case $\mu=0$ is $1=1+0$. Finally,
$$F_{k+1,\mu+1}-\alpha_{k+1,\mu+1}
=k(\alpha_{k,\mu+1}+\alpha_{k,\mu})-\binom k{\mu+2}-\binom k{\mu+1}
=F_{k,\mu+1}+F_{k,\mu}.$$
The functional identity is the linear combination of the three. The Lean module
`lean/InfoTheory/PaperProofs/CascadeConditioning.lean` proves all four statements:
- `casA_succ`, `casB_succ` and `casF_sub_casA` for the three recursions;
- `lift_value` for the functional identity;
- `lift_tight` and `lift_nonneg_iff` for the tightness and positivity consequences.

It also evaluates every instance in Claim 4 exactly: `k5d7_mode3`, `k6d7_mode3`,
`k6d7_mode4`, `k5d8_mode3` and `source_facets`.

In coding terms, the identity says the following. Conditioning a mode-$\mu$ Cascade code
of $(k,d)$ on one node has the parameters of a space-sharing of modes $\mu-1$ and $\mu$ of
$(k-1,d-1)$. Storage and bandwidth stay the same, and the file shrinks by exactly one
node's content. I prove only the parameter identity, not a structural statement about the
code itself.

**Claim 2.** Fix $d+1$ of the $n$ nodes, and for each repair use the other $d$ nodes of
this set; the frozen predicate quantifies over every $d$-subset, so this is allowed. Pick
one of these nodes, $W_0$, and condition the polymatroid on it:
$h'(A)=h(A\cup\{W_0\})-h(W_0)$. This is a polymatroid. Now consider the remaining $d$
nodes as a $(d,k-1,d-1)$ system, with helper labels
$\mathrm{help}'(i,H',j)=\mathrm{help}(i,H'\cup\{0\},j)$. Each constraint carries over:
- **Functional.** It carries over unchanged.
- **Repair.** In $h$, $W_i$ is determined by the messages from $H'\cup\{0\}$, and the
  message from 0 is determined by $W_0$. Hence $h'$ satisfies exact repair from $H'$.
- **Reconstruction.** Any $k-1$ remaining nodes together with $W_0$ reach $h(\text{all})$.
  Hence they have $h'$-rank $h'(\text{all})=h(\text{all})-h(W_0)$.
- **Budgets.** Conditioning does not increase ranks, so the storage and bandwidth budgets
  are unchanged.

Average $h'$ over the symmetric group of the $d$ nodes. This preserves all constraints and
the full rank. The homogeneous inequality then gives
$$w_\alpha\bar\alpha+w_\beta\bar\beta\ \ge\ c\,(1-h(W_0))\ \ge\ c(1-\bar\alpha).$$
The degenerate case $h'(\text{all})=0$ is covered because both sides remain valid.

For $\mathcal R_{\rm exact}$, apply this to the entropy function of any code with uniform
file, normalized by $\log M$. This is the usual inclusion
$\mathcal R_{\rm exact}\subseteq\mathcal R_{\rm Shannon}$, and the closure in the frozen
definition passes to the limit $\varepsilon\to0$. The same argument appears, for the cut-set
facet, in `2026-12-02-codex-open-network.md` Claim 1, and the December 8 screen used it for
lifts. I record it only to fix the hypotheses.

**Claim 3.** By Claim 2 the lifted line is valid on both regions. Cascade mode $\mu$ of
$(n,k,d)$ is exactly achievable (Elyasi–Mohajer, for all $n>d$). By Claim 1 with
$\ell_{k-1}(\mu-1)=\ell_{k-1}(\mu)=0$, the lifted functional vanishes there. So the
minimum over the exact region is attained at mode $\mu$, and so is the minimum over the
Shannon region, which contains it. For the last statement, apply Claim 1 at every other
mode $\nu$: the lifted value is $\ell_{k-1}(\nu-1)+\ell_{k-1}(\nu)$, which is positive
unless $\{\nu-1,\nu\}\subseteq\{\mu-1,\mu\}$. At mode $\nu=1$ the term $\ell(0)=w_\alpha>0$
enters.

**Claim 4.** These are exact integer evaluations, in Lean and in `code/k5d7/lift_touch.py`.
For $(n,5,8)$ ($t=3$), mode 3 is $(\alpha,\beta,F)=(112,27,555)$, and
$207\cdot112+313\cdot27=31635=57\cdot555$.

**Claim 5.** Run `python3 lift_touch.py 16 16` in `code/k5d7/`. The script asserts that
every lifted functional is nonnegative at every Cascade mode and lists the modes where it
vanishes. A one-line parser confirms that the pattern above holds in all 1,768 cases.

**Claim 6.** Reproduce from the repository root:
```sh
clang++ -O3 -std=c++17 attempts/regenerating-codes-exact-repair/code/n56/build_hybrid.cpp -o /tmp/bh
/tmp/bh 8 5 6 6 6 6 -1 /tmp/e 10
PYTHONPATH=attempts/regenerating-codes-exact-repair/code/n56 \
  python3 attempts/regenerating-codes-exact-repair/code/k5d7/solve57.py /tmp/e mid23,mid34
```
The script `code/k5d7/solve57_lift.py PREFIX 1` adds the lifted row
$123\bar\alpha+142\bar\beta\ge34$ to the restricted LP. At caps (6,6,6), $U=10$ it changes
neither value. The restricted LP therefore already implies the lift there: the mid34
optimum lies on the lift line, with slack 0. SciPy 1.17 with HiGHS IPM was used, and the
runs took 14 s to 3 min each on a 16 GB laptop.

## Verification

- Lean: `lean/InfoTheory/PaperProofs/CascadeConditioning.lean` covers Claim 1, the
  arithmetic part of Claim 3 (`lift_tight`, `lift_nonneg_iff`) and the integer instances
  of Claim 4. On 2026-12-12 it passed `lake build InfoTheory.PaperProofs.CascadeConditioning`.
  It also passed `lake env leanchecker InfoTheory.PaperProofs.CascadeConditioning` (exit 0),
  and its final `run_cmd` guard confirms standard axioms only. The polymatroid-conditioning
  argument of Claim 2 is **not** formalized.
- Exact integer checks: `code/k5d7/cascade_facets.py` (facet lines through consecutive
  modes) and `code/k5d7/lift_touch.py` (Claim 5).
- Claim 2 is a pen-and-paper argument with the standard conditioning step; it is the
  argument of `2026-12-02-codex-open-network.md` Claim 1 written for a general source
  inequality.
- The new supporting lines in Claim 4 rest on the cited certificates. Those are
  machine-verified exact rational certificates, but their papers are unrefereed.

## Dead ends

- **Lifts do not give segment facets.** The lifts of the two facets adjacent to mode
  $\mu$ of $(k-1,d-1)$ pin modes $\mu$ and $\mu+1$ of $(k,d)$ with *different* normals.
  The chord between them therefore stays open. Two examples:
  - At $(8,6,7)$, the lifts at modes 3 and 4 together with all other recorded facets give
    only $262\bar\alpha+201\bar\beta\ge59.755$ in the middle direction. That is below the
    certified $59.9228$ of `2026-12-01-codex-eight-node-converse.md`.
  - More generally, no combination of single-node lifts can certify a chord. Claim 1
    shows that a chord of $(k,d)$ maps to a sum of three consecutive modes of $(k-1,d-1)$,
    and no line passes through all three.
- **Restricted LP at $(8,5,7)$.** See Claim 6. With up to three active targets the optimum plateaus, as the table shows.
  Unlike $(8,4,7)$, where raising the edge caps for two and three targets sufficed,
  $(8,5,7)$ needs four or more active targets, and the orbit count then grows quickly:
  33k orbits at caps 7. The next try should keep $E_4$ at 6–7 and add $E_5$ selectively, or
  use the codex-three point-and-violated-row search on the (6,6,6,6) primal point.

## References

- M. Elyasi and S. Mohajer, "Cascade codes for distributed storage systems," *IEEE Trans.
  Inf. Theory* 66(12):7490–7527, 2020; arXiv:1901.00911 (Theorem 1 parameters, as read in
  the December 8 attempt).
- Prior attempts in this directory, all read:
  - `2026-12-01-codex-eight-node-converse.md`
  - `2026-12-01-gemini-4-neon-n56-completion.md`
  - `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md` (summary)
  - `2026-12-02-codex-open-network.md`
  - `2026-12-03-codex-attack-regenerating.md` (summary, cap schedule)
  - `2026-12-03-codex-wave-regenerating.md`
  - `2026-12-05-gemini-4-neon-universal-mbr-adjacent-facet.md` (via the audit)
  - `2026-12-06-claude-opus-5-5-certificate-audit.md`
  - `2026-12-06-sol-lean-regen-mbr-facet-audit.md`
  - `2026-12-08-claude-opus-5-5-k4-d8-frontier.md`
  - `2026-12-11-codex-three.md`
- **Novelty check.**
  - The December 8 screen (`code/k4d8/screen_outer_bounds.py`, function `ineqs2`)
    already includes the lift $123\bar\alpha+142\bar\beta\ge34$ for $(5,7)$. It reports
    only that lifts are never tight on a *segment*; the pointwise tightness, the identity
    explaining it, and the boundary-point consequences are not stated in any prior
    attempt.
  - I searched the web for exact-repair outer bounds and Cascade-code optimality at
    $(k,d)=(5,7)$ and found nothing specific. Results came from arXiv 1606.04467 and
    1312.6079, among others.
  - The Pascal-type recursion is elementary, and the recursive structure of determinant
    and Cascade codes may make it implicit in Elyasi–Mohajer. I did not find it stated as
    a converse tool, and I did not read their full paper.
