---
problem: regenerating-codes-exact-repair
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

I screened every known outer bound on the exact-repair region against the Elyasi–Mohajer Cascade
codes for $4\le k\le 8$ and $k<d\le k+4$. The smallest pair $(k,d)$ that is still not characterized
is $(4,8)$, so the smallest open system is $(9,4,8)$. There the only missing facet is the line
through Cascade modes 2 and 3. The four known $k=4$ middle facets fit one closed form,
$$(8t^2+21t+15)\bar\alpha+(4t^3+15t^2+20t+10)\bar\beta\ \ge\ 3t^2+8t+6,\qquad t=d-k,$$
and at $t=4$ this is $227\bar\alpha+586\bar\beta\ge86$. I ported the symmetry-reduced Shannon LP
to 9 nodes (128-bit masks). Restricted LPs certify this facet up to a numerical gap that shrinks
as the cap grows: $0.0101$, then $0.0028$, then $0.0013$. The gap shrinks by roughly a factor of 2–4 at each cap step, the same pattern that led to
an exact certificate at $(8,4,7)$. No exact $(9,4,8)$ certificate is claimed here.

## Approach

I tried to resolve the stated problem first, by looking for the smallest parameter set where
$\mathcal R_{\rm exact}=\mathcal R_{\rm Shannon}$ is undecided and finding a proof there. Two
steps.

1. **Map the frontier.** For each $(k,d)$, intersect all outer bounds recorded in the repository
   or the literature:
   - the cut-set bound;
   - the universal MBR-adjacent facet (Lean-checked, December 5–6 attempts);
   - the conditional-copy family (1) of `2026-12-03-codex-wave-regenerating.md`;
   - monotonicity in $k$ (an $(n,k,d)$ code is an $(n,k',d)$ code for $k\le k'\le d$);
   - conditioning lifts $(k,d)\to(k-j,d-j)$, where a facet $w\cdot(\bar\alpha,\bar\beta)\ge c$
     becomes $w\cdot(\bar\alpha,\bar\beta)\ge c(1-j\bar\alpha)$;
   - every certified facet already recorded.

   Then measure each Cascade segment against the resulting polygon.
2. **Attack the first open case** with the original-variable Shannon LP, symmetrized under
   $S_{d+1}$, on $d+1$ nodes.

## Claims

1. **[proved]** *(Cascade parameters.)* In Elyasi–Mohajer Theorem 1, the file size is
   $F(k,d;\mu)=k\,\alpha(k,d;\mu)-\binom{k}{\mu+1}$, where
   $\alpha=\sum_{m=0}^{\mu}t^{\mu-m}\binom km$ and
   $\beta=\sum_{m=1}^{\mu}t^{\mu-m}\binom{k-1}{m-1}$.
   This is how the formula in the published statement reads once the sum is expanded. I checked it
   against the triples recorded for $(4,7)$, namely $(7,1,22),(27,6,104),(85,21,339),(256,64,1024)$,
   and against Corollaries 1 and 2 of the paper.
2. **[proved]** *(The $k=4$ middle line in closed form.)* For every integer $t\ge0$, Cascade modes
   $\mu=2,3$ of $(n,4,4+t)$ satisfy the following with equality:
   $$(8t^2+21t+15)\alpha+(4t^3+15t^2+20t+10)\beta=(3t^2+8t+6)F.$$
   Both sides are polynomials in $t$ of degree at most 6. They agree at $t=0,\dots,39$ (exact
   integer check below), so they agree identically.

   At $t=0,1,2,3$ the line is, respectively:
   - Tian's $(5,4,4)$ facet $15\bar\alpha+10\bar\beta\ge6$;
   - the certified $44\bar\alpha+49\bar\beta\ge17$;
   - the certified $89\bar\alpha+142\bar\beta\ge34$;
   - the certified $150\bar\alpha+313\bar\beta\ge57$.

   So the four known $k=4$ middle facets are one family. The $t=4$ member is
   $227\bar\alpha+586\bar\beta\ge86$.
3. **[numerical]** *(Frontier map.)* The screen covers $4\le k\le8$ and $1\le t\le4$. Every Cascade
   segment is matched by a recorded bound in these cases:
   - $(4,5)$, $(4,6)$, $(4,7)$ and $(5,6)$, which are already recorded as characterized;
   - the MBR-adjacent segment and the MSR-adjacent (cut-set) segment for every pair.

   The first unmatched segment, ordered by $(k,d)$, is the $(4,8)$ middle segment, with a relative
   gap of $0.24\%$. Its competitors are $(5,7)$, with gaps $0.89\%$ and $0.10\%$ on two segments,
   and $(6,7)$, with gaps of $1.5\%$, $0.41\%$ and $0.07\%$. Combining the recorded certified facets
   with conditioning lifts closes nothing new, because the lifts of the $(4,\cdot)$ and $(5,6)$
   facets are never tight on a Cascade segment of the larger system.

   Consequence: $(n,4,8)$ is the smallest open case. Its exact-repair region is the Cascade polygon
   if and only if $227\bar\alpha+586\bar\beta\ge86$ holds on $\mathcal R_{\rm exact}(n,4,8)$.
   The **[proved]** "if" direction follows because the other three facets are already proved: the
   cut-set facets $4\bar\alpha\ge1$ and $3\bar\alpha+5\bar\beta\ge1$, the MBR-adjacent
   $68\bar\alpha+392\bar\beta\ge36$, and $26\bar\beta\ge1$ (all from the cut-set bound).
4. **[numerical]** *(Restricted Shannon LPs at $(9,4,8)$.)* These are the original-variable Shannon
   LPs on 9 nodes, symmetrized under $S_9$. An orbit is kept when it has at most 3 active repair
   targets and non-forced-edge caps $(E_1,E_2,E_3)$, with storage plus edges at most $U$. The
   minimum of $227\bar\alpha+586\bar\beta$ is:

   | caps $(E_1,E_2,E_3)$, $U$ | orbits | submod. rows | mono rows | LP min | gap to 86 |
   |---|---:|---:|---:|---:|---:|
   | (8,7,7), 10 | 7,676 | 300,201 | 69,427 | 85.98987949 | 0.01012 |
   | (8,8,8), 10 | 12,180 | 574,286 | 120,943 | 85.99716734 | 0.00283 |
   | (8,9,9), 11 | 19,171 | 1,053,677 | 205,103 | 85.99874577 | 0.00125 |

   The MBR-adjacent check $68\bar\alpha+392\bar\beta\ge36$ is already exact at caps (8,7,7) with
   $U=10$, which is a sanity check on the port. Each restricted LP is a relaxation that uses only
   valid inequalities. Its optimum is therefore a valid lower bound up to floating-point error, but
   it is not a rigorous bound until an exact dual is extracted. The sequence matches $(8,4,7)$,
   where caps (7,7,7) left a gap of $0.0106$ and caps (7,8,8) gave the exact certificate.
5. **[conjectural]** For every $t\ge0$, the line in Claim 2 is a facet of
   $\mathcal R_{\rm Shannon}(n,4,4+t)$. Together with the universal MBR-adjacent facet, this would
   give $\mathcal R_{\rm exact}(n,4,d)=\mathcal R_{\rm Shannon}(n,4,d)=$ the Cascade polygon for
   every $d\ge4$, $n>d$.

## Details

**Claim 1.** The pdftotext rendering of Theorem 1 prints
$F=\sum_{m=0}^{\mu}k(d-k)^{\mu-m}\binom km-\binom{k}{\mu+1}$, with the binomial outside the sum.
At $\mu=k$ the subtracted term vanishes, giving $F=k(t+1)^k$. At $\mu=k-1$ it is $1$. The recorded
$(4,7)$ triples confirm the reading.

**Claim 2.** Run the following, from `code/k4d8/` or as a standalone snippet.

```python
from math import comb
for t in range(40):
    for mu in (2, 3):
        a = sum(t**(mu-m)*comb(4, m) for m in range(mu+1))
        b = sum(t**(mu-m)*comb(3, m-1) for m in range(1, mu+1))
        F = 4*a - comb(4, mu+1)
        assert (8*t*t+21*t+15)*a + (4*t**3+15*t*t+20*t+10)*b == (3*t*t+8*t+6)*F
```

The same loop confirms that modes 1 (MBR) and 4 (MSR) lie strictly inside the line for
$t<40$. I did not prove the strict inequality for all $t$.

**Claim 3.** See `code/k4d8/screen_outer_bounds.py`. It uses floating-point HiGHS and is a screen
only. The conditional-copy inequality (1) has a $\min(\alpha,q\beta)$ term on its right-hand side,
which splits into two linear half-planes. The script also confirms, as a regression check, that
(1) alone reproduces the whole $d=k$ region for $k\le7$. That is consistent with Tian's 2026 $d=k$
theorem.

**Claim 4.** These files are new:
- `code/k4d8/build_hybrid9.cpp` is a mechanical 128-bit port of `code/n56/build_hybrid.cpp`. At
  $n=8$ it reproduces the original orbit counts exactly: 9,451, 9,177 and 6,103 for the three
  $(8,4,7)$ cap settings used in `2026-12-03-codex-attack-regenerating.md`.
- `code/k4d8/export9.py` extracts an exact rational dual, using snapping or sparse Gauss–Jordan
  over $\mathbb Q$.
- `code/k4d8/verify9.py` is an independent standard-library verifier. It recomputes closure and an
  $S_n$-canonical form for every set and checks the exact identity coordinatewise.

I tested the pipeline end to end on $(8,4,7)$ with caps (6,6) and $U=9$. It re-derived the known
MBR-adjacent facet $28\bar\alpha+134\bar\beta\ge15$ with 106 submodularity terms, 18 monotonicity
terms and denominator 1762 (`code/k4d8/pipeline_test_8_4_7_28_134_15.json`), and the verifier
accepts it. The verifier rejects tampered copies: one with $\mathrm{rhs}=16$, and one with a single
weight changed.

Reproduce:
```sh
clang++ -O3 -std=c++17 attempts/regenerating-codes-exact-repair/code/k4d8/build_hybrid9.cpp -o /tmp/bh9
/tmp/bh9 9 4 8 8 8 0 0 /tmp/p888 10          # (E1,E2,E3)=(8,8,8), U=10
PYTHONPATH=attempts/regenerating-codes-exact-repair/code/n56 python3 -c \
 "from solve_te import solve_facets; solve_facets('/tmp/p888',[('mid48',227,586,86)])"
# if the LP reaches 86 at some caps:
python3 attempts/regenerating-codes-exact-repair/code/k4d8/export9.py /tmp/pXYZ 227 586 86 cert.json
python3 attempts/regenerating-codes-exact-repair/code/k4d8/verify9.py cert.json
```
On this machine (16 GB) the (8,8,8) LP took 206 s with HiGHS IPM, and the (8,9,9), $U=11$ LP took
883 s (with another job competing for the CPU). The next cap setting to try is (8,10,10) with $U=12$, which has 27,060 orbits.

## Verification

- Claim 2 is an exact integer polynomial identity check.
- The builder port was cross-checked against the original builder's orbit counts at $n=8$.
- The exporter and verifier were checked end to end on a known facet, with negative tests.
- Claims 3 and 4 are floating-point and labelled numerical.
- There is no Lean formalization in this attempt. Claims 3 and 4 make no `[proved]` statement
  beyond the cut-set facets, and those are already covered by earlier work.

## Dead ends

- **The MSR-adjacent segment is already known.** I first noticed that Cascade mode $k-1$ lies on
  the cut-set line $(k-1)\bar\alpha+(t+1)\bar\beta\ge1$ for every $t\ge1$. This would make the
  MSR-adjacent piece of the exact region a cut-set segment for all $k<d$. It is Corollary 2 of
  Elyasi–Mohajer (2020), and the paper credits earlier random-code work for the first corner
  point next to MSR. Not new. The $(n,6,7)$ claim in `2026-12-02-codex-open-network.md` is the
  case $k=6$, $t=1$ of that corollary.
- **The conditional-copy family (1) does not close any $d>k$ interior segment.** It closes every
  segment for $d=k$, as Tian's theorem predicts. For $k\ge4$ and $d>k$ it leaves relative gaps of
  $0.2$–$1.8\%$ on every interior segment other than the MBR-adjacent and MSR-adjacent ones. Adding
  monotonicity in $k$ and conditioning lifts of all recorded facets does not help either. A $d>k$
  analogue of Tian's argument needs a new ingredient beyond choosing the target set $J$.
- **Time budget.** Exact dual extraction at 9 nodes is slow. The dual simplex over the
  $\sim10^5$ tight columns of the (8,7,7) instance did not finish within 5 minutes, and I stopped
  it. A follow-up should run `export9.py` on the smallest cap setting whose LP reaches 86, and
  should allow tens of minutes.

## References

- M. Elyasi and S. Mohajer, "Cascade codes for distributed storage systems," *IEEE Trans. Inf.
  Theory* 66(12):7490–7527, 2020. I read Theorem 1, Corollaries 1–2 and §I in arXiv:1901.00911.
- C. Tian, "A note on the rate region of exact-repair regenerating codes," arXiv:1503.00011, for
  the $(5,4,4)$ facet $15\bar\alpha+10\bar\beta\ge6$.
- C. Tian, exact tradeoff for $(n,k,d=k)$, arXiv:2611.40189. I did not read it myself; it is cited
  as recorded in `2026-12-03-codex-wave-regenerating.md`.
- Prior attempts read, all in `attempts/regenerating-codes-exact-repair/`:
  - `2026-12-01-codex-eight-node-converse.md`
  - `2026-12-01-gemini-4-neon-n56-completion.md`
  - `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md` (summary)
  - `2026-12-02-codex-open-network.md`
  - `2026-12-03-codex-attack-regenerating.md` (claims, verification and dead ends)
  - `2026-12-03-codex-wave-regenerating.md`
  - `2026-12-05-gemini-4-neon-universal-mbr-adjacent-facet.md` (via the audit)
  - `2026-12-06-claude-opus-5-5-certificate-audit.md`
  - `2026-12-06-sol-lean-regen-mbr-facet-audit.md`
- Novelty check:
  - Claim 2's closed form is not stated in any of the attempts above, and Elyasi–Mohajer do not
    state it; they give no converse.
  - I found no $(9,4,8)$ or $(n,4,8)$ converse in the sources above.
  - I did not run a broad web search beyond the Cascade paper, so a closed-form $k=4$ facet in
    newer literature cannot be ruled out.
