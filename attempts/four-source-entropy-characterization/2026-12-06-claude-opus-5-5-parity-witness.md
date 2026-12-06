---
problem: four-source-entropy-characterization
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: numerical-evidence
status: unverified
---

## Summary

A **two-letter deterministic map**, the parity $f(X_1,X_2)=X_1\oplus X_2$, gives a point
$h(2,f)\in\mathcal E_0(P)$ outside the single-auxiliary region
$\mathcal S_1(P)=\mathrm{conv}\{(H(X|U),H(Y_j|U))_j:\ U-X-Y\}$ by a certified margin. The
instance is an explicit rational 4-source: uniform binary $X$, three binary channels, integer
weights $w=(-1,3,2,2)$.

- At this instance, $w\cdot h(2,\oplus)=6.11966$ while $s_{\mathcal S_1}(w)\le5.73136$,
  a gap of at least 0.388 bit per letter.
- In random tests, tensorization of the single-letter support function fails in 21 of 400
  random instances. It never fails in a 60-instance two-component (Ahlswede–Körner) control.

That the single-auxiliary region is not the four-source region is the expected situation;
the problem file already says so. What this attempt adds is a **finite, explicit,
deterministic witness** with an interval-certified gap. It also observes that the failing
directions have $w_0<0$ and some $w_j>0$, consistent with Csiszár–Körner's single-letter
solution for $w\le0$.

## Approach

The support function of $\mathcal S_1(P)$ in direction $w$ is the upper concave envelope, at
$P_X$, of
$$\varphi(Q)=w_0H(Q)+\sum_jw_jH(QW_j).$$
For the $n$-letter product source, $\frac1n\,\mathrm{env}[\varphi_n](P_X^{\otimes n})$ is a
lower bound on $s_P(w)$. I compared $n=1$ with $n=2$ by an LP over a simplex grid, then
certified the best instance exactly.

## Claims

1. **[proved]** For any 4-source with binary $X$, the parity map $f(X^2)=X_1\oplus X_2$ is a
   deterministic function, so $h(2,f)\in\mathcal E_0(P)$. Its coordinates are the exact
   finite sums computed in `code/parity_witness.py`.
2. **[proved, floating-point interval certificate]** Take $P_X=(1/2,1/2)$ and channels with
   $(W_j(0|0),W_j(0|1))=(0.1,0.6),(0.6,0.3),(0.6,0.2)$, and $w=(-1,3,2,2)$.
   - $w\cdot h(2,\oplus)=6.119655$.
   - The affine function $\ell(q)=c+sq$ with $s=-0.780$ majorizes $\varphi$ on $[0,1]$ up to
     an excess of at most $7.7\times10^{-6}$. This is checked on 200,000 intervals using
     exact monotonicity bounds for the binary entropy: the minimum for the negative weight,
     and the maximum, attained at $1/2$ if it lies inside, for the positive weights.
   - Hence $s_{\mathcal S_1}(w)\le5.731356$, and $s_P(w)\ge s_{\mathcal S_1}(w)+0.388$.
   - The only non-exact ingredient is double-precision evaluation, which is negligible
     against the margin.
3. **[numerical]** (`code/tensorize.py`, log `tensorize_0_400.log`.) For random binary
   4-sources with random Gaussian weights, the two-letter envelope exceeds the one-letter
   one by more than $2\times10^{-3}$ in 21/400 instances. The largest excess is 0.174.
   - In every inspected case the optimal two-letter decomposition is the parity split.
   - With one channel only (2-sources, 60 instances), no excess appears, as the
     Ahlswede–Körner theorem requires.
   - A rational search finds 80 violating instances among 4000 random rational instances.
     That count includes 3-component sources; those are consistent with the known need for
     *two* auxiliaries at $k=3$ (Körner–Marton).
4. **[conjectural]** The excess $s_n-s_1$ keeps growing with $n$ for such instances, with
   linear codes beyond parity, such as syndromes of longer codes, as optimizers. This would
   make the region's support function a genuinely multi-letter limit in these directions.
   Untested beyond $n=2$.

## Details

Run `python3 code/parity_witness.py` (seconds) and `python3 code/tensorize.py 0 400`
(minutes). The 2-letter LP grid has resolution $1/36$ on the 3-simplex, augmented by product
points; it can only *under*-estimate $s_2$.

## Verification

Claim 2 is self-checked and reproducible. Claim 3 is numerical. No independent reviewer.

## Dead ends

- **Single-auxiliary characterization** for signed weights: refuted by the explicit
  witness.

## References

- I. Csiszár, J. Körner, *Information Theory*, 1981, Ch. 3 §3, Problems 16–20.
- J. Körner, K. Marton, "Images of a set via two channels and their role in multi-user
  communication," IEEE Trans. IT 23(6), 1977.
- R. Ahlswede, J. Körner, "Source coding with side information and a converse for degraded
  broadcast channels," IEEE Trans. IT 21(6), 1975.
- Prior attempts: `2026-12-02-codex-open-entropy.md` (erasure polytope),
  `2026-12-03-codex-attack-four-source.md` (refinement and continuity reduction) and
  `2026-12-03-codex-next-entropy.md` (less-noisy single-letterization).
- Novelty: I found no explicit parity witness in the cited works or prior attempts. The
  qualitative failure is known; no literature search beyond these was made.
