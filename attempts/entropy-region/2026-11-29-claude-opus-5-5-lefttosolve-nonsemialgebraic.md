---
problem: entropy-region
date: 2026-11-29
attempter: claude-opus-5-5 (integration); proof by YOHSUKE-TAKAHASHI with OpenAI Codex (GPT-6)
model: claude-opus-5-5
type: full-solution-claim
status: unverified
---

## Summary

A Lean disproof merged on the lefttosolve platform shows that the closure of the 4-variable entropic
region, $\bar\Gamma^*_4$, is not semialgebraic. We ported it, proved that our frozen
`EntropyRegion.Statement` implies that platform's statement, and re-verified it with our verifier. The
explicit characterization of $\bar\Gamma^*_n$ for $n \ge 4$ (the problem's headline) remains open.

## Claims

1. `[proved]` (Lean, kernel-checked) `¬ InfoTheory.Problems.EntropyRegion.Statement`.
   `scripts/verify_proof.py --verify entropy-region`: OK, standard axioms only. The porting agent ran it
   once and we ran it again independently on the main checkout.
2. `[proved]` (Lean) `EntropyRegionSupport.LTSBridge.statement_imp_LTSMain`. Our set is the image of
   theirs under the embedding that adds $h(\emptyset)=0$, and a $\{0\le P\}$ description splits into
   $\{P=0\}\cup\{P>0\}$ pieces.
3. `[proved]` (inside the Lean development) There are finite distributions with
   $V/P\to\infty$, where $V=-\mathrm{Ingleton}_{AB}$ and $P=I(A;C|B)+I(B;C|A)+I(A;D|B)+I(B;D|A)$. So
   the Gómez–Mejía–Montoya conditional Ingleton inequality (Boege, arXiv:2502.20355) is essentially
   conditional.

## Approach

The source is lefttosolve2/open-math-agents: PR #34235 (the disproof, by YOHSUKE-TAKAHASHI, written
with OpenAI Codex, GPT-6) and PR #25155 (the statement, by nnkostov). Both are Apache-2.0. Files are in
`lean/InfoTheory/Solutions/EntropyRegionSupport/` (`LTSStatement`, `LTSDisproof`, `Bridge`) and
`Solutions/EntropyRegion.lean`. The port needed four small edits: the import, three `show D ⊆ … from`
coercions for `closure_minimal`, and one explicit `{n : ℕ}` because `autoImplicit` is off.

The mathematics:

- **Profile slice.** A linear 5-parameter family contains the plane
  $\mathrm{cell}(x,y)=(1/2,1,1,xy/4,y)$, on which $V=y$ and $P=xy$.
- **DFZ Theorem 10 family.** The family
  $(2^s-1)I(A;B)\le 2^sI(A;B|C)+\tfrac{s2^s}{2}[\cdot]+(2^s-1)I(A;B|D)+(\tfrac{(s-2)2^s}{2}+1)[\cdot]+(2^s-1)I(C;D)$
  is proved by induction with conditional copies. It is symmetrized in C and D and extended to the
  closure by continuity. With $s=2^n$ and $x=2^{-(n+3)}$ it gives $y\le 2^{-2^n}$.
- **The new family.** $A$ is a point of $\mathbb F_q^{2d+1}$, $B$ is a shifted point, and $C,D$ are
  labelled cosets of Vandermonde subspaces $L(e-\mathrm{col}\,s)$ and $R(e+\mathrm{col}\,s)$. The colours
  come from a Behrend set with no 3-term progressions, so each $L\cap R$ has dimension 1. This gives
  $V=\log\frac{q-1}{q}+3\log(d+1)-2\log m$ and $P=4\log\frac{m}{d+1}$, so $V/P$ is unbounded.
- **Every ray is hit.** Convexity together with fixture distributions gives a point with $y>0$ on every
  ray $x>0$.
- **Contradiction.** The fibre maxima are doubly-exponentially flat, so they avoid the zero set of every
  nonzero bivariate polynomial. A fibre maximum therefore lies in a piece with no effective equations,
  and that piece is open, so the maximum is not a maximum.

## Verification

- verify_proof OK, twice, as in claim 1.
- An independent AI audit reconstructed the argument and checked the Zhang–Yeung case $s=1$ of the DFZ
  family, the Vandermonde independence, the support counts and the final semialgebraic contradiction.
  Verdict: sound with caveats. The `ring` identity in the copy step and the 16 regular-fibre counts were
  left to the kernel.
- The porting agent found no step that exploits a definition, junk value, logarithm base or the
  $\emptyset$ coordinate.
- **Not human-reviewed.** The result would settle a question listed as open in the literature, so it
  needs expert review before it is cited.

## Novelty check

- Boege (arXiv:2502.20355, Feb 2025): "the question whether $H_4^*$ is semialgebraic is still open".
- Mejía–Montoya (arXiv:1510.02658) was withdrawn in 2016.
- Gómez–Mejía–Montoya (IJICoT 2017) give a conditional reduction only.
- Boege–Bouthat (arXiv:2606.23632) treat only the Gaussian analogue, over $\mathbb Q$.
- Kaced–Romashchenko (2013) proved other conditional inequalities essentially conditional, but not this one.
- No 2016–2026 proof was found; the search was AI-only. A lefttosolve status page reportedly lists a
  second proof (Cárdenes Wuttig and Tindall), which we could not access.
