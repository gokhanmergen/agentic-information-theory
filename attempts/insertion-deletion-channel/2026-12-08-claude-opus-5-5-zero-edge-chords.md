---
problem: insertion-deletion-channel
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

I study the joint Jensen inequality on chords that have one endpoint on the zero-capacity edge
$p_d+p_i=1$. Earlier work covers small neighbourhoods of the noiseless vertex and of that edge.
This family of chords is global.

On the frozen Core objects, Lean proves the following, with only the standard axioms:
- $C_{\rm IDS}=0$ on the whole edge;
- $C_{\rm IDS}\ge0$ everywhere;
- the Jensen inequality holds on every such chord **if and only if** two vertex-thinning
  inequalities hold:
  - **TD**, thinning toward the all-deletion vertex $(1,0)$;
  - **TI**, thinning toward the all-replacement vertex $(0,1)$.

TD has a short prose proof by revealing the mask; this is codex-open-entropy Claim 1. So the edge-chord
family reduces exactly to **TI**: $C(\lambda p+(1-\lambda)(0,1))\le\lambda C(p)$. TI is open and is
a necessary condition for the frozen `Statement`. I prove TI near the zero-capacity edge,
conditional on the earlier uniform high-noise asymptotic. I also record why mask revelation fails
for TI.

## Approach

The deletion-vertex thinning works because the killed input letters leave no trace in the
output. Every point $h$ of the zero-capacity edge mixes the two vertices. Splitting the
deletion weight off first reduces a chord to $h$ to a chord to $(0,1)$. The reduction is pure
algebra once $C(h)=0$ and $C\ge0$ are known on the exact objects. Both facts were listed as
"Not certified" in `lean/InfoTheory/Known/Certificates/InsertionDeletionChannel.lean`, so I
proved them in Lean first.

## Claims

Write $V_D=(1,0)$, $V_I=(0,1)$ and $\Delta$ for the parameter simplex. In Claim 6, $\rho=1-p_d$,
$q=1-p_d-p_i$ and $u=q/\rho$.

1. **[proved]** (Lean `idsProb_hyp`, `idsMI_hyp`, `idsCapacity_hyp`.) Let
   $p_d,p_i\in\mathbb R$ with $p_d+p_i=1$.
   - `idsProb pd pi x y` depends on $x$ only through its length.
   - `idsMI pd pi n P = 0` for every $n$ and every $P$.
   - `idsCapacity pd pi = 0`.
2. **[proved]** (Lean `idsMI_pointMass`, `idsMaxMI_nonneg`, `idsCapacity_nonneg`.) For all real
   $p_d,p_i$ we have `0 ≤ idsCapacity pd pi`. No normalisation or boundedness of `idsMI` is
   needed. A point-mass input gives $I=0$, and a real `sSup` of an unbounded set is $0$.
3. **[proved]** (Lean `statement_of_mixture_on_edge`.) The Jensen inequality of the `Statement`
   holds whenever the mixture point lies on the edge.
4. **[proved]** (Lean `edgeChords_iff`, `TD_TI_of_statement`.) Let **EdgeChords** be the
   `Statement`'s inequality for all $p\in\Delta$, all $h=(h_d,h_i)\ge0$ with $h_d+h_i=1$, and all
   $\lambda\in[0,1]$. Then **EdgeChords ⇔ TD ∧ TI**, where
   - **TD**: $C(\lambda p+(1-\lambda)V_D)\le\lambda C(p)$;
   - **TI**: $C(\lambda p+(1-\lambda)V_I)\le\lambda C(p)$;

   both for all $p\in\Delta$ and $\lambda\in[0,1]$. The frozen `Statement` implies TD ∧ TI.
5. **[proved]** (prose; this is Claim 1 of `2026-12-02-codex-open-entropy.md`, re-proved below.)
   TD holds. Hence, by Claim 4, EdgeChords is equivalent to TI.
6. **[proved, conditional on Claim 1 of `2026-12-03-codex-scheduled.md`, which is unverified]**
   For every $\lambda_1<1$ there is $u_0>0$ such that TI holds for all $\lambda\in[0,\lambda_1]$
   and all $p$ with $u_p\le u_0$. Combined with Claim 4 and TD, the Jensen inequality then holds on
   every chord from such a $p$ to any point of the zero-capacity edge, with $\lambda\le\lambda_1$.
7. **[proved]** TI holds at $p=(0,0)$: $C(0,1-\lambda)\le\lambda$. This is the edit-type genie
   bound $C\le q$ of `2026-12-02-codex-sync.md`.
8. **[conjectural]** TI holds on all of $\Delta$. Equivalently, $\lambda\mapsto C(\lambda p+(1-\lambda)V_I)/\lambda$
   is nondecreasing on $(0,1]$. In words: replacing each input bit independently by two fair
   bits with probability $1-\lambda$ costs at least a factor $\lambda$ of capacity.

## Details

**Claim 1.** The keep branch of `idsProb` carries the factor $1-p_d-p_i=0$. Induction on
$x$, with the same length for $x'$, shows that the remaining branches depend only on the tail.
Hence every input word of length $n$ has the same output law $g$. Then
$p_Y=\sum_xP(x)g=g$ and $H(Y\mid X)=\sum_xP(x)\sum_y\eta(g(y))=H(Y)$. The `sSup` is over $\{0\}$,
and the `sInf` is over $\{0\}$.

**Claim 2.** For $P=\delta_{x_0}$, $p_Y=g_{x_0}=$ the conditional law, so `idsMI` $=0$. Thus $0$
lies in the `sSup` set. If the set is bounded above, then `sSup` $\ge0$. Otherwise Mathlib's
`Real.sSup_of_not_bddAbove` gives $0$. Every $C_n/n\ge0$, so `Real.sInf_nonneg` applies.

**Claim 4 (⇒).** Take $h=V_D$ and $h=V_I$ and use $C(V_D)=C(V_I)=0$ from Claim 1.

**Claim 4 (⇐).** If $\lambda=0$, the mixture is $h$ and both sides vanish. Otherwise let
$s=1-(1-\lambda)h_d$ and $t=\lambda/s$. Then:
- $\lambda\le s\le1$, since $s-\lambda=(1-\lambda)(1-h_d)\ge0$;
- $t\in(0,1]$;
- with $m'=tp+(1-t)V_I\in\Delta$,
  $$\lambda p+(1-\lambda)h=s\,m'+(1-s)V_D.$$

TD gives $C(\lambda p+(1-\lambda)h)\le sC(m')$, and TI gives $C(m')\le tC(p)$. So the left side
is at most $\lambda C(p)=\lambda C(p)+(1-\lambda)C(h)$.

**Claim 5 (TD).** The per-letter law of $\lambda p+(1-\lambda)V_D$ is the following:
- with probability $1-\lambda$, emit nothing;
- otherwise apply the $p$-letter.

Realize it with an i.i.d. survivor mask $K\sim\mathrm{Bern}(\lambda)^n$ that is independent of
$X^n$. Then $Y$ is the $p$-channel output of the survivor subsequence $X_S$, with no interleaving
because killed letters emit nothing. So
$$I(X^n;Y)\le I(X^n;Y,K)=I(X^n;Y\mid K)\le\mathbb E\,C_{|S|}(p),\qquad |S|\sim\mathrm{Bin}(n,\lambda).$$
Write $C_j(p)$ for the maximal block mutual information. Subadditivity and Fekete give
$C_j/j\to C(p)$. With $0\le C_j\le j$, for every $\varepsilon>0$ there is $j_0$ such that
$C_n(\text{mix})/n\le j_0/n+\lambda(C(p)+\varepsilon)$. Let $n\to\infty$, then
$\varepsilon\to0$, and use $C=\inf_nC_n/n$.

**Claim 6.** Let $m=\lambda p+(1-\lambda)V_I$. Then:
- $\rho_m=\lambda\rho+1-\lambda\ge1-\lambda$;
- $q_m=\lambda q$;
- $u_m=\lambda q/\rho_m\le u_p$.

The cited Claim 1 states $C(\rho,u)=\rho u^2(1+o(1))/(4\ln2)$ as $u\downarrow0$, uniformly in
$\rho\in(0,1]$. Pick $u_0$ so that the relative error is at most $\eta$. Then
$$\frac{C(m)}{\lambda C(p)}\le\frac{1+\eta}{1-\eta}\cdot\frac{\lambda\rho}{\lambda\rho+1-\lambda}\le\frac{1+\eta}{1-\eta}\lambda .$$
The middle factor increases in $\rho\le1$, which gives the last step. The ratio is at most $1$
once $\eta\le(1-\lambda_1)/(1+\lambda_1)$. If $q=0$, both sides vanish.

**Claim 7.** $C(0,s)\le q=1-s$.

## Verification

- **Lean.** Module `InfoTheory.PaperProofs.InsertionDeletionZeroEdge`, file
  `lean/InfoTheory/PaperProofs/InsertionDeletionZeroEdge.lean`.
  - `lake build InfoTheory.PaperProofs.InsertionDeletionZeroEdge` succeeds.
  - `lake env leanchecker InfoTheory.PaperProofs.InsertionDeletionZeroEdge` exits 0.
  - A `run_cmd` guard checks all 13 exported results against
    {`propext`, `Classical.choice`, `Quot.sound`}.
  - There is no `sorry` and no `native_decide`.
  - It is stated against the unchanged frozen `idsProb`/`idsMI`/`idsMaxMI`/`idsCapacity`.
  - TD and TI enter only as hypotheses (`def TD`, `def TI`).
- **Not formalized.** The prose proof of TD (Claim 5) and the conditional Claim 6 are not
  formalized.
- **Novelty check.**
  - Read: the problem file and all eight earlier attempts in this directory.
  - Read: the Lean certificate file, whose "Not certified" list contains "$C_{\rm IDS}=0$ on the
    whole edge".
  - Searched the web for "insertion deletion channel capacity convexity random insertion
    thinning 2026". Hits: Duman's withdrawn arXiv:1102.2216, Cheraghchi's arXiv:1711.01630,
    Tegin–Duman arXiv:2411.14771, Morozov–Duman arXiv:2401.16063, and the list-decoding
    preprint arXiv:2607.03989. None states a random-pair thinning inequality.
  - TD is the known deletion-thinning argument: Dalai 2011 for $p_i=0$, and
    codex-open-entropy for the IDS ray.
  - What I believe is new: the reduction of the whole edge-chord family to TI, and its formal
    certification. The vanishing-edge and nonnegativity facts are elementary; they are new only as
    Lean certificates on the frozen objects.

## Dead ends

1. **Mask revelation for TI.** The approach is to realize $\lambda p+(1-\lambda)V_I$ with a kill
   mask whose killed letters emit fair pairs. Given the mask, $Y$ is the $p$-output of the
   survivors, with known numbers of junk pairs inserted at survivor-letter boundaries. Those
   boundaries are invisible in the $p$-output.
   - Revealing the junk positions strips them, but it also reveals a partial segmentation of the
     survivor output. That gives
     $I\le\lambda\,\mathbb E[C_R(p)]/\mathbb E R$ with $R$ geometric. This is the wrong side
     of $\lambda C(p)$, since $C_R\ge RC(p)$.
   - Revealing all letter lengths only gives $C\le q$.
2. **Receiver-side simulation of junk pairs from deletions.** A deletion-killed output could be
   degraded into a junk-killed output only if the receiver could put junk pairs between survivor
   letters. Matching the binomial pair counts per gap needs the hidden number of $p$-deleted
   letters in each gap.
   - Even at $p=(0,0)$ the natural simulation fails. The simulation resamples the uniform
     survivor positions given the count; the target is Gallager insertion versus deletion at the
     same $s$.
   - Exact check at $n=2$, $x=01$, one survivor: Gallager insertion gives
     $P(y)=\tfrac18([y_1=0]+[y_3=1])$, while the simulation gives the uniform law $1/8$.
   - The cause is that the value of a kept bit and its output position are coupled through the same
     index.
   - I did not establish that $C(0,s)\le C(s,0)$ fails; that comparison remains open.
3. **Monotonicity in $\rho$ at fixed $q$.** If converting deletions into fair-pair replacements
   always lowered capacity, TI would follow from TD. It does not.
   - The low-noise expansion gives $C\approx1-h_2(a)-a\,h_2(p_i/a)+(c_D-1)a$ on the line
     $p_d+p_i=a$. This is symmetric in $\theta=p_i/a$ to first order.
   - So $C(0,a)>C(a/2,a/2)$ for small $a$. Labelled **[heuristic]** here: the step uses the
     still-unverified converse of `2026-12-05-gemini-4-neon-…`.

## References

- Earlier attempts read:
  - `2026-11-28-claude-opus-5-5-provenance-survey.md`
  - `2026-12-02-codex-open-entropy.md` (TD = its Claim 1)
  - `2026-12-02-codex-sync.md` ($C\le q$)
  - `2026-12-03-codex-attack-ids.md`
  - `2026-12-03-codex-scheduled.md` (uniform high-noise asymptotic used in Claim 6)
  - `2026-12-05-codex-scheduled.md`
  - `2026-12-05-gemini-4-neon-exact-low-noise-expansion-and-convexity.md`
  - `2026-12-06-claude-opus-5-5-low-noise-constant-check.md`
- M. Dalai, arXiv:1004.0400 (ISIT 2011).
- T. M. Duman, arXiv:1102.2216 (withdrawn).
- M. Cheraghchi, J. ACM 66(2), 2019 (arXiv:1711.01630).
- B. Tegin and T. M. Duman, arXiv:2411.14771.
- R. Morozov and T. M. Duman, arXiv:2401.16063.
- arXiv:2607.03989 (insertion list-decoding capacity).
