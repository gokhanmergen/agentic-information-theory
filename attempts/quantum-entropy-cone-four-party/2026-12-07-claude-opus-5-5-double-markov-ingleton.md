---
problem: quantum-entropy-cone-four-party
date: 2026-12-07
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This attempt does not settle the problem. It sharpens the Linden–Winter route with three
points from the literature that the catalog and the earlier attempts do not record:

- **A stronger constrained inequality is already known.** The quantum double-Markov
  conditions $I(A{:}C|B)=I(B{:}C|A)=0$ alone imply the Ingleton inequality
  $\mathrm{Ing}(A,B;C,D)\ge0$. Equivalently, $I(C{:}AB)\le I(C{:}D)+I(A{:}B|D)$. This is
  Majenz, PhD thesis (Copenhagen 2017; arXiv:1810.10436), Theorem 2.9. It contains
  Linden–Winter's Theorem 1 as the case $I(A{:}B|D)=0$.
- **Its classical counterpart holds on the closure.** Majenz's inequality is, after
  relabelling, Kaced–Romashchenko's conditional inequality (I4′). Classically (I4′) is a
  limit of Matúš's unconditional family, so it holds for almost-entropic points.
- **Linden–Winter's robustness conjecture is false.** A 2013 binary distribution of
  Kaced–Romashchenko refutes LW Conjecture 6 (repeated as Majenz's Conjecture 2.8) for
  every choice of constants. After relabelling it has $I(A{:}B|D)=0$ exactly.

Exact checks add the following facts. Both rays take the value exactly $-2$ on **every**
member of the relabelled Matúš family. Every party of each ray has negative conditional
entropy given the rest. So the rays lie outside the closure of every state class that has
nonnegative conditional entropy across some bipartition. The classes treated in the
2026-12-05 attempt are such classes.

## Approach

I first tried to resolve the problem by extending the LW constrained inequality to the
closure. If it held on $\overline{\Sigma^*_4}$, rays I and II would be excluded at once and
`Statement` would follow. Two classical routes were checked:

- Kaced–Romashchenko build almost-entropic counterexamples to essentially conditional
  inequalities from Slepian–Wolf hashes.
- Matúš's limit argument proves that some conditional inequalities hold on the closure.

Reading the primary sources showed that the LW inequality falls on the "holds on the
closure" side classically, through Matúš. This both redirects the obstruction and explains
it, as recorded below.

## Claims

Notation: $\mathrm{Ing}(A,B;C,D)=I(A{:}B|C)+I(A{:}B|D)+I(C{:}D)-I(A{:}B)$, with
$\mathrm{DM}:=I(A{:}C|B)+I(B{:}C|A)$.

1. **[proved]** *(Exact identity, every set function.)*
   $$I(C{:}D)-I(C{:}AB)=\mathrm{Ing}(A,B;C,D)-I(A{:}B|D)-I(A{:}C|B)-I(B{:}C|A).$$
   Hence the LW conclusion under its three constraints is exactly Ingleton under those
   constraints. The LW conjecture is likewise a statement about
   $\mathrm{Ing}+\kappa'\cdot(\text{constraints})$. Checked as an identity of linear forms
   (`code/check_double_markov_ingleton.py`, item 1) and in Lean by `ring`
   (`code/MatusRays.lean`, `lw_deficit_identity`).

2. **[proved — Majenz 2017, Thm 2.9; literature update]** Every finite-dimensional
   four-party state with $I(A{:}C|B)=I(B{:}C|A)=0$ satisfies $\mathrm{Ing}(A,B;C,D)\ge0$.
   Majenz states it as $I(C{:}AB)\le I(C{:}D)+I(A{:}B|D)$, which is equivalent by Claim 1
   and the constraints.
   - *Proof sketch.* Use the Hayden–Jozsa–Petz–Winter double-Markov structure
     $\rho_{ABC}=\bigoplus_k p_k\sigma^k_{AB}\otimes\sigma^k_C$, with $k$ readable from $A$
     and from $B$. Copy $k$ into classical registers. Then
     $I(C{:}AB)=I(C{:}K)\le I(C{:}D)+H(K|D)\le I(C{:}D)+I(A{:}B|D)$.
   - *My check.* I re-derived the same bound in Ingleton form: (a)
     $I(A{:}B)=H(K)+I(A{:}B|K)$; (b) $I(A{:}B|C)=H(K|C)+I(A{:}B|K)$; (c)
     $H(K)\le H(K|C)+H(K|D)+I(C{:}D)$ for classical $K$; (d) $H(K|D)\le I(A{:}B|D)$ by data
     processing on local measurements.
   - *Consequences.* The constraint $I(A{:}B|D)=0$ in LW's Theorem 1 is unnecessary. The
     LW exclusion of rays I and II from $\Sigma^*_4$ uses only that both rays satisfy
     $\mathrm{DM}=0$ and $\mathrm{Ing}=-2$. Neither the problem file nor any earlier
     attempt cites this theorem.

3. **[proved — classical, from Kaced–Romashchenko 2013 and Matúš 2007]** Relabel
   KR $(A,B,C,D)\mapsto(C,D,A,B)$. Then KR's (I4′) "$I(A{:}D|C)=I(A{:}C|D)=0\Rightarrow
   \mathrm{Ing}_{AB,CD}\ge0$" becomes exactly Claim 2. KR prove it as the $k\to\infty$ limit
   of Matúš's unconditional family (their Thm 2(i) with $E=D$). Relabelled, the family
   reads
   $$\mathcal M_k:=\mathrm{Ing}(A,B;C,D)+I(C{:}A|B)+\tfrac1k I(A{:}B|C)+\tfrac{k-1}{2}\,\mathrm{DM}\ \ge 0,\qquad k\ge1.$$
   So Majenz's inequality holds on the closure of classical entropy vectors. In
   particular, no classical almost-entropic point (for instance one built by KR's
   Slepian–Wolf technique) can violate it.

4. **[proved, exact arithmetic + Lean]** On both LW rays
   $I(A{:}C|B)=I(B{:}C|A)=I(A{:}B|C)=I(A{:}B|D)=0$ and $\mathrm{Ing}+I(C{:}A|B)=-2$. Hence
   $\mathcal M_k(\text{ray})=-2$ for **every** real $k$. This is Lean-checked
   (`matus_parts_rays`, `matus_value_rays`; `decide` + `ring`, axiom guard). Consequences:
   - Von Neumann validity of any single $\mathcal M_k$ would prove `Statement`. The case
     $k=1$ is the catalog's Zhang–Yeung route.
   - Validity on $\overline{\Sigma^*_4}$ of the conditional limit "$\mathrm{DM}=0
     \Rightarrow\mathrm{Ing}\ge0$" would also prove `Statement`.
   - More generally, it suffices to have any inequality valid for all states of the form
     $-\mathrm{Ing}\le F(\text{SSA terms})$, where $F$ is continuous, positively
     homogeneous of degree one, and zero when $\mathrm{DM}=I(A{:}B|C)=I(C{:}A|B)=0$. Such
     an inequality passes to the closure by continuity and homogeneity.
   - For comparison, CLW's vector $e$ (Cadney–Linden–Winter 2012, §V) has
     $I(A{:}B|C)=2$, so $\mathcal M_k(e)=-2+2/k$. Single $\mathcal M_k$ with $k>1$ do not
     exclude it.

5. **[proved — the counterexample is Kaced–Romashchenko 2013, Claim 4; the relabelling and
   the exact $I(A{:}B|D)=0$ are checked here]** LW Conjecture 6 is false for every
   $\kappa_1,\kappa_2,\kappa_3$, even for diagonal (classical) states. The conjecture
   asserts that $\kappa_1I(A{:}C|B)+\kappa_2I(B{:}C|A)+\kappa_3I(A{:}B|D)+I(C{:}D)-I(C{:}AB)\ge0$
   holds for every state.
   - *Counterexample.* Take KR's six-atom binary distribution with parameter $\varepsilon$
     and relabel it as in Claim 3. Then $I(A{:}B|D)=0$ exactly: given $D$, one of $A,B$
     is constant. KR show that $\mathrm{DM}=\Theta(\varepsilon^3)$ and
     $\mathrm{Ing}=-\tfrac{2}{\ln2}\varepsilon^2+O(\varepsilon^3)$. By Claim 1 the left
     side equals $-\tfrac{2}{\ln2}\varepsilon^2+O((1+|\kappa_1|+|\kappa_2|)\varepsilon^3)<0$
     for small $\varepsilon$.
   - *Numerics.* At $\varepsilon=10^{-4}$: $\mathrm{DM}=1.15\times10^{-11}$,
     $I(A{:}B|D)=0$, $\mathrm{Ing}=-2.885\times10^{-8}$ (item 4 of the script). The same
     family refutes Majenz's two-constant robust form, which is KR's essential
     conditionality of (I4′).
   - *Prior work.* The family gives the same exponent as the $\Omega(\delta^{2/3})$
     modulus in `2026-11-30-gemini-4-neon-cone-facets-and-search.md` Claim 6, and it
     predates that claim by 13 years. Majenz (2017) still lists the conjecture as open, so
     the link seems unrecorded.

6. **[proved]** *(Calibration: the rays need entanglement across every bipartition.)*
   - *Facts about the rays.* Both rays have $S(x\,|\,\text{rest})<0$ for every party $x$:
     ray I gives $(-1,-1,-2,-2)$ and ray II gives $(-3,-3,-3,-3)$. Both have
     $S(ABCD)<\max(S(X),S(X^c))$ for all seven bipartitions, with largest gap $-1$ for ray
     I and $-2$ for ray II.
   - *Why this excludes them.* Suppose a state $\rho$ is separable across $X|X^c$ (Nielsen–Kempe 2001),
     or has zero one-way discord across $X|X^c$ in either direction (the Holevo bound
     applied to the orthogonal decomposition). Then
     $S(ABCD)\ge\max(S(X),S(X^c))$. These are finitely many linear inequalities, and the
     closure of a finite union is the union of the closures. So no positive multiple of
     either ray is a limit of states that are separable, or have zero one-way discord,
     across at least one bipartition. The same holds for states with all conditional
     entropies nonnegative.
   - *Consequence for earlier work.* The theorems of
     `2026-12-05-gemini-4-neon-quantum-copy-matus-and-purification.md` (Claims 2–4: zero
     one-way discord, CCCQ, nonnegative conditional entropies) hold on classes whose
     closures already miss the rays for this linear reason. They therefore give no
     information on whether the rays lie in $\overline{\Sigma^*_4}$.
   - *Hashing.* By the hashing inequality, every approximant of $t\cdot$ray has one-way
     distillable entanglement from each single party to the rest of at least
     $\approx t,\,2t$ (ray I) or $3t$ (ray II).

## What remains open

The problem itself remains open, together with these questions:

- Does Majenz's double-Markov Ingleton inequality (Claim 2) hold on $\overline{\Sigma^*_4}$?
  If so, `Statement` follows.
- Is any $\mathcal M_k$, or any degree-one homogeneous robust form as in Claim 4, valid for
  von Neumann entropy?

The classical proof of the second needs Matúš's copy construction. Its quantum analogue
would need a "copy" of $AB$ over $C$, and this is what fails without cloning. Claim 6 shows
that any such proof must handle states that are entangled across every cut.

## Dead ends

- **KR-style almost-entropic counterexample to LW from classical data.** KR's
  Slepian–Wolf technique yields almost-entropic violations of (I1) and (I3). It cannot
  violate LW or Majenz from classical distributions, because (I4′), which is Claim 2
  relabelled, holds on the classical closure (Claim 3). A quantum analogue would need a
  coherent hash that keeps the double-Markov CMIs at $o(m)$ while destroying the readable
  common label. I found no candidate.
- **Linear robustness.** No linear robust LW/Majenz inequality exists (Claim 5). So a
  Fawzi–Renner-style "approximate recovery ⇒ linear bound" proof cannot work. Only
  sublinear moduli are possible, and the useful ones must be degree-one homogeneous.
- **Restricted classes.** Proving $\mathcal M_k$ for states that are classical,
  separable, or zero-discord across some cut is uninformative for the rays (Claim 6). A
  useful class must contain states entangled across all seven bipartitions.

## Verification

- `python3 attempts/quantum-entropy-cone-four-party/code/check_double_markov_ingleton.py`
  needs only the standard library. Output is in `code/check_double_markov_ingleton.log`.
  Items 1–3 are exact integer computations with assertions; item 4 uses floating point.
- `cd lean && lake env lean ../attempts/quantum-entropy-cone-four-party/code/MatusRays.lean`
  is a standalone file (Mathlib only) with a `run_cmd` guard rejecting non-standard axioms.
  It compiles cleanly. It has no `sorry` and no `native_decide`. It was not run through
  `leanchecker`, because it is not a library module.
- Literature claims were read in these versions:
  - Majenz, arXiv:1810.10436v1, §2.2, Thm 2.9 and Conj. 2.8;
  - Kaced–Romashchenko, arXiv:1207.5742 (journal version IEEE T-IT 59(11),
    2013), Thm 1–3, Cor. 1, Claim 4, Thm 5;
  - Cadney–Linden–Winter, arXiv:1107.0624v1, Thm 1, §V;
  - Linden–Winter, arXiv:quant-ph/0406162, §6, Conj. 6.

  Majenz's Thm 2.9 proof was checked line by line against my independent derivation
  (Claim 2).

## Novelty check

- Searched for quantum double-Markov or Ingleton constrained inequalities. The search
  found Majenz's Theorem 2.9, so Claim 2 is **not new**. It is a literature correction for
  this catalog.
- I did not find these stated anywhere:
  - the identification of Majenz's inequality with KR's (I4′) and hence its classical
    validity on the closure (Claim 3);
  - the observation that KR's Claim 4 family refutes LW Conjecture 6 with $I(A{:}B|D)=0$
    exactly (Claim 5);
  - the uniform $-2$ value of the whole relabelled Matúš family on both rays (Claim 4).

  Each is a short consequence of published results.
- Claim 6 is elementary.

## References

- C. Majenz, *Entropy in Quantum Information Theory — Communication and Cryptography*, PhD
  thesis, Univ. Copenhagen, 2017; arXiv:1810.10436, Thm 2.9.
- T. Kaced and A. Romashchenko, "Conditional information inequalities for entropic and
  almost entropic points," *IEEE Trans. Inf. Theory* 59(11), 2013; arXiv:1207.5742.
- F. Matúš, "Infinitely many information inequalities," *Proc. IEEE ISIT* 2007, pp. 41–44.
- N. Linden and A. Winter, *Commun. Math. Phys.* 259:129–138, 2005; arXiv:quant-ph/0406162.
- J. Cadney, N. Linden and A. Winter, *IEEE Trans. Inf. Theory* 58(6):3657–3663, 2012.
- P. Hayden, R. Jozsa, D. Petz and A. Winter, *Commun. Math. Phys.* 246:359–374, 2004.
- M. A. Nielsen and J. Kempe, *Phys. Rev. Lett.* 86:5184, 2001.
- Prior attempts extended or qualified: `2026-11-30-gemini-4-neon-cone-facets-and-search.md`
  (Claim 6), `2026-12-03-codex-attack-qentropy.md` (Claim 1 uses the full three-constraint
  LW; Claim 2 here shows two constraints suffice in finite dimension),
  `2026-12-05-gemini-4-neon-quantum-copy-matus-and-purification.md` (Claims 2–4; see
  Claim 6 here).
