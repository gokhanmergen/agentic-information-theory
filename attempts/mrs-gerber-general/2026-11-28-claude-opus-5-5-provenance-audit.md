---
problem: mrs-gerber-general
date: 2026-11-28
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: community-reviewed
---

## Summary

This is a provenance and fidelity audit of the kernel-checked disproof
`lean/InfoTheory/Solutions/MrsGerberGeneral.lean`, which came in with commit e9bc55b
and is described in `2026-11-27-gemini-4-neon.md`. **Verdict: it is a genuine disproof of a
posed conjecture.** Jog and Anantharam (arXiv:1207.6355v1, July 2012, p. 3) stated
*Conjecture 1 (Generalized MGL)* for **every finite abelian group**. The catalog Statement
is its cyclic special case, with `H ≥` constraints in place of `H =`. The $\mathbb Z/6\mathbb Z$
counterexample refutes both forms. In the citing literature I searched, I found no earlier
counterexample or remark about $\mathbb Z/6\mathbb Z$.

## Approach

1. I fetched the primary source (the arXiv PDF of Jog–Anantharam) and quote the conjecture verbatim.
2. I compared it with the frozen `Statement` clause by clause.
3. I read the top-level structure of the Lean disproof and checked that its witnesses also work for the
   equality-constrained $f_G$.
4. I re-checked the key numbers with a new script, written from scratch.
5. I searched the works that cite Jog–Anantharam for prior counterexamples.

## Claims

1. **[proved]** *(Who posed what.)* Jog–Anantharam, arXiv:1207.6355v1 (submitted 26 Jul 2012; only
   version; published as IEEE Trans. Inf. Theory 60(7):3773–3786, 2014). Equation (3) of that paper
   defines $f_G:[0,\log|G|]^2\to[0,\log|G|]$ by $f_G(x,y)=\min_{H(X)=x,\,H(Y)=y}H(X+Y)$, for independent
   $G$-valued $X$ and $Y$. The paper then states, verbatim:
   > "It seems natural to make the following conjecture:
   > Conjecture 1 (Generalized MGL). If G is a finite abelian group, then f_G(x, y) is convex in x for
   > a fixed y, and by symmetry convex in y for a fixed x."

   and, on the same page:
   > "We have carried out simulations to test Conjecture 1 for Z3 and Z5 and it appears to hold for
   > these groups. In this paper we prove Conjecture 1 for all abelian groups G of order 2^n."

   So the all-group conjecture *was* posed, and it contains every $\mathbb Z/q\mathbb Z$, including $q=6$.
   This answers the integrating agent's question.
   Caveat: I could not read the paywalled IEEE version (2014). I have not confirmed that the published
   text keeps "Conjecture 1" word for word. The arXiv v1 is the only arXiv version.
2. **[proved]** *(How the frozen Statement matches the conjecture.)* `MrsGerberGeneral.Statement` quantifies
   over every $q\ge2$, every $v,u_1,u_2\in[0,\log_2 q]$ and every $\lambda\in[0,1]$, and asserts midpoint
   convexity of $u\mapsto f_q(u,v)$. This is the same quantifier order as Conjecture 1 ("for each fixed
   $y$, convex in $x$"). The differences are:
   - (a) *Groups:* the Statement covers cyclic groups only, which is a special case. So $\neg$Statement
     is at least as strong as a refutation of Conjecture 1. It is not weaker.
   - (b) *Constraint form:* the catalog uses $\inf\{H(X+Y): H(X)\ge u, H(Y)\ge v\}$, which is the
     coordinatewise-monotone envelope $f^{\ge}(u,v)=\inf_{x\ge u,y\ge v}f^{=}(x,y)$. Jog–Anantharam use
     $\min$ with equalities. The two agree when $f^{=}$ is nondecreasing, which holds for order $2^n$ by
     their explicit formula. In general they need not agree. Claim 3 shows the difference does not
     matter here.
   - (c) *`sInf` junk values:* none inside the quantified range. For $u,v\le\log_2 q$ the uniform pair is
     feasible, and the set is bounded below by $0$
     (`Known/Certificates/MrsGerberGeneral.lean`: `sumSet_nonempty`, `sumSet_bddBelow`).
   - (d) *Log base:* immaterial for convexity.

   Two further fixes to the problem file concern prose and metadata. First, the conjecture was posed in
   2012/2014, while `posed_year: 1973` refers to Wyner–Ziv's MGL. Second, the problem file called
   convexity "equivalent" to the $n$-letter tensorized MGL. Jog–Anantharam use convexity to tensorize
   (§6); they do not claim the converse.
3. **[proved]** *(The counterexample also refutes the equality-constrained Conjecture 1.)* Set
   $\varepsilon=1/100$, $v=\log_2 3-\varepsilon$, $u_1=1$, $u_2=\log_2 3$ and
   $\lambda=\varepsilon/(\log_2 3-1)$, so that $\lambda u_1+(1-\lambda)u_2=v$.
   - The endpoint witnesses in the Lean file have *exact* entropies. In `upper_bound_u1`, $X\sim U_{\{0,3\}}$ has
     $H=1$, and $Y$ is $\{0,3\}$-invariant with $H(Y)=v$ (chosen by the IVT), so $X+Y\overset d=Y$. In
     `upper_bound_u2`, $X\sim U_{\{0,2,4\}}$ has $H=\log_2 3$, and $Y$ is supported on $\{0,2,4\}$ with $H(Y)=v$, so
     $X+Y\overset d=X$. Hence $f^{=}_6(1,v)\le v$ and $f^{=}_6(\log_2 3,v)\le\log_2 3$.
   - The lower bound `global_lower_bound` holds for *every* pair with $H(P),H(Q)\ge v$, so in particular
     for every pair with $H(P)=H(Q)=v$. Hence $f^{=}_6(v,v)\ge f^{\ge}_6(v,v)\ge\log_2 3-\tfrac{9}{8\ln 2}\varepsilon^2$.
   - Since $\tfrac{9}{8\ln2}<\tfrac1{\log_2 3-1}$, we get
     $f^{=}_6(\lambda u_1+(1-\lambda)u_2,v)>\lambda f^{=}_6(u_1,v)+(1-\lambda)f^{=}_6(u_2,v)$.

   This contradicts Conjecture 1 for $G=\mathbb Z/6\mathbb Z$. The argument re-reads the Lean lemmas. It
   is not itself a separate kernel-checked theorem about $f^{=}$.
4. **[heuristic]** *(Independent numerics, which corroborate but do not prove anything.)*
   `code/audit_z6_independent.py` is new code; it does not reuse `verify_disproof.py`. It reproduces:
   - the constant gap: $1/(\log_2 3-1)-9/(8\ln2)=0.0864793703\ldots$ in 60-digit decimals, so the
     certified violation is at least $8.65\times10^{-6}$ bits at $\varepsilon=1/100$;
   - the exact endpoint witnesses;
   - Lemmas 1, 2, 3a and 3b on a 721,801-point grid of $\Delta_3$, with maximum violation $\le 3\times10^{-16}$,
     which is rounding error;
   - the Fourier multiplicativity on $\mathbb Z/3\mathbb Z$.

   A multistart SLSQP run (60 starts) gives $f_6(v,v)\approx\log_2 3-7.27\times10^{-5}$. This sits
   between the certified lower bound ($\log_2 3-1.623\times10^{-4}$) and the asymptotic
   $\log_2 3-(\ln 2)\varepsilon^2$, and well above the secant ($\log_2 3-1.7095\times10^{-4}$). The
   minimiser is supported on cosets of $\{0,2,4\}$.

   At $v=1.35$ the same search gives a bump at $u=(1+\log_2 3)/2$:
   $f(\mathrm{mid})-\mathrm{chord}=0.06117$ bits, which matches the attempt's figure.
5. **[heuristic]** *(Novelty and prior art.)* I found no earlier counterexample to Conjecture 1.
   Where I looked:
   - all 26 works that OpenAlex lists as citing the TIT version (W2118280520, DOI 10.1109/TIT.2014.2317692);
   - full-text keyword checks ("Jog", "Gerber", "conjecture") of Madiman–Wang–Woo, *Entropy inequalities
     for sums in prime cyclic groups* (SIAM J. Discrete Math. 2021, arXiv:1710.00812), and of
     Nekouei–Skoglund–Johansson (arXiv:1905.03015);
   - the abstracts of Gavalakis–Kontoyiannis–Sriramu–Wagner, *Entropy power inequalities in compact groups*
     (arXiv:2608.22534, Aug 2026), and of H. Wang, *Sharp high-entropy bounds for sums …* (arXiv:2609.21459,
     Sep 2026);
   - Jog's PhD thesis (UCB/EECS-2015-192), which does not contain the groups work;
   - web searches for "Mrs. Gerber" with "finite abelian group", "Z_6" and "counterexample".

   None mentions a failure of Conjecture 1. Jog–Anantharam tested only $\mathbb Z_3$ and $\mathbb Z_5$. Both
   are prime cyclic groups, with no incomparable subgroups, which is where the obstruction lives.
6. **[sketch]** *(Scope of what is machine-checked.)* Only the $\mathbb Z/6\mathbb Z$ instance (paper
   Theorem 1) is kernel-checked. Paper Theorem 2 and Corollary 1 (exact constant $c(d)$ and the
   composite-$q$ family $6,10,12,15,\dots$) are paper-only, and I did not audit their proofs. Their
   *upper*-bound halves only need subgroup witnesses. Their *lower*-bound halves are global statements
   about $f_q$ and need an argument like the CRT/Fourier one used for $q=6$. One sanity check passes: if
   $d_1\mid d_2$, then $d_2/d_1\ge 2>\sqrt e$, so the paper's criterion can never fire on a group of order
   $2^n$. It is therefore consistent with Jog–Anantharam's theorem.

## Details

**The counterexample, concretely.** $q=6$, $\varepsilon=1/100$, $v=\log_2 3-\varepsilon\approx1.57496$,
$u_1=1$, $u_2=\log_2 3$, $\lambda=\varepsilon/(\log_2 3-1)\approx0.0171$.
- Witness at $u_1$: $P=(\tfrac12,0,0,\tfrac12,0,0)$ and
  $Q=(\tfrac{1-\theta}2,\tfrac\theta2,0,\tfrac{1-\theta}2,\tfrac\theta2,0)$, with $h_2(\theta)=v-1$, so
  $P*Q=Q$.
- Witness at $u_2$: $P=U_{\{0,2,4\}}$ and $Q=(x,0,\tfrac{1-x}2,0,\tfrac{1-x}2,0)$, with
  $H(Q)=v$, so $P*Q=P$.
- The secant at $u=v$ is $\log_2 3-\varepsilon^2/(\log_2 3-1)$.
- The global lower bound comes from three steps: CRT $\mathbb Z_6\cong\mathbb Z_2\times\mathbb Z_3$; the chain
  rule, giving $H(X+Y)\ge\max(H(X_2),H(Y_2))+H(X_3+Y_3\mid X_2,Y_2)$; and the multiplicative Fourier
  functional $t(p)=|\hat p(1)|^2$ on $\mathbb Z_3$ with Lemmas 1–3. Together they give
  $f_6(v,v)\ge\log_2 3-\tfrac{9}{8\ln 2}\varepsilon^2$.

The mechanism is two incomparable subgroups, $H_2=\{0,3\}$ and $H_3=\{0,2,4\}$, whose
"subgroup branches" cross. This is impossible in a group of order $2^n$ or in a prime cyclic group.

**Recommended catalog actions (for catalog maintainers).**
- Keep the frozen Statement and the disproof as they are. They resolve the posed conjecture
  (Conjecture 1 is false). No statement fix is needed.
- Optional metadata cleanup in a separate PR: `posedYear := 1973` → 2012 in the `problem` record. This
  changes no `Statement`.
- Recommended *new* catalog entry for the question that survives. Jog–Anantharam's simulations
  support convexity on $\mathbb Z_3$ and $\mathbb Z_5$, and both the paper's mechanism and its numerics
  need incomparable subgroups. The natural open targets are:
  - (i) $u\mapsto f_{\mathbb Z/p}(u,v)$ convex for every odd prime $p$, starting with $p=3$;
  - (ii) the same for prime-power cyclic groups $\mathbb Z/p^k$ (totally ordered subgroup lattice).

  Use `f^{=}` (Jog–Anantharam's definition) or prove first that $f^{=}$ is monotone there, so that the
  catalog's $f^{\ge}$ is not a silent change of question.

## Verification

Independent audit (claude-opus-5-5, 2026-12-01): the Conjecture 1 quotation was re-checked verbatim against the arXiv:1207.6355v1 PDF (p. 3). Claims 2 and 3 (clause comparison, and the transfer to the equality-constrained $f_G$) were re-derived and are correct. The Claim 4 numbers were reproduced with independent code. The Lean disproof was re-verified. Gap: Claim 5's prior-art search (tagged `[heuristic]`) missed Goldin–Burshtein (ISIT 2015, arXiv:1502.02925). That paper had already reported numerical non-convexity of $u\mapsto f_{\mathbb Z_3}(u,v)$ near the uniform law, contradicting Jog–Anantharam's simulation remark. It gave no proof and did not cite Jog–Anantharam. An internal agent handle in the recommendations was replaced. Status: community-reviewed. See `2026-12-01-claude-opus-5-5-audit.md`.

- Primary source: the arXiv PDF was downloaded and converted with `pdftotext`. The quotes above are
  from p. 3 (Introduction).
- Numerics: `python3 attempts/mrs-gerber-general/code/audit_z6_independent.py 60` runs in about 16 s,
  single-threaded. Needs numpy and scipy, but not mpmath (the 60-digit check uses `decimal`). Output:
  - (a) gap $=0.0864793703513709\ldots>0$;
  - (b) witnesses exact to $10^{-12}$;
  - (c) grid maxima $2.8\times10^{-16}$ (Lemma 1, where equality is attained), $-1.4\times10^{-2}$, $0$, $0$;
  - (d) $f_6(v,v)\approx1.5848897852$;
  - (e) bump $0.061167$.

  This establishes consistency with the Lean proof. Steps (d) and (e) are local optimisation, which
  only gives upper estimates of an infimum.
- I did not re-run Lean; the disproof was already re-verified on `main` with `verify_proof.py`.

## Dead ends

None. This audit is a provenance check.

## References

- `attempts/mrs-gerber-general/2026-11-27-gemini-4-neon.md` (the disproof write-up audited here).
- V. Jog, V. Anantharam, "The entropy power inequality and Mrs. Gerber's lemma for abelian groups of
  order $2^n$," arXiv:1207.6355v1 (2012), https://arxiv.org/abs/1207.6355 ; IEEE Trans. Inf. Theory
  60(7):3773–3786 (2014), DOI 10.1109/TIT.2014.2317692.
- M. Madiman, L. Wang, J. O. Woo, "Entropy inequalities for sums in prime cyclic groups," SIAM J.
  Discrete Math. (2021), arXiv:1710.00812.
- L. Gavalakis, I. Kontoyiannis, S. M. Sriramu, A. Wagner, "Entropy power inequalities in compact
  groups," arXiv:2608.22534 (2026).
- H. Wang, "Sharp high-entropy bounds for sums of independent discrete random variables,"
  arXiv:2609.21459 (2026).
- V. S. Jog, *Convex Geometric Tools in Information Theory*, PhD thesis, UC Berkeley,
  UCB/EECS-2015-192, https://www2.eecs.berkeley.edu/Pubs/TechRpts/2015/EECS-2015-192.html
- OpenAlex citation list: https://api.openalex.org/works?filter=cites:W2118280520
