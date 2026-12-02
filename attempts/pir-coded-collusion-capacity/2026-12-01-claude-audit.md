---
problem: pir-coded-collusion-capacity
date: 2026-12-01
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Verdict

**Audit verdict: formal proof verified. The informal converse is correct by hand re-derivation. Novelty is likely.
The modeling is NOT gap-free.**

*(This note's own `unverified` badge refers to the audit itself, which no one else has checked yet. The verdict above applies to the audited attempt, whose status has been updated to match.)*

What we audited: `2026-11-30-gemini-4-neon-shannon-converse-and-schemes.md` and
`lean/InfoTheory/Solutions/PirCodedCollusionCapacity.lean`.

- **Lean proof.** It passes the trusted verifier, and we found no escape hatches.
- **The 5-step converse.** We re-derived
  $R \le 1-\frac{K+T-1}{N}+\frac{KT}{NM}$ independently and found no error. It agrees with every
  known exact value and achievable rate we checked; see "Proof check".
- **Novelty.** The asymptotic MDS-TPIR conjecture is described as open in:
  - Sun–Jafar 2018 (for $(K,4,2,2)$: "asymptotic optimality … remains open");
  - Jia–Jafar 2019 ("a converse proof … remains beyond reach");
  - Holzbaur et al. 2021/22 ("the main open problem");
  - Sun–Zhang, arXiv:2610.37412, Oct 2026 ("known to hold for K = 1").

  We found no prior proof. The argument is surprisingly short given that history, so an
  external expert check is strongly advised.
- **Modeling gaps.** The answer to "zero modeling gaps?" is **no**. The frozen Lean model is a
  *restricted* version of the literature model (gaps listed below). Because of the restrictions,
  the Lean converse does not by itself cover the literature's $\varepsilon$-error, expected-download
  setting. Our assessment `[sketch]`: the hand proof extends to that setting by routine Fano and
  expected-length bookkeeping. A manuscript must present the proof in the standard model,
  not cite the Lean file as covering it.
- **Two finite-$M$ claims are prior work, uncredited.**
  - Claim 5's $C(4,2,2,2)\le 8/13$ is **Sun–Jafar 2018, Theorem 4 at K = 2**.
  - Claim 4 at $K = N-1$, $T = 2$ reproduces Sun–Jafar's Theorem 3 capacity.

## Lean check

```
$ <scratchpad>/leanlock.sh python3 scripts/verify_proof.py --verify pir-coded-collusion-capacity
VERIFIED pir-coded-collusion-capacity: OK proof of InfoTheory.Problems.PirCodedCollusionCapacity.Statement; axioms: #[propext, Quot.sound, Classical.choice] (leanchecker + CheckSolution passed)
EXIT 0
$ python3 scripts/verify_proof.py --check-lock
STATEMENT LOCK CHECK PASSED: 169 frozen files match SHA-256 hashes.
```

**Escape grep.** We searched the solution for `sorry`, `axiom`, `native_decide`,
`implemented_by`, `extern`, `opaque`, `unsafe`, `set_option`, `macro`, `elab`, `syntax` and
`ofReduceBool`, and found **no hits**. The imports are Mathlib `Lagrange`, the Problem file, the
Certificate, `Known.Entropy` and `Bridge.CoverThomas`.

**Top-level structure.**
- `rate_le_asymp_plus_inv_M`: the general finite-$M$ converse, for any scheme in the model.
- `capacity_le_asymp_plus_inv_M` and `asympCapacity_le`.
- `star_product_hasRate`: an explicit Vandermonde/GRS star-product scheme of rate
  $1-\frac{K+T-1}{N}$ for every $M$, over $\mathbb Z/p$ with $p \ge N$.
- `le_asympCapacity`, then `proof`.

## Faithfulness

The frozen `HasMDSTPIRRate` model, compared item by item with the literature (Sun–Jafar 2018;
Freij-Hollanti–Gnilke–Hollanti–Karpuk 2017; Holzbaur–Freij-Hollanti–Li–Hollanti 2022):

| Aspect | Lean model | Literature | Gap? |
|---|---|---|---|
| Storage | Each file is $L\times K$ over a finite field $F$. Server $j$ stores $\sum_r W_{m\ell r}G_{rj}$, one coded symbol per row per file, using a **linear** $[N,K]$ MDS matrix $G$. | $(N,K_c)$ MDS code applied to each file separately, usually linear. | Minor. The rate is a sup over $F$, $G$ and $L$, so the statement asks about the *best* MDS code, not every MDS code. The converse proof works for any MDS code, even a nonlinear one. |
| Queries | Deterministic function of $(\theta,u)$ with $u$ uniform on `Fin numRand`. | Arbitrary randomized queries. | Minor. Only rational probabilities are allowed. The converse proof does not depend on this. |
| Answers | `ans j (stored j) (query j)`: an arbitrary (nonlinear) function of the server's full storage and its own query. | Same. | None. |
| Answer length | Fixed alphabet $D_j$ per server; download $=\sum_j\log_2 D_j$ (worst case). | Expected download, or $H(A_j\mid Q)$; lengths may depend on the query. | **Yes** for the formal statement: fewer schemes are allowed. The proof extends. |
| Correctness | Zero-error: decodes $W_\theta$ for **every** $W$, $\theta$, $u$. | Sun–Jafar allow vanishing error (their Theorem 3 achievability for $T>2$ uses it). | **Yes** for the formal statement. The proof extends via Fano. |
| Privacy | For every $S$ with $\lvert S\rvert \le T$, the query tuple on $S$ has the same distribution for every $\theta$. | $I(\theta; Q_S, A_S, W) = 0$. This is equivalent, because $A_S$ is a function of $(Q_S, W)$ and $Q \perp W$. | None. |
| Rate | $LK\log_2\lvert F\rvert / \sum_j \log_2 D_j$, then sSup over schemes. | Message bits over download bits. | None. sSup is over a nonempty set bounded by 1 (certificate), so it is not a junk value. |
| $C_\infty$ | $\inf_{M\ge1} C(N,K,T,M)$ | $\lim_{M\to\infty}$ | None for this statement: the bounds pinch for every $M$. |
| Range | $1\le K$, $1\le T$, $K+T-1<N$ | $K_c+T\le N$ | None. |

**None of the gaps makes the formal statement *easier* in a way the proof exploits.**
- Every restriction removes schemes from the model. That makes the Lean converse a weaker
  theorem than the literature converse, while the achievability is fully valid.
- The formal `Statement` is the asymptotic capacity of the restricted model. It does not
  formally imply the literature's ε-error/expected-download statement.

**Why the hand proof extends to the standard model `[sketch]`.**
- *Vanishing error.* Replace $H(W_\theta\mid A_{[N]})=0$ by Fano, $\le 1+P_e\tilde L$. Step 4 then
  gains $+(1+P_e\tilde L)$ per $(\theta,k)$, so after normalization the rate bound gains
  $K(1/\tilde L + P_e)$, which tends to 0.
- *Variable lengths.* Replace $\log_2 D_j$ by the realized length $\ell_j(Q_j)$.
  - Step 3 needs $\sum_u H(A_{\mathcal T_k}^{(\theta_0,u)}) \le \sum_u\sum_{j\in\mathcal T_k}\ell_j(Q_j(\theta_0,u))$.
  - Step 4 needs the same bound for $E^c$ under $\theta$.
  - By 1-privacy, the expected length $\mathbb E_u\,\ell_j(Q_j(\theta,u))$ does not depend on $\theta$.
    So both sides average to the same expected download.
- *Arbitrary randomness and nonlinear MDS storage.* Nothing in Steps 1–5 uses uniform
  rational randomness or linearity of $G$. Step 3 uses only $H(S_{B_k}) \le ML(K-1)\log q$.
  Step 4 uses only that any $K$ shares determine $W_\theta$ and that $W_\theta$ determines each share.

## Proof check (5-step converse, by hand)

Fix $u$, write $d_j=\log_2 D_j$, take $K_{\rm set}\subseteq E$ with $\lvert K_{\rm set}\rvert=K$ and
$\lvert E\rvert=K+T-1$, and set $B_k=K_{\rm set}\setminus k$ and $\mathcal T_k=E\setminus B_k$, so $\lvert\mathcal T_k\rvert=T$.

1. **More conditioning.**
   $H(W_\theta\mid A_E,S_{B_k,\theta}) \ge H(W_\theta\mid A_E,S_{B_k,[M]}) = H(W_\theta\mid A_{\mathcal T_k},S_{B_k,[M]})$.
   The equality holds because $A_{B_k}$ is a function of $(S_{B_k,[M]}, Q_{B_k}(\theta,u))$, and $u$ is fixed. ✓
2. **Privacy swap.** The summed term depends on $u$ only through $Q_{\mathcal T_k}(\theta,u)$, and the
   fiber sizes over $u$ do not depend on $\theta$ (T-privacy). So
   $\sum_u(\cdot)^{(\theta)} = \sum_u(\cdot)^{(\theta_0)}$. ✓
3. **Storage gap.**
   $\sum_\theta H(W_\theta\mid A^{(\theta_0)}_{\mathcal T_k},S_{B_k}) \ge H(W\mid S_{B_k}) - H(A_{\mathcal T_k}) \ge ML\log q - \sum_{\mathcal T_k}d_j$. ✓
4. **Han / chain rule and correctness.**
   - $H(W_\theta\mid Z,S_{B_k,\theta}) = H(S_{k,\theta}\mid Z,S_{B_k,\theta})$, by MDS bijectivity once $K-1$ shares are given.
   - Summing over $k$ is at most $H(S_{K_{\rm set},\theta}\mid Z) = H(W_\theta\mid A_E)$, which is at most $\sum_{E^c}d_j$.
   - Sanity check, $K=2$ with no answers: the two sides are $2L\log q = 2L\log q$, equality. ✓
5. **Combine.**
   - Summing gives $M\sum_{E^c}d \ge M\tilde L - \sum_{K_{\rm set}}d - K\sum_{E\setminus K_{\rm set}}d$.
   - Average over a uniformly random $(E, K_{\rm set})$. Each server lands in $E^c$, $K_{\rm set}$ or
     $E\setminus K_{\rm set}$ with probabilities $\frac{N-K-T+1}{N}$, $\frac KN$ and $\frac{T-1}N$.
   - This gives $\tilde L/D \le 1-\frac{K+T-1}{N}+\frac{KT}{NM}$. ✓

**Consistency checks.** No known value violates the bound.

- **$K = 1$.** The bound is $1-\rho+\rho/M \ge (1-\rho)/(1-\rho^M)$. We spot-checked
  ρ ∈ {0.5, 0.67, 0.9, 0.99} and M ∈ {2, 5, 10, 100}.
- **$T = 1$.** The bound is ≥ the Banawan–Ulukus capacity.
- **$(4,2,2,2)$.** The bound is $3/4$, which is ≥ Sun–Jafar's achievable $3/5$.
- **Boundary $K+T-1=N$.** The bound becomes $KT/(NM) \to 0$, matching Sun–Jafar's collapse result.
  - $(2,3,2,2)$: $2/3$ ≥ capacity $6/11$.
  - $(2,4,3,2)$: $3/4$ ≥ capacity $4/7$.
- **Sun–Tao–Xu–Zhang (arXiv:2603.10769).** Their M = 2 rates $(N^2-N)/(N^2+KN-2K)$ lie below
  gemini's LP bounds: $3/5\le8/13$, $20/31\le2/3$, $30/44\le12/17$, $20/34\le3/5$, $30/48\le9/14$.

**How it differs from Holzbaur et al.** Their key Lemma 3, $H(A^i_N\mid X_F,Q^i_N)$
independent of $i$ for $\lvert N\rvert=K+T-1$, needs linearity and full support-rank. The new
argument never asserts privacy on $K+T-1$ servers. It uses T-privacy only on $\mathcal T_k$, and
it neutralizes the other $K-1$ servers by conditioning on their *entire* storage. The cost is
that this only pins down the $M\to\infty$ limit, not the finite-$M$ formula.

**Finite-$M$ claims.**
- **Claim 4** ($C(N,K,T,2)\le\frac{KN}{KN+K^2+T-1}$) is plausible; we read its steps but did not
  formalize them.
  - At $K=N-1$, $T=2$ it equals $\frac{N^2-N}{2N^2-3N+T}$, Sun–Jafar's *exact capacity*
    (Theorem 3). So it is tight there and must cite them.
  - At $(4,2,2,2)$ it gives Sun–Jafar's 8/13 (their Theorem 4, eq. (222)–(224)).
- **Claim 5.** The LP certificates were not rerun in this audit. The 8/13 entry is Sun–Jafar's,
  not new.

## Novelty (where we looked)

- **Full texts read (downloaded PDFs):**
  - arXiv:1701.07807v2 (Sun–Jafar). Abstract; §7.4.1, Theorem 4 and the remark "asymptotic
    optimality of the scheme remains open" for $(K,4,2,2)$; Theorem 3; Theorem 5.
  - arXiv:1903.12552v7 (Holzbaur et al.). Abstract; Lemma 3; conclusion: "The main open
    problem that remains is proving the capacity of (linear) PIR with MDS-coded and colluding
    servers without the assumption of full support-rank."
  - arXiv:1908.10854 (Jia–Jafar, MDS-XSTPIR): "a converse proof … remains beyond reach. This is
    to be expected, because the converse proof has also been unavailable for MDS-TPIR."
  - arXiv:2610.37412v1 (Sun–Zhang, 27 Oct 2026): "without the linearity and full support-rank
    restrictions, the exact MDS-TPIR capacity remains unknown in general"; the asymptotic
    conjecture is "known to hold for K = 1".
- **Web searches** (2026-12-01) for asymptotic MDS-TPIR converses, Han-inequality converses and
  "settled" claims. They surfaced nothing beyond the papers above.
- **Not read:** arXiv:2603.10769 (cited from the problem file), and the T-IT published versions.
- **Conclusion.** The unconditional asymptotic converse appears new. Its simplicity, set
  against three expert groups calling it "beyond reach", is the main residual risk. We could not
  find a flaw, and the Lean kernel independently confirms the argument within the restricted model.

## Recommended problem-file / status changes

1. In the `formal_status_note` and the "What is known" entry, state the formal model's
   restrictions explicitly: zero-error, fixed answer lengths, uniform finite randomness, linear
   MDS storage, and a sup over codes and fields. Say the Lean theorem settles the asymptotic
   capacity *of that model*, and that the extension to the standard model is a `[sketch]` by
   Fano / expected length (this audit).
2. Credit **$C(4,2,2,2)\le 8/13$ to Sun–Jafar (2018, Theorem 4)**. Remove it from the list of new
   finite-$M$ converses.
3. Note that Claim 4 recovers Sun–Jafar's Theorem 3 capacity at $K=N-1$, $T=2$.
4. Keep the problem `status: partially-solved`, since the finite-$M$ capacity is open. The
   asymptotic question can be marked "resolved (unrefereed)".
5. **Manuscript gate.** The result appears correct and new, but there are modeling gaps, so
   this is **not** an unqualified yes. A T-IT manuscript is justified only if all of the
   following hold:
   - the converse is written in the standard ε-error, expected-download model with arbitrary
     randomness and arbitrary MDS storage;
   - it cites Sun–Jafar for 8/13 and for the $K=N-1$ capacity;
   - it gets an external expert read, because of the "beyond reach" history.
