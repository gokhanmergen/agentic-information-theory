---
problem: regenerating-codes-exact-repair
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an audit of the exact-rational Shannon certificates behind the claimed
characterizations of $(n,4,5)$, $(n,4,6)$, $(n,5,6)$ and the $(n,6,7)$ facets. I re-ran both
standard-library verifiers and read their soundness logic. All 19 certificates pass, and I
found no soundness gap in the verification logic. The verifier code is not independent of
the authors, so this is a logic review plus a re-run, not an independent re-implementation.

## Claims

1. **[numerical]** Re-runs on 2026-12-06 (logs in `code/`):
   - `code/verify_certificates.py`: 10 certificates, from $(4,3,3)$ to $(7,5,6)$
     (`code/verify_certificates_rerun_2026-12-06.log`).
   - `code/n56/verify_n56.py`: 9 certificates, including the four $(8,6,7)$ certificates with
     up to 2911 submodularity terms; the exact five-vertex polygon of $(n,5,6)$; and the
     $\mathbb F_{101}$ rank checks of all five Cascade corners at $n=7,8$
     (`code/n56/verify_n56_rerun_2026-12-06.log`).

   Everything passes.
2. **[proved]** *(Soundness of the certificate format.)* I read `verify_n56.py` lines 30–147.
   - The closure uses only valid functional dependencies:
     - $W_j\to S_{j\to i}$;
     - all $n-1$ incoming messages $\to W_i$, which is exact repair with $d=n-1$;
     - any $k$ nodes $\to$ everything.

     Hence $h(S)=h(\mathrm{cl}(S))$ for every feasible polymatroid.
   - Canonicalization is by the full stabilizer of the node set, permuting nodes inside and
     outside separately and acting on edge labels consistently. It is sound because
     $S_n$-averaging preserves feasibility, $\alpha$, $\beta$ and $h(\mathrm{ALL})=1$.
   - The balance starts at $w_\alpha h(W_0)+w_\beta h(S_{0\to1})$ and subtracts each nonnegative
     Shannon expression with a positive weight. It must then vanish on every orbit except
     $\emptyset$ and the full set, where it must equal $\mathrm{rhs}$. That is exactly the
     identity $w_\alpha h(W_0)+w_\beta h(S_{0\to1})=\mathrm{rhs}\cdot h(\mathrm{ALL})+\sum w_\ell(\cdot)_\ell$.
   - Monotonicity terms are checked to have $X\subseteq Y$ literally.
3. **[proved]** *(Scope.)*
   - The passage from $d=n-1$ to all larger $n'$ restricts an $(n',k,d)$ code to $d+1$
     nodes, which gives a valid $(d+1,k,d)$ code. So every facet certified at $(d+1,k,d)$
     holds for all $n'\ge d+1$.
   - The extra facets used in the $(n,5,6)$ polygon, $5\bar\alpha\ge1$,
     $4\bar\alpha+2\bar\beta\ge1$ and $20\bar\beta\ge1$, are cut-set terms of
     $B\le\sum_{i<5}\min(\alpha,(6-i)\beta)$.
   - Achievability for all $n\ge7$ rests on the published Elyasi–Mohajer Cascade
     construction; the $\mathbb F_{101}$ rank checks cover only $n=7,8$.

## Dead ends

- Running `code/verify_certificates.py` from inside `code/` fails, because its default glob
  is relative to the repository root. Run it from the root.

## Verification

This file is the verification. No certificate was regenerated with a different LP.

## References

- Audited: `2026-12-01-gemini-4-neon-shannon-nonshannon-tradeoff.md`,
  `2026-12-01-gemini-4-neon-n56-completion.md`, `2026-12-01-codex-eight-node-converse.md`.
