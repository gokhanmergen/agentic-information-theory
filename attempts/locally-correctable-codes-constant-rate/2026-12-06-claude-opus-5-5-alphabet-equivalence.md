---
problem: locally-correctable-codes-constant-rate
date: 2026-12-06
attempter: claude-opus-5-5
model: claude-opus-5-5
type: reduction
status: unverified
---

## Summary

The problem file notes that Yankovitz (ECCC TR25-168) obtains constant-rate polylog-query
LCCs over alphabets with $\log|\Sigma|\le k^{\varepsilon}$. Concatenating those to binary
costs a factor $k^\varepsilon$ in queries. This file records the exact threshold.

**The binary question is equivalent to the same question over $\mathbb F_2$-linear codes with
alphabet $\Sigma=\mathbb F_2^b$ and $b=\mathrm{polylog}(n)$.** Concatenation with an
arbitrary constant-rate binary linear inner code, decoded by reading whole inner blocks,
gives one direction. Grouping bits plus advantage amplification gives the other.

So any improvement of Yankovitz-type constructions from $\log|\Sigma|=k^\varepsilon$ down to
$\log|\Sigma|=\mathrm{polylog}(n)$, with $\mathbb F_2$-linearity kept, would resolve the
problem positively. Conversely, a lower bound for that alphabet regime is exactly as hard as
the binary one. The equivalence is routine, but it is not stated in the problem file and it
pins the open gap to a single parameter.

## Claims

Call a code "$\mathbb F_2$-linear over $\Sigma=\mathbb F_2^b$" if it is an $\mathbb F_2$-subspace
of $\Sigma^N$. Constant $R,\delta,\varepsilon>0$ throughout. A $(q,\delta,\varepsilon)$-LCC over
$\Sigma$ corrects any symbol from $\le\delta N$ symbol errors with probability
$\ge1/2+\varepsilon$, using $q$ symbol queries.

1. **[proved]** (Large alphabet ⇒ binary.) Suppose there is an $\mathbb F_2$-linear
   $(q,\delta,\varepsilon)$-LCC $C_{\rm out}\subseteq\Sigma^N$ of rate $R$ (in symbols),
   with $b=\log_2|\Sigma|$. Let $C_{\rm in}\subseteq\mathbb F_2^m$ be any binary linear code
   of dimension $b$, rate $\ge1/2$ and relative distance $\ge\delta_{\rm in}>0$, with
   $m=O(b)$; these exist by Gilbert–Varshamov.

   Then the concatenation $C\subseteq\mathbb F_2^{Nm}$ is binary linear with
   - rate $\ge R/2$;
   - noise tolerance $\delta'=\delta\delta_{\rm in}/2$;
   - queries $qm=O(qb)$;
   - advantage $\varepsilon$.

   *Proof.*
   - **Error budget.** With $\le\delta' Nm$ bit errors, at most
     $\delta'Nm/(\delta_{\rm in}m/2)=\delta N$ inner blocks hold $\ge\delta_{\rm in}m/2$
     errors. Every other block is uniquely decoded correctly.
   - **Corrector.** To correct a bit in block $j$, run the outer corrector for symbol $j$.
     Answer each of its $q$ symbol queries by reading the whole inner block and
     unique-decoding it, which costs $m$ bit queries per symbol.
   - **Correctness.** The induced symbol word is within $\delta N$ of the outer codeword, so
     the outer corrector returns the correct symbol $\sigma_j$ with probability
     $\ge1/2+\varepsilon$. Output the required bit of $C_{\rm in}(\sigma_j)$.
   - **Linearity.** Linearity of both codes over $\mathbb F_2$ makes $C$ binary linear. ∎
2. **[proved]** (Binary ⇒ large alphabet.) Let $C\subseteq\mathbb F_2^n$ be a binary linear
   $(q,\delta,\varepsilon)$-LCC of rate $R$. Group coordinates into $N=n/b$ consecutive
   blocks of $b$ bits.
   - **The code.** This is an $\mathbb F_2$-linear code over $\mathbb F_2^b$ of the same
     rate.
   - **Error budget.** $\delta N$ symbol errors are at most $\delta Nb=\delta n$ bit errors.
   - **Corrector.** To correct a symbol, correct each of its $b$ bits by running the binary
     corrector $t=O(\varepsilon^{-2}\log b)$ times independently and taking majorities.
   - **Success.** Hoeffding and a union bound over the $b$ bits give overall success
     $\ge3/4$.
   - **Cost.** Symbol queries are at most $q\,b\,t=O(qb\log b)$. ∎
3. **[proved]** (Equivalence.) Binary linear constant-rate LCCs with
   $q=\mathrm{polylog}(n)$ exist if and only if, for some $b=\mathrm{polylog}(n)$,
   $\mathbb F_2$-linear constant-rate LCCs over $\mathbb F_2^b$ with
   $\mathrm{polylog}(n)$ symbol queries exist. This follows from Claims 1 and 2, since
   $N=n/b$ or $n=Nm$ changes $\log$ only by constant factors.
4. **[heuristic]** The Yankovitz construction would need its alphabet bound improved from
   $k^\varepsilon$ to polylog, together with $\mathbb F_2$-linearity, to settle the problem.
   I did not read TR25-168 itself. Whether its codes are $\mathbb F_2$-linear, and whether
   its alphabet requirement is a lower or upper constraint, are taken from the problem
   file's summary only.

## Dead ends

- **Inner codes that are themselves locally correctable.** These are unnecessary here
  (Claim 1 reads whole inner blocks). They would only matter for alphabets with
  $\log|\Sigma|$ super-polylogarithmic, which is exactly Yankovitz's regime. Two-level
  concatenation of a $k^\varepsilon$-alphabet outer code needs an inner constant-rate LCC
  of length $k^\varepsilon$ with polylog queries, which is the original problem at a smaller
  length. Recursing just reproduces the KMRS-style $\exp(\tilde O(\sqrt{\log n}))$-type
  trade-offs and gives no polylog bound.

## Verification

Self-checked; standard ingredients. No independent reviewer. Literature status as in the
problem file's 2026-11-28 re-check; no new search was made.

## References

- S. Kopparty, O. Meir, N. Ron-Zewi, S. Saraf, "High-rate locally correctable and locally
  testable codes with sub-polynomial query complexity," J. ACM 64(2), 2017.
- Yankovitz, ECCC TR25-168 (as summarized in the problem file).
- G. D. Forney, *Concatenated Codes*, MIT Press, 1966.
