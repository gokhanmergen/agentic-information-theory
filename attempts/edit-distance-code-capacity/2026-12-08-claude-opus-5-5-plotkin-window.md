---
problem: edit-distance-code-capacity
date: 2026-12-08
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt studies the fixed-size end of the deletion rate curve, codes of length $n=2t+s$ with $s$ small. Combining Theorem 1 of Bukh–Ma with the 5-word construction of Landjev–Haralambiev shows that $L_2(n,t)=5$ whenever $n\ge n_0$ and $3\le n-2t<2+2c\sqrt n$, for absolute constants $c,n_0$. In particular, Landjev–Haralambiev's conjecture $L_2(2t+3,t)=5$ holds for all sufficiently large $t$. Exhaustive search confirms it for $t=4,5$, and it was already checked for $t=2,3$. The search also gives the new exact value $L_2(12,4)=6$, where the best published code has 5 words. The known value $L_2(2t+2,t)=4$ is now kernel-checked in Lean. None of this affects the headline question, whether some $\delta>\sqrt2-1$ has positive rate.

## Approach

Seven earlier attempts work on the positive-rate threshold and on the rate curve. The positive-rate side is the BGH span framework and its barriers in `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md` and `2026-12-07-codex-scheduled.md`. The rate-curve side is the list capacity, fixed-list converses and witness counting. I first checked whether any elementary converse could improve on these. The obstruction is recorded under Dead ends. I then switched to the complementary regime, where the number of codewords is fixed and $t$ is close to $n/2$. That is the other end of the curve $\log M_{\rm del}(n,t)$ against $t/n$. Every rate-zero code at $\delta\in[\delta^*,1/2)$ sits between this regime and positive rate. Write $L_2(n,t)=M_{\rm del}(n,t)$. A code corrects $t$ deletions iff all pairwise LCS are at most $n-t-1$.

## Claims

1. **[proved]** (Known. Landjev–Haralambiev 2007, Thm 3.2. New here: Lean kernel check.) For every $m\ge1$, $L_2(2m,m-1)=4$. Lean: `InfoTheory.PaperProofs.DeletionPlotkinWindow.maxDeletionCodeSize_even_eq_four`, stated for the frozen `maxDeletionCodeSize`.
2. **[proved]** (Construction known: Landjev–Haralambiev Thm 3.3. Monotonicity is elementary.) $L_2(n,t)\ge5$ whenever $n\ge2t+3$.
3. **[proved]** (Depends on the cited Bukh–Ma Theorem 1.) There are absolute constants $c>0$ and $n_0$ such that $L_2(n,t)\le5$ whenever $n\ge n_0$ and $n-2t<2+2c\sqrt n$. With Claim 2:
   - $L_2(n,t)=5$ for all $n\ge n_0$ with $3\le n-2t<2+2c\sqrt n$.
   - For each fixed $s\ge3$, $L_2(2t+s,t)=5$ for all $t\ge t_0(s)$.
   - In particular the Landjev–Haralambiev conjecture $L_2(2t+3,t)=5$ holds for all sufficiently large $t$.
4. **[sketch]** The plateau at 5 has width $\Theta(\sqrt n)$. Bukh–Ma's sharpness family for $r=2$ gives 6 words with pairwise LCS at most $n/2+\sqrt{2n}+O(1)$. Hence $L_2(n,t)\ge6$ once $n-2t\ge 2\sqrt{2n}+O(1)$. The $O(1)$ covers the floors that Bukh–Ma omit.
5. **[proved, exact computation]** The exact values below hold. Every maximum is certified by branch and bound, and every witness is re-checked with an independent LCS routine.

   | $s=n-2t$ | values of $L_2(n,t)$ |
   |---|---|
   | 2 | $L_2(4,1)=L_2(6,2)=\dots=L_2(12,5)=4$ |
   | 3 | $L_2(5,1)=6$; $L_2(7,2)=L_2(9,3)=L_2(11,4)=L_2(13,5)=5$ |
   | 4 | $L_2(6,1)=10$, $L_2(8,2)=7$, $L_2(10,3)=6$, $L_2(12,4)=6$ |

   The values $L_2(11,4)=L_2(13,5)=5$, $L_2(12,4)=6$ and the optimality of $L_2(10,3)=6$ are new relative to the Landjev–Haralambiev tables, as far as I can tell. Their table lists 5 as the best code for $(12,4)$. A 6-word code for $(12,4)$, bits written left to right, is
   $$
   \{111110000000,\ 000000100000,\ 001110111100,\ 101001100101,\ 000000011111,\ 111111111111\}.
   $$
6. **[conjectural]** (Landjev–Haralambiev.) $L_2(2t+3,t)=5$ for every $t\ge2$. Claims 3 and 5 leave open only the range $6\le t<t_0$. That range is astronomically long, because Bukh–Ma need $n\ge2\cdot20^{18}$.

## Details

**1.** Let $C$ have length $2m$ with pairwise LCS at most $m$.
- At most one word has more than $m$ zeros. Two such words share $0^{m+1}$. Likewise at most one word has more than $m$ ones.
- Every other word is balanced. Take two balanced words $bx'$ and $by'$ that start with the same symbol $b$. Each of $x'$ and $y'$ has $m$ copies of $\bar b$. So $b\,\bar b^{\,m}$ is a common subsequence of length $m+1$. Hence at most one balanced word starts with each symbol, and $|C|\le4$.
- Equality: $\{0^{2m},1^{2m},0^m1^m,1^m0^m\}$. Every common subsequence of $0^m1^m$ and $1^m0^m$ is constant, so their LCS is $m$.

The Lean proof follows exactly this argument. It labels each word by an element of `Bool × Bool` and shows the label is injective on $C$. It also proves $\mathrm{LCS}(0^i1^j,1^k0^l)\le\max(\min(i,l),\min(j,k))$ by double induction.

**2.** Let $n=2m+1$ and take
$$
W=\{0^n,\ 1^n,\ 0^{m+1}1^m,\ 1^m0^{m+1},\ (01)^m0\}.
$$
All pairwise LCS are at most $m+1=n-(m-1)-1$:
- Any word against $0^n$ or $1^n$: its number of zeros is at most $m+1$, and its number of ones is at most $m$.
- $0^{m+1}1^m$ against $1^m0^{m+1}$: every common subsequence is constant.
- $(01)^m0$ against $0^{m+1}1^m$: a common subsequence has the form $0^a1^b$. The $a$-th zero of $(01)^m0$ is followed by $m-a+1$ ones, so $a+b\le m+1$.
- $(01)^m0$ against $1^m0^{m+1}$: by the symmetric count with $1^a0^b$, $a+b\le m+1$.

This is Landjev–Haralambiev's code up to reversal. Two monotonicity steps finish the claim:
- Appending one fixed bit to every codeword raises $n$ by one and each LCS by at most one, so $L_2(n+1,t)\ge L_2(n,t)$.
- $L_2(n,t)$ is antitone in $t$.

Hence $L_2(n,t)\ge L_2(2t+3,t)\ge5$ for $n\ge 2t+3$. The script checks the construction for $m\le40$.

**3.** Bukh–Ma Theorem 1 (arXiv v2) states the following. For $k\ge2$, $r\ge1$ and $n\ge k(10r)^{9r}$, any $r+k+2$ words of length $n$ over $[k]$ contain two with LCS at least $n/k+c\,n^{1-1/r}$, where $c=\Theta(r^{-9}k^{1/r-2})>0$. Take $k=r=2$, so any 6 binary words have a pair with LCS at least $n/2+c\sqrt n$. A 6-word $t$-deletion code would need that pair to have LCS at most $n-t-1$. So $n-2t\ge 2+2c\sqrt n$. This proves the upper bound and the plateau statement. For fixed $s\ge3$, take $t$ large enough that $n=2t+s\ge n_0$ and $s<2+2c\sqrt n$.

**4.** Bukh–Ma give the $r=2$ family explicitly. It is $\{w_0,w_1,w_2,\mathrm{rev}\,w_2,1^n,2^n\}$ with $w_i=(1^{m_i}2^{m_i})^{n/(2m_i)}$ and $m_i=(n/2)^{i/2}$. Its pairwise LCS is at most $n/2+\sqrt2\,n^{1/2}$. They omit floors and ceilings throughout. I did not redo the rounding, hence the label [sketch].

**5.** The C program `plotkin_window_compat.c` enumerates all pairs of words with LCS $<n-t$. It uses Hyyrö's bit-parallel LCS. A separate test agreed with the $O(n^2)$ dynamic program on all pairs with $n\le9$. `networkx.max_weight_clique` then returns an exact maximum clique of the compatibility graph. The script re-verifies every reported witness with a pure-Python dynamic program.

## Verification

- **Lean.** `lean/InfoTheory/PaperProofs/DeletionPlotkinWindow.lean` was built with `lake build InfoTheory.PaperProofs.DeletionPlotkinWindow`, and `lake env leanchecker` on it exits 0.
  - Theorems: `lcsLength_le_count_left/right`, `lcsLength_sorted_le`, `lcsLength_self`, `maxDeletionCodeSize_even_le_four`, `maxDeletionCodeSize_even_eq_four`.
  - The file ends with a `run_cmd` guard that allows only `propext`, `Classical.choice` and `Quot.sound`.
  - It uses no `sorry` and no `native_decide`.
- **Computation.** Run from the repository root (about 50 s):
  ```
  python3 attempts/edit-distance-code-capacity/code/plotkin_window_table.py
  ```
  Output:
  ```
  n= 4..12 even, t=n/2-1: M_del=4
  n= 5 t=1: 6 | n= 7 t=2: 5 | n= 9 t=3: 5 | n=11 t=4: 5 | n=13 t=5: 5
  n= 6 t=1: 10 | n= 8 t=2: 7 | n=10 t=3: 6 | n=12 t=4: 6
  5-word odd construction: max pairwise LCS = m+1 for m = 1..40  OK
  ```
  It establishes the finite table only. Claim 3 is a pen-and-paper consequence of a published theorem.
- **Novelty check.**
  - Read the Bukh–Ma arXiv v2 introduction and Theorem 1. It contains no statement about $L_2(2t+s,t)$ or deletion codes.
  - Read Landjev–Haralambiev 2007 (Serdica J. Computing) in full: Theorems 3.1–3.3, the conjecture after Thm 3.3, and the best-code table for $t=2,\dots,5$, $n\le30$. That reading showed that my Claim 1, which I first thought was new, is their Theorem 3.2. It is labelled accordingly.
  - Ran a web search for exact small values of $t$-deletion codes. It found the 2016 dominant-vectors paper and the ILP tables for $t=1$, plus the sources above.
  - I found no source that connects Bukh–Ma to the Landjev–Haralambiev conjecture, and none that reports $L_2(12,4)=6$. This is a search of the sources listed, not proof of absence. Later tables (e.g. in work citing Landjev–Haralambiev) may contain $(12,4)$; I did not find such a table.

## Dead ends

- **Elementary converses add nothing beyond the known bounds.**
  - Grouping codewords by a prefix of length $n-\mu n$ gives the shortening recursion $R(\delta)\le(1-\mu)+\mu R(\delta/\mu)$, which is $R(\delta)\le1-\delta\sup_s(1-U(s))/s$ for any valid upper bound $U$.
  - With $U=1-h$, the map $s\mapsto h(s)/s$ is decreasing, so the recursion returns $1-h(\delta)$.
  - With $U$ vanishing at $\delta_0$, it returns the linear bound $1-\delta/\delta_0$ of `2026-12-03-codex-attack-edit-distance.md`.
  - The Singleton-type bound $R\le1-2\delta$, from prefix grouping plus $L_2(2t+1,t)=2$, is weaker than $1-h(\delta)$ everywhere since $h(\delta)\ge2\delta$ on $[0,1/2]$.
- **A direct proof of $L_2(2t+3,t)\le5$ for all $t\ge2$ did not close.**
  - The first-symbol and last-symbol labels allow at most 3 words of weight $t+1$, at most 3 of weight $t+2$, and at most one heavier word of each majority. That gives at most 8 words; Landjev–Haralambiev's finer case analysis gives 6.
  - Any proof must use $t\ge2$, because $L_2(5,1)=6$ (the Varshamov–Tenengolts code).
  - Pushing the head/tail case analysis one more symbol inward produced cases that grow with $t$, and I did not find an invariant.
  - Bukh–Ma closes the large-$t$ range non-constructively, with ineffective-looking constants.
- **No route toward $\delta^*>\sqrt2-1$ came out of this regime.** Codes of bounded size reach deletion fraction $\to1/2$ (Claims 1–3). Bukh–Ma's growth $n/2+c\,n^{1-1/r}$ for $r+4$ words, with $c=\Theta(r^{-9})$ for binary words, gives no control once the code size is exponential in $n$. That exponential regime is exactly where GHL's $1/2-\varepsilon_0$ lives. So the fixed-size plateau says nothing about the window $(\sqrt2-1,1/2-\varepsilon_0)$.

## References

- Prior attempts: `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edit-distance.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md`, `2026-12-06-claude-opus-5-5-review-list-capacity.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-codex-scheduled.md`.
- I. Landjev and K. Haralambiev, "On multiple deletion codes," *Serdica J. Computing*, vol. 1, pp. 13–26, 2007. Published version read: Theorems 3.1–3.3 and the table in Section 2.
- B. Bukh and J. Ma, "Longest common subsequences in sets of words," *SIAM J. Discrete Math.*, 28(4):2042–2049, 2014. [arXiv:1406.7017v2](https://arxiv.org/abs/1406.7017) read: Theorem 1 and the sharpness family.
- H. Hyyrö, "Bit-parallel LCS-length computation revisited," *Proc. AWOCA*, 2004 (the bit-parallel recurrence used in the C code).
- V. Guruswami, X. He, and R. Li, "The zero-rate threshold for adversarial bit-deletions is less than 1/2," *IEEE Trans. Inf. Theory*, 69(4):2218–2239, 2023.
